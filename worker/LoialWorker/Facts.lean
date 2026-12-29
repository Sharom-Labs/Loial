module

public import LoialWorker.Fingerprint
public import LoialWorker.Imports
import all Lean.Environment
import LoialWorker.Versions
import Lean.Data.Json
import Lean.ReservedNameAction
import Lean.PrivateName
import Lean.DeclarationRange
import Lean.Elab.App
import all Lean.ExtraModUses
import all Lean.OriginalConstKind
import all Lean.AuxRecursor
import all Lean.Meta.Constructions.SparseCasesOn
import all Lean.Meta.Match.MatcherInfo
import all Lean.Compiler.LCNF.ElimDeadBranches
import Lean.Linter.PersistentLintLog
import Lean.DefEqAttrib
import Lean.Compiler.InlineAttrs
import Lean.Compiler.IR.CompilerM
import Lean.Compiler.LCNF.Internalize
import all Lean.DeclarationRange

/-!
# What a compiled file says

Two builds agree if every declaration has the same statement, definitions have the same values, and nothing rests on
other axioms. Proofs may differ.
-/

namespace Loial
open Lean

/-- What a search through declarations has found so far. -/
private structure Walk (α : Type) where
  /-- Names for which everything below them was seen. -/
  finished : Std.HashMap Name α := {}
  /-- The others, in the order in which the search has met them. -/
  unfinished : Array Name := #[]
  /-- Where they are in that list. -/
  places : Std.HashMap Name Nat := {}

/--
What `name` and everything below it has, if `look` says what a declaration itself has, and which ones it uses.

An inductive type and its constructors use each other, and so do the declarations of a `mutual` block. The search comes back to a name
that it hasn't finished then, and doesn't know yet what that one has. So nothing is kept for a name until the first one of
such a circle is finished. All in the circle have the same then. (This is Tarjan's algorithm.) The second result is the lowest place in the
list that was met again.
-/
private partial def Walk.visit [EmptyCollection α] [Inhabited α] (union : α → α → α) (look : Name → α × Array Name) (name : Name) :
    StateM (Walk α) (α × Nat) := do
  let walk ← get
  let place := walk.unfinished.size
  if let some found := walk.finished[name]? then
    return (found, place)
  if let some earlier := walk.places[name]? then
    return ({}, earlier)
  set { walk with unfinished := walk.unfinished.push name, places := walk.places.insert name place }
  let (own, uses) := look name
  let mut found := own
  let mut lowest := place
  for used in uses do
    let (more, met) ← visit union look used
    found := union found more
    lowest := min lowest met
  if lowest == place then
    modify fun walk =>
      let circle := walk.unfinished.extract place walk.unfinished.size
      { finished := circle.foldl (·.insert · found) walk.finished
        unfinished := walk.unfinished.extract 0 place
        places := circle.foldl (·.erase ·) walk.places }
  return (found, lowest)

private structure AxiomSearch where
  local? : NameMap ConstantInfo
  env : Environment
  ofImport? : Name → Option (Array Name)

private def AxiomSearch.find (search : AxiomSearch) (name : Name) : StateM (Walk NameSet) NameSet :=
  (·.1) <$> Walk.visit (α := NameSet) (· ++ ·) look name
where
  look (name : Name) : NameSet × Array Name :=
    match search.local?.find? name with
    | some info => ofConstant info
    | none =>
      match search.ofImport? name with
      | some axioms => (axioms.foldl (·.insert ·) {}, #[])
      -- Not exported, so it comes from an `import all`, and its content is there.
      | none => (search.env.find? name).elim ({}, #[]) ofConstant
  ofConstant (info : ConstantInfo) : NameSet × Array Name :=
    (if info matches .axiomInfo _ then ({} : NameSet).insert info.name else {}, info.getUsedConstantsAsSet.toArray)

/--
Axioms with which Lean's compiler marks code. They are `unsafe`, so the kernel accepts nothing that rests on them, except for
declarations that are `unsafe` themselves.
-/
private def axiomsOfCompiler : List Name :=
  [`lcErased, `lcAny, `lcVoid, `isScalarObj, `lcProof, `lcCast, `lcUnreachable, `Quot.lcInv]
    ++ from_lean 38 then [`lcCase, `lcCases, `lcCaseDefault, `lcUnusedSpec] else []

/-- Whether something that rests on this axiom isn't proved in the usual sense. -/
private def isAdditional (axiomName : Name) : Bool :=
  axiomName ∉ [``propext, ``Classical.choice, ``Quot.sound] && axiomName ∉ axiomsOfCompiler

private def additionalAxiomsOf (search : AxiomSearch) : Array (Name × Array Name) := Id.run do
  let mut axioms : Walk NameSet := {}
  let mut found := #[]
  let mut ofMadeUp := #[]
  for (name, _) in search.local? do
    let (used, newAxioms) := (search.find name).run axioms
    axioms := newAxioms
    let used := used.toArray.filter isAdditional
    if !used.isEmpty then
      if hasMadeUpName name then
        ofMadeUp := ofMadeUp.push (name, used.qsort Name.lt)
      else
        found := found.push (name, used.qsort Name.lt)
  -- A helper is named only if nothing else shows what it rests on.
  for (name, used) in ofMadeUp do
    unless used.all fun axiomName => found.any (·.2.contains axiomName) do
      found := found.push (name, used)
  return found.qsort fun left right => Name.lt left.1 right.1

/-- The axioms beyond those of Lean's library on which the declarations of the current file rest. `sorryAx` is one. -/
public def additionalAxioms (env : Environment) : Array (Name × Array Name) :=
  let env := env.setExporting false
  additionalAxiomsOf {
    local? := env.checked.get.constants.map₂.foldl (init := {}) fun map name info => map.insert name info
    env, ofImport? := axiomsOfImport? env }

/-- The same if the file's declarations are in `data`, and `env` has only its imports. -/
public def additionalAxiomsIn (env : Environment) (data : ModuleData) : Array (Name × Array Name) :=
  let env := env.setExporting false
  additionalAxiomsOf {
    local? := data.constants.foldl (init := {}) fun map info => map.insert info.name info
    env, ofImport? := axiomsOfImport? env }

/--
The declarations of a compiled file with their fingerprints and axioms, and how many entries each extension has.
Declarations without a place in the source are only counted: Lean has added them, such as `foo.match_1` or, once a
tactic asks for it, `foo.eq_def`. Their content counts where they are used.
-/
public structure Facts where
  /-- For each declaration, its fingerprint and the axioms that it rests on. -/
  public declarations : Std.HashMap Name (String × Array Name) := {}
  /-- For each extension, how many entries the module has, for importers and for running code. -/
  public entries : Array (String × Nat) := #[]
  /-- Declarations that are only counted. -/
  public leftOut : NameSet := {}

/--
A fingerprint of an extension's entries. They can have any type, so this looks at the bytes that Lean would write for
them. `scratch` is a file name to write them to.
-/
public unsafe def fingerprintEntries (scratch : System.FilePath) (entries : Array EnvExtensionEntry) : IO UInt64 := do
  -- Equal parts can be shared or not, depending on where they come from.
  let entries := shareParts entries
  saveModuleData scratch `entries { (default : ModuleData) with entries := #[(`entries, entries)] }
  let print := hash (← IO.FS.readBinFile scratch)
  IO.FS.removeFile scratch
  return print

/-- Whether a part of a name looks like those that Lean makes up and numbers for helpers: `_simp_1_1` or `match_1`.
`eq_1` doesn't count: Lean reserves such names itself, and a replay derives these theorems again. -/
private def isNumberedHelper (part : String) : Bool :=
  !part.startsWith "eq_" && (Name.mkSimple part).isInternalDetail && ((part.splitOn "_").getLast?.any (·.isNat))

/--
A declaration of the current file for which its text uses a name like those that Lean makes up. Lean refuses such a name if it
has made it for a proof before. The helpers of a proof that was replayed or reused aren't there, in this file or in others, so
such a file needs a build without these. The driver sees to that.
-/
public def helperNameInText? (env : Environment) (source : String) : Option Name := Id.run do
  for (name, _) in declRangeExt.getState (asyncMode := .sync) (env.setExporting false) do
    -- Helpers always stand under the name of a declaration, so a `match_1` at the top is free.
    for part in (privateToUserName name).components.drop 1 do
      if let .str _ part := part then
        if isNumberedHelper part && (source.splitOn part).length > 1 then
          return some (privateToUserName name)
  return none

/--
The same for files that `lean` gets, and for those with errors, from their text alone. So a use of such a name counts, too: it
fails if the helper isn't there.
-/
public def helperNameInTextOnly? (source : String) : Option Name :=
  (source.splitToList (!isIdRest ·)).findSome? fun word => if isNumberedHelper word then some (.mkSimple word) else none

/-- Lean calls such a name reserved only if it knows the function, and `factsOf` gets the surroundings before the file. -/
private def isMadeOnDemand : Name → Bool
  | .str _ last => ["congr_simp", "eq_def", "eq_unfold"].contains last || isHCongrReservedNameSuffix last
  | _ => false
where
  isHCongrReservedNameSuffix (last : String) : Bool := (last.dropPrefix? "hcongr_").any (·.isNat)

/-- Attributes that change how a declaration of this module can be used in a text that names it. -/
private def marksIn (data : ModuleData) : NameMap (List String) := Id.run do
  let mut marks := {}
  for (extension, entries) in data.entries do
    if extension == reducibilityCoreExt.name then
      for (name, status) in (unsafe unsafeCast entries : Array (Name × ReducibilityStatus)) do
        if status != .semireducible then
          marks := marks.insert name (status.toAttrString :: (marks.find? name).getD [])
    else if extension == Lean.Elab.Term.elabAsElim.ext.name then
      for name in (unsafe unsafeCast entries : Array Name) do
        marks := marks.insert name ("elab_as_elim" :: (marks.find? name).getD [])
  return marks

public def factsOf (env : Environment) (data : ModuleData) : Facts := Id.run do
  let env := env.setExporting false
  let locals := data.constants.foldl (init := ({} : NameMap ConstantInfo)) fun map info => map.insert info.name info
  let find (name : Name) := (locals.find? name).or (env.find? name)
  let search : AxiomSearch :=
    { local? := locals, env, ofImport? := axiomsOfImport? env }
  let mut prints : State := {}
  let mut axioms : Walk NameSet := {}
  let mut facts : Std.HashMap Name (String × Array Name) := {}
  let mut leftOut : NameSet := {}
  let hasPlace := data.entries.foldl (init := ({} : NameSet)) fun names (name, entries) =>
    if name != ``declRangeExt then names
    else (unsafe unsafeCast entries : Array (Name × DeclarationRanges)).foldl (init := names) (·.insert ·.1)
  let marks := marksIn data
  for info in data.constants do
    if !hasPlace.contains info.name && (hasMadeUpName info.name || isMadeOnDemand info.name ||
        isReservedName env (privateToUserName info.name) || isReservedName env info.name) then
      leftOut := leftOut.insert info.name
      continue
    let (print, newPrints) := (fingerprintConstant info).run prints |>.run find
    prints := newPrints
    let (used, newAxioms) := (search.find info.name).run axioms
    axioms := newAxioms
    let print := ((marks.find? info.name).getD []).foldl (·.mix <| fingerprintText ·) print
    facts := facts.insert info.name (toString print, used.toArray.qsort Name.lt)
  let entries := data.entries.filterMap fun (name, entries) =>
    if entries.isEmpty then none else some (name.toString, entries.size)
  return { declarations := facts, entries, leftOut }

/-- What Lean has written into a compiled file about the axioms of its visible declarations, also about those of its imports. -/
private def writtenAxioms (data : ModuleData) : Array (Name × Array Name) :=
  (writtenAxioms? data).getD #[] |>.filterMap fun (name, axioms) =>
    let axioms := axioms.filter isAdditional
    if axioms.isEmpty then none else some (name, axioms)

/-- The parts of a name. Its text can be ambiguous. -/
private def nameToJson (name : Name) : Json :=
  .arr <| name.components.toArray.map fun
    | .num _ number => number
    | .str _ text => text
    | .anonymous => .null

private def nameOfJson? (json : Json) : Except String Name := do
  (← json.getArr?).foldlM (init := .anonymous) fun name part =>
    match part with
    | .str text => return .str name text
    | part => return .num name (← part.getNat?)

/-- The result is a new text, because everything that belongs to the file is gone soon. -/
@[noinline] private def findAxioms (foreign : Std.HashMap Name (Array String)) (looksAtTerms : Bool) (data : ModuleData) :
    BaseIO String := do
  let written := writtenAxioms data
  let mut found := #[]
  let mut explained : Array String := #[]
  for info in data.constants do
    if info matches .axiomInfo _ then
      found := found.push (json% [ $(info.name.toString), $(#[info.name.toString]) ])
      explained := explained.push info.name.toString
    else if looksAtTerms || !written.isEmpty then
      let mut axioms : Array String := #[]
      for used in info.getUsedConstantsAsSet do
        if used == ``sorryAx then
          axioms := axioms.push "sorryAx"
        else if let some others := foreign[used]? then
          axioms := axioms ++ others
      unless axioms.isEmpty do
        found := found.push (json% [ $(info.name.toString), $(axioms.toList.eraseDups) ])
        explained := explained ++ axioms
  -- What comes from elsewhere is named in other files, but the driver has to see that it is. Once for each axiom is enough.
  let mut named : Array String := explained
  for (name, axioms) in written do
    let others := axioms.map toString |>.filter (!named.contains ·)
    unless others.isEmpty do
      named := named ++ others
      found := found.push (json% [ $(name.toString), $(others), true ])
  return (toJson found).compress

/--
What a package's file says in its first part. For each declaration there, Lean has written down its axioms, also if there are none.
If that isn't so, nobody knows, and the answer is `null`.
-/
@[noinline] private def findWrittenAxioms (data : ModuleData) : BaseIO String := do
  if ((writtenAxioms? data).getD #[]).size < data.constNames.size then
    return "null"
  let found := (writtenAxioms data).map fun (name, axioms) => json% [ $(nameToJson name), $(axioms.map toString) ]
  return (toJson found).compress

/--
Whether a package's file declares an axiom itself, for versions of Lean that write nothing down. Then, or if it names `sorry`, the
answer is `null`, because all of its terms count. Otherwise something in it can still rest on what other files declare.
-/
@[noinline] private def findDeclaredAxioms (namesSorry : Bool) (data : ModuleData) : BaseIO String :=
  return if namesSorry || data.constants.any (· matches .axiomInfo _) then "null" else "[]"

private structure WholeSearch where
  local? : Std.HashMap Name ConstantInfo
  foreign : Std.HashMap Name (Array String)

private def WholeSearch.find (search : WholeSearch) (name : Name) : StateM (Walk (Array String)) (Array String) :=
  (·.1) <$> Walk.visit (fun left right => left ++ right.filter (!left.contains ·)) look name
where
  look (name : Name) : Array String × Array Name :=
    let known := if name == ``sorryAx then #["sorryAx"] else search.foreign[name]?.getD #[]
    match search.local?[name]? with
    | some info =>
      (if info matches .axiomInfo _ then known.push info.name.toString else known, info.getUsedConstantsAsSet.toArray)
    | none => (known, #[])

/-- The axioms of all declarations of a file, also of those that others can't see. This looks at all terms. -/
@[noinline] private def findAllAxioms (foreign : Std.HashMap Name (Array String)) (data : ModuleData) : BaseIO String := do
  let search := { local? := .ofList (data.constants.toList.map fun info => (info.name, info)), foreign }
  let mut found := #[]
  let mut known : Walk (Array String) := {}
  for info in data.constants do
    let (axioms, newKnown) := (WholeSearch.find search info.name).run known
    known := newKnown
    unless axioms.isEmpty do
      found := found.push (json% [ $(nameToJson info.name), $(axioms) ])
  return (toJson found).compress

/--
A file has a fixed place in memory. If the worker has the module already, its place is taken, and Lean reads the file into
memory that belongs to the process, for good. For all files of a large project, that was more than all else together. So the
files are closed again.
-/
private def searchFile (parts : Array System.FilePath) (search : ModuleData → BaseIO String) : IO Json := do
  let read ← readModuleDataParts parts
  let regions := read.map (·.2)
  let found ← match read.back? with
    | some (data, _) => some <$> search data
    | none => pure none
  -- The later parts refer to the earlier ones.
  for region in regions.reverse do
    unsafe region.free
  let some found := found | throw <| IO.userError "a module without files"
  IO.ofExcept (Json.parse found)

/--
Axioms that a compiled file declares, and declarations that name `sorry` or something of another package that rests on an
additional axiom. `foreign` has the latter, as `axiomsOfPackageFile` has found them. Whatever else rests on such an axiom does
so through one of these declarations, in this file or in another one of the project. If Lean has written down an axiom that none
of the file's own declarations explains, the entry for it ends with `true`.

Looking at all terms takes long. Without `looksAtTerms`, it is done only if Lean has written down that some visible
declaration rests on such an axiom.
-/
public def axiomsOfFile (foreign : Std.HashMap Name (Array String)) (parts : Array System.FilePath) (looksAtTerms : Bool) :
    IO Json :=
  searchFile parts (findAxioms foreign looksAtTerms)

/--
The visible declarations of a package's file that rest on `sorry` or an additional axiom. Up to 4.37, Lean has written them down,
and only the first part of the file is needed. For later versions, `namesSorry` says whether `sorryAx` is in any part.
-/
public def axiomsOfPackageFile : (parts : Array System.FilePath) → (namesSorry : Bool) → IO Json :=
  from_lean 38 then fun parts namesSorry => searchFile parts (findDeclaredAxioms namesSorry)
  else fun parts _ => searchFile (parts.take 1) findWrittenAxioms

/-- The same for all declarations of a file whose private ones the project can use, or which has no complete list. -/
public def axiomsOfWholeFile (foreign : Std.HashMap Name (Array String)) (parts : Array System.FilePath) : IO Json :=
  searchFile parts (findAllAxioms foreign)

public def foreignOfJson (json : Json) : Except String (Std.HashMap Name (Array String)) := do
  (← json.getArr?).foldlM (init := {}) fun foreign entry => do
    let (name, axioms) ← fromJson? (α := Json × Array String) entry
    return foreign.insert (← nameOfJson? name) axioms

/--
The declaration to which an entry of some extensions belongs. If a replayed proof doesn't ask for `foo.match_1`,
there is no such declaration, and nothing about it here. An importer that asks for it makes it itself. Only entries for
declarations that are left out are ignored.
-/
private unsafe def declarationOf (extension : Name) (entry : EnvExtensionEntry) : Name :=
  if extension ∈ [``defeqAttr, ``backwardDefeqAttr, ``Lean.sparseCasesOnExt] then
    unsafeCast entry
  else if extension == ``Meta.Match.Extension.extension then
    (unsafeCast entry : Meta.Match.Extension.Entry).name
  else if extension ∈ [``Compiler.inlineAttrs, ``Compiler.LCNF.UnreachableBranches.functionSummariesExt,
      `reducibilityCore, ``Lean.privateConstKindsExt, ``Lean.Meta.sparseCasesOnInfoExt] ++ axiomExtensions then
    (unsafeCast entry : Name × NonScalar).1
  else if extension ∈ [``Compiler.LCNF.baseExt, ``Compiler.LCNF.monoExt] then
    (unsafeCast entry : Compiler.LCNF.Decl .pure).name
  else if extension == ``Compiler.LCNF.impureSigExt then
    (unsafeCast entry : Compiler.LCNF.Signature .impure).name
  else if extension == ``IR.declMapExt then
    (unsafeCast entry : IR.Decl).name
  else
    .anonymous

/-- The entries that count when two builds are compared, in an order that doesn't depend on threads. -/
private def entriesThatCount (leftOut : NameSet) (extension : Name) (entries : Array EnvExtensionEntry) :
    Array EnvExtensionEntry := Id.run do
  -- Messages of linters. A replayed proof has none, and nothing but the display of messages reads them.
  if extension == ``Linter.lintLogExt then return #[]
  if extension == ``Lean.extraModUses then
    -- A set, written down in the order in which threads were finished.
    let uses : Array ExtraModUse := unsafe unsafeCast entries
    let key (use : ExtraModUse) := s!"{use.module} {use.isExported} {use.isMeta}"
    return unsafe unsafeCast (uses.qsort (key · < key ·))
  return entries.filter fun entry => !isLeftOut (unsafe declarationOf extension entry)
where
  -- The compiler adds declarations such as `foo.match_1._redArg`.
  isLeftOut : Name → Bool
    | .anonymous => false
    | name@(.str before _) | name@(.num before _) => leftOut.contains name || isLeftOut before

/-- Numbers the local variables in compiled code from the start. The numbers that they have depend on other proofs. -/
private def renumber (env : Environment) (entries : Array EnvExtensionEntry) : IO (Array EnvExtensionEntry) := do
  let declarations : Array (Compiler.LCNF.Decl .pure) := unsafe unsafeCast entries
  let renumbered := declarations.mapM fun declaration => Compiler.LCNF.normalizeFVarIds declaration
  let (renumbered, _) ← renumbered.toIO { fileName := "", fileMap := default } { env }
  return unsafe unsafeCast renumbered

/-- For each extension of a module, a fingerprint of the entries that count, for importers and for running code. -/
private def contentsOf (env : Environment) (scratch : System.FilePath) (leftOut : NameSet)
    (entries code : Array (Name × Array EnvExtensionEntry)) : IO (Array (Name × UInt64)) := do
  let mut contents := #[]
  for (name, entries, isCode) in entries.map (fun (name, entries) => (name, entries, false)) ++ code.map (fun (name, entries) => (name, entries, true)) do
    let entries := entriesThatCount leftOut name entries
    let entries ← if name ∈ [``Compiler.LCNF.baseExt, ``Compiler.LCNF.monoExt] then renumber env entries else pure entries
    unless entries.isEmpty do
      let print ← unsafe fingerprintEntries scratch entries
      contents := contents.push (if isCode then name ++ `code else name, print)
  return contents

/--
What can be different in a module if only proofs in it are: the places of declarations, what linters and `#print axioms` say, and
which modules are used. Nothing here changes what a text in another file means. Whatever isn't listed can.
-/
private def aboutProofs : List Name :=
  [``declRangeExt, ``Linter.lintLogExt, ``Lean.extraModUses] ++ axiomExtensions

/--
The theorems with other proofs in the second version of a module, or nothing if the two differ in anything else that a text in another
file could notice. Helpers of proofs, such as `foo._simp_1`, can come and go.
-/
public def otherProofs? (env : Environment) (scratch : System.FilePath) (before now : ReadModule) : IO (Option (Array Name)) := do
  let (some (old, _), some (new, _)) := (before.parts.back?, now.parts.back?) | return none
  let importsOf (data : ModuleData) := data.imports.map fun one => (one.module, one.importAll, one.isExported, one.isMeta)
  unless before.parts.size == now.parts.size && old.isModule == new.isModule && importsOf old == importsOf new do
    return none
  let (oldFacts, newFacts) := (factsOf env old, factsOf env new)
  let sayTheSame := oldFacts.declarations.size == newFacts.declarations.size &&
    newFacts.declarations.toArray.all fun (name, print, _) => oldFacts.declarations[name]?.any (·.1 == print)
  unless sayTheSame do
    return none
  let contents (facts : Facts) (module : ReadModule) (data : ModuleData) : IO (Array (Name × UInt64)) := do
    let entries := data.entries.filter fun (name, _) => name ∉ aboutProofs
    let code := module.irParts.back?.elim #[] (·.1.entries)
    return (← contentsOf env scratch facts.leftOut entries code).qsort fun left right => left.1.quickLt right.1
  unless (← contents oldFacts before old) == (← contents newFacts now new) do
    return none
  let proofs := old.constants.foldl (init := ({} : Std.HashMap Name Expr)) fun proofs info => match info with
    | .thmInfo info => proofs.insert info.name info.value
    | _ => proofs
  return some <| new.constants.filterMap fun info => match info with
    | .thmInfo info => if proofs[info.name]?.any (· == info.value) then none else some info.name
    | _ => none

/-- The facts of a compiled file. -/
public def factsOfFile (env : Environment) (olean : System.FilePath) : IO Json := do
  -- Each part refers to things in those before it, so they have to be read together.
  let readParts (parts : Array System.FilePath) := do readModuleDataParts (← parts.filterM (·.pathExists))
  let read ← readParts #[olean, olean.addExtension "server", olean.addExtension "private"]
  let some (data, _) := read.back? | throw <| IO.userError s!"{olean} is empty"
  let facts := factsOf env data
  let code := (← readParts #[olean.withExtension "ir.sig", olean.withExtension "ir"]).back?.elim #[] (·.1.entries)
  let contents ← contentsOf env (olean.addExtension "entries") facts.leftOut data.entries code
  let contents := contents.toList.map fun (name, print) => (name.toString, toJson (toString print))
  let declarations := facts.declarations.toList.map fun (name, print, axioms) =>
    (name.toString, json% [ $(print), $(axioms.map toString) ])
  let entries := facts.entries.toList.map fun (name, count) => (name, toJson count)
  return json% { "declarations": $(Json.mkObj declarations), "entries": $(Json.mkObj entries), "contents": $(Json.mkObj contents), "leftOut": $(facts.leftOut.size) }

end Loial
