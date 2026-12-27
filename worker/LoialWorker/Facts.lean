module

public import LoialWorker.Fingerprint
public import LoialWorker.Imports
import all Lean.Environment
import all Lean.Util.CollectAxioms
import Lean.Data.Json
import Lean.ReservedNameAction
import Lean.PrivateName
import Lean.DeclarationRange
import Lean.Elab.App
import all Lean.ExtraModUses
import all Lean.OriginalConstKind
import all Lean.AuxRecursor
import all Lean.Meta.Constructions.SparseCasesOn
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

private structure AxiomSearch where
  local? : NameMap ConstantInfo
  env : Environment
  known : ExportedAxiomsState

private partial def AxiomSearch.find (search : AxiomSearch) (name : Name) : StateM (NameMap NameSet) NameSet := do
  if let some found := (← get).find? name then
    return found
  modify (·.insert name {})
  let found ← match search.local?.find? name with
    | none =>
      match search.known.find? search.env name with
      | some axioms => pure <| axioms.foldl (·.insert ·) {}
      -- Not exported, so it comes from an `import all`, and its content is there.
      | none => (search.env.find? name).elim (pure {}) ofConstant
    | some info => ofConstant info
  modify (·.insert name found)
  return found
where
  ofConstant (info : ConstantInfo) : StateM (NameMap NameSet) NameSet := do
    let mut found : NameSet := if info matches .axiomInfo _ then ({} : NameSet).insert info.name else {}
    for used in info.getUsedConstantsAsSet do
      found := found ∪ (← search.find used)
    return found

/-- The axioms beyond those of Lean's library on which the declarations of the current file rest. `sorryAx` is one. -/
public def additionalAxioms (env : Environment) : Array (Name × Array Name) := Id.run do
  let env := env.setExporting false
  let locals := env.checked.get.constants.map₂
  let search : AxiomSearch := {
    local? := locals.foldl (init := {}) fun map name info => map.insert name info
    env, known := exportedAxiomsExt.getState (asyncMode := .sync) env }
  let mut axioms : NameMap NameSet := {}
  let mut found := #[]
  for (name, _) in locals.toList do
    let (used, newAxioms) := (search.find name).run axioms
    axioms := newAxioms
    let used := used.toArray.filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    if !used.isEmpty && !hasMadeUpName name then
      found := found.push (name, used.qsort Name.lt)
  return found.qsort fun left right => Name.lt left.1 right.1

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
  let entries := ShareCommon.shareCommon' entries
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
    { local? := locals, env, known := exportedAxiomsExt.getState (asyncMode := .mainOnly) env }
  let mut prints : State := {}
  let mut axioms : NameMap NameSet := {}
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

/-- The result is a new text, because everything that belongs to the file is gone soon. -/
@[noinline] private def findAxioms (data : ModuleData) (findSorry : Bool) : BaseIO String := do
  let mut found := #[]
  for info in data.constants do
    if info matches .axiomInfo _ then
      found := found.push (json% [ $(info.name.toString), $(#[info.name.toString]) ])
    else if findSorry && info.getUsedConstantsAsSet.contains ``sorryAx then
      found := found.push (json% [ $(info.name.toString), ["sorryAx"] ])
  return (toJson found).compress

/--
Axioms that a compiled file declares, and declarations that contain `sorry` themselves. Looking for the latter takes
longer, so it is done only on request.

A file has a fixed place in memory. If the worker has the module already, its place is taken, and Lean reads the file into
memory that belongs to the process, for good. For all files of a large project, that was more than all else together. So the
files are closed again.
-/
public def axiomsOfFile (parts : Array System.FilePath) (findSorry : Bool) : IO Json := do
  let read ← readModuleDataParts parts
  let regions := read.map (·.2)
  let found ← match read.back? with
    | some (data, _) => some <$> findAxioms data findSorry
    | none => pure none
  -- The later parts refer to the earlier ones.
  for region in regions.reverse do
    unsafe region.free
  let some found := found | throw <| IO.userError "a module without files"
  IO.ofExcept (Json.parse found)

/--
The declaration to which an entry of some extensions belongs. If a replayed proof doesn't ask for `foo.match_1`,
there is no such declaration, and nothing about it here. An importer that asks for it makes it itself. Only entries for
declarations that are left out are ignored.
-/
private unsafe def declarationOf (extension : Name) (entry : EnvExtensionEntry) : Name :=
  if extension ∈ [``backwardDefeqAttr, ``Lean.sparseCasesOnExt] then
    unsafeCast entry
  else if extension ∈ [``Compiler.inlineAttrs, ``Compiler.LCNF.UnreachableBranches.functionSummariesExt,
      `reducibilityCore, ``Lean.exportedAxiomsExt, ``Lean.privateConstKindsExt, ``Lean.Meta.sparseCasesOnInfoExt] then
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

/-- The facts of a compiled file. -/
public def factsOfFile (env : Environment) (olean : System.FilePath) : IO Json := do
  -- Each part refers to things in those before it, so they have to be read together.
  let readParts (parts : Array System.FilePath) := do readModuleDataParts (← parts.filterM (·.pathExists))
  let read ← readParts #[olean, olean.addExtension "server", olean.addExtension "private"]
  let some (data, _) := read.back? | throw <| IO.userError s!"{olean} is empty"
  let facts := factsOf env data
  let code := (← readParts #[olean.withExtension "ir.sig", olean.withExtension "ir"]).back?.elim #[] (·.1.entries)
  let mut contents := []
  for (name, entries, isCode) in data.entries.map (fun (name, entries) => (name, entries, false)) ++ code.map (fun (name, entries) => (name, entries, true)) do
    let entries := entriesThatCount facts.leftOut name entries
    let entries ← if name ∈ [``Compiler.LCNF.baseExt, ``Compiler.LCNF.monoExt] then renumber env entries else pure entries
    let name := if isCode then name ++ `code else name
    unless entries.isEmpty do
      let print ← unsafe fingerprintEntries (olean.addExtension "entries") entries
      contents := (name.toString, toJson (toString print)) :: contents
  let declarations := facts.declarations.toList.map fun (name, print, axioms) =>
    (name.toString, json% [ $(print), $(axioms.map toString) ])
  let entries := facts.entries.toList.map fun (name, count) => (name, toJson count)
  return json% { "declarations": $(Json.mkObj declarations), "entries": $(Json.mkObj entries), "contents": $(Json.mkObj contents), "leftOut": $(facts.leftOut.size) }

end Loial
