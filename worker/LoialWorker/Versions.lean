module

public import Lean.Environment
public import Lean.Language.Lean
public import Lean.Parser.Extension
public import Lean.ScopedEnvExtension
import all Lean.AddDecl
import all Lean.Environment
import all Lean.OriginalConstKind
import all Lean.Util.CollectAxioms
public meta import Lean.Elab.Term

/-!
# What differs between the versions of Lean

The worker is compiled with the version of Lean that the project uses. All differences in Lean's own functions are here, so
that the other files needn't know of them.
-/

-- Each version uses only some of the arguments.
set_option linter.unusedVariables false

namespace Loial
open Lean

/-- `from_lean 36 then a else b` is `a` from Lean 4.36 on, and `b` before. The other one is only parsed. -/
syntax (name := fromVersion) "from_lean " num " then " term " else " term : term

@[term_elab fromVersion]
public meta def elabFromVersion : Elab.Term.TermElab := fun stx type? => do
  let isNew := version.minor ≥ stx[1].toNat
  Elab.Term.elabTerm (if isNew then stx[3] else stx[5]) type?

/-- Sets the whole state of an extension when a file starts, where no change has to be noted. -/
public def startExtension {σ : Type} (extension : EnvExtension σ) (env : Environment) (state : σ) : Environment :=
  from_lean 36 then extension.setState (asyncMode := .sync) (log := .unlogged) env state
  else extension.setState (asyncMode := .sync) env state

/-- Makes place for what Lean counts for each extension, for those that were registered since `base` was made. -/
public def withCounters (base new : Kernel.Environment) : IO Kernel.Environment :=
  from_lean 36 then do
    let extGens ← EnvExtension.ensureGensArraySize base.extGens
    return { new with extGens }
  else return new

/-- Entries that linters add to the compiled file once all commands are done. `final` is the state after the last one. -/
public def lateLintEntries (snapshot : Language.Lean.InitialSnapshot) (final : Elab.Command.State) :=
  from_lean 36 then
    Language.Lean.foldCmdSnaps? snapshot #[] (· ++ ·.elabSnap.resultSnap.get.codeQualityEntryTasks) |>.getD #[]
  else final.codeQualityEntryTasks

/-
From 4.38 on, Lean also loads what its own code generation needs to know of a module that no code runs of, unless a library
sets `compiler.postponeCompile`. The driver leaves such libraries to Lake.
-/
/-- The part of a module that Lean takes its code from. -/
private def codeOf? (mod : ImportedModule) : Option ModuleData :=
  from_lean 38 then mod.irData? (loadCodegenIR := true) else mod.irData? false

/-- Whether an import reads the files with code of a module only because it has the module's data. -/
public def readsAllCode : Bool := from_lean 38 then true else false

/--
Types of caches that remember what a lookup in one collection found, and nothing else. The collection never changes, and it
owns its cache or is a part of the key, so nothing passes from one file to another. An own cache knows its collection only by
the address, which can be used again. So nobody may copy an `ImportedConsts` with its cache into a changed one: each needs its
own `withCache`.
-/
public def lookupCaches : List Name := from_lean 37 then [``LookupCache] else []

/-- The first part of an import, without the states of extensions. -/
private def importConstants (isPermanent : Bool) (level : OLeanLevel) (resolved : ImportState) (imports : Array Import)
    (options : Options) (trustLevel : UInt32) : IO Environment :=
  from_lean 38 then
    finalizeImport (leakEnv := isPermanent) (loadExts := false) (level := level)
      (loadCodegenIR := true) resolved imports options trustLevel
  else finalizeImport (leakEnv := isPermanent) (loadExts := false) (level := level) resolved imports options trustLevel

/-- Adds what Lean adds to a module's content when it writes the file. Importers need it. -/
public def finishModuleData (data : ModuleData) : ModuleData :=
  from_lean 37 then data.setupTries else data

private instance : Inhabited ImportedModule :=
  ⟨{ module := .anonymous, irPhases := .runtime, hasData := false, needsIRTrans := false, parts := #[], irParts := #[] }⟩

/-- What the constants of a kept state's successor depend on. Modules have the numbers of that state. -/
private structure GrownModules where
  imports : Array Import
  isModule : Bool
  modules : Array ImportedModule
  moduleData : Array ModuleData
  /-- For each module, its place in the file's order. -/
  places : Array Nat
  /-- The numbers of the modules in that order. -/
  sorted : Array Nat
  /-- What was added to the kept state: modules, code, and what other files see. -/
  newData : Array (ModuleIdx × ModuleData)
  newCode : Array (ModuleIdx × ModuleData)
  newPublic : Array (ModuleIdx × ModuleData)

/-
Up to Lean 4.36, an environment has a map with all constants, and another one with their modules' numbers. So new ones can be
added. From 4.37 on, each module has a tree of its constants, and an environment only merges the parts that somebody looks at.
There is nothing to add to, but making another one from all trees costs next to nothing. Of modules with the same constant,
the first one in the file's order counts, so they are sorted by their places before Lean's own function chooses.
-/
/-- `before` with the constants of a grown state, and the constants that other files see. -/
private def growConstants (before : Environment) (grown : GrownModules) : IO (Kernel.Environment × ConstMap) :=
  from_lean 37 then do
    let merge (trees : Array (Nat × ConstTrie ConstantInfo)) : BaseIO ConstMap := do
      let ordered := trees.qsort fun one other => grown.places[one.1]! < grown.places[other.1]!
      let find? := from_lean 38 then ConstTrie.findFirst? ordered else (ImportedConsts.mergeModuleTreesLazy ordered).find?
      let merged := ImportedConsts.mergeModuleTreesLazy trees fun entries =>
        resolveImportedEntry find? (entries.qsort fun one other => grown.places[one.2]! < grown.places[other.2]!)
      return { map₁ := ← merged.withCache }
    let base := before.base.private
    checkImportConflicts { moduleNames := grown.sorted.map (grown.modules[·]!.module) } grown.imports
      (grown.sorted.map (grown.modules[·]!)) (grown.sorted.map (grown.moduleData[·]!))
    let treeOf (data : ModuleData) := data.constTrie?.get!
    let constants ← merge <| grown.moduleData.mapIdx fun number data => (number, treeOf data)
    let extra ← grown.modules.mapIdxM fun number mod => do
      let some data := codeOf? mod | throw <| IO.userError s!"the code of {mod.module} is missing"
      return (number, data.extraConstTrie?.get!)
    let importedExtraConsts := ImportedConsts.mergeModuleTreesLazy extra fun entries =>
      (entries.qsort fun one other => grown.places[one.2]! < grown.places[other.2]!)[0]?
    let shown := if !grown.isModule then #[] else (grown.modules.mapIdx (·, ·)).filterMap fun (number, mod) =>
      if mod.isExported then mod.publicModule?.map ((number, treeOf ·)) else none
    return ({ base with constants, importedExtraConsts := ← importedExtraConsts.withCache }, ← merge shown)
  else do
    let base := before.base.private
    let add (constants : Std.HashMap Name ConstantInfo) (data : ModuleData) : IO (Std.HashMap Name ConstantInfo) := do
      let mut constants := constants
      for name in data.constNames, info in data.constants do
        if let some previous := constants[name]? then
          if subsumesInfo constants info previous then
            constants := constants.insert name info
          else if !subsumesInfo constants previous info then
            throw <| IO.userError s!"two imported modules contain '{name}'"
        else
          constants := constants.insert name info
      return constants
    let mut numbers := base.const2ModIdx
    let mut privateConstants := base.constants.map₁
    let mut publicConstants := before.base.public.constants.map₁
    for (number, data) in grown.newData do
      privateConstants ← add privateConstants data
      for name in data.constNames do
        numbers := numbers.insertIfNew name number
    for (number, data) in grown.newCode do
      for name in data.extraConstNames do
        numbers := numbers.insertIfNew name number
    for (_, data) in grown.newPublic do
      publicConstants ← add publicConstants data
    return ({ base with const2ModIdx := numbers, constants := .fromHashMap privateConstants false },
      .fromHashMap publicConstants false)

/--
The environment with the modules numbered in the file's order, as far as an extension with a summary looks at it: the
constants, and the summaries of the modules. From Lean 4.37 on, such an extension keeps the first part of its state for each
module, and finds it by the module's number.
-/
private unsafe def inFileOrder (env : Environment) (grown : GrownModules) : IO Environment :=
  from_lean 37 then do
    let ordered (array : Array ImportedModule) := grown.sorted.map (array[·]!)
    let count := Array.range grown.modules.size
    let moduleData := grown.sorted.map (grown.moduleData[·]!)
    let (kernel, _) ← growConstants env { grown with
      isModule := false, modules := ordered grown.modules, moduleData, places := count, sorted := count }
    let mut extensions := kernel.extensions
    for extension in ← persistentEnvExtensionsRef.get do
      if extension.name matches .str _ "moduleSummary" then
        extensions := extension.toEnvExtension.modifyStateImpl extensions fun state =>
          { state with importedEntries := grown.sorted.map (state.importedEntries[·]!) }
    let kernel := { kernel with extensions }
    return { env with base.private := kernel, base.public := kernel, checked := .pure kernel }
  else return env

/-- Whether Lean imports a scoped extension with summaries of modules, and finds a part of its state by a module's number. -/
public def hasSummary (name : Name) : IO Bool := do
  return (← persistentEnvExtensionsRef.get).any (·.name == name ++ `moduleSummary)

/-- How many scoped extensions Lean itself has. -/
private initialize ownScopedExtensions : Nat ← return (← scopedEnvExtensionsRef.get).size

/--
Scoped extensions whose state can be computed entry by entry. From Lean 4.37 on, an extension can have its own way to import
all entries at once, and Lean's own ones have it only with summaries. And imported parsers hold on to the environment that
they were imported into until somebody uses them: importing them is fast now, and keeping them on the way would keep all of
these environments.
-/
public def stepwiseExtensions :
    IO (Array (ScopedEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState)) := do
  let all ← scopedEnvExtensionsRef.get
  from_lean 37 then
    (all.extract 0 ownScopedExtensions).filterM fun extension =>
      return extension.ext.name != Parser.parserExtension.ext.name && !(← hasSummary extension.ext.name)
  else return all

/-- Adds an entry of an imported module to the state of a scoped extension. -/
public def addImportedEntry (description : ScopedEnvExtension.Descr α β σ) : σ → β → σ :=
  from_lean 37 then description.addImportedEntry else description.addEntry

/-- How an imported module's parser shows in a text that stands for its syntax. -/
public def parserText? (entry : Parser.ParserExtension.OLeanEntry) : Option (String × Name) :=
  from_lean 37 then match entry with
    | .parser category name leading first priority => some (s!"parser {category} {name} {priority} {leading} {first}", name)
    | _ => none
  else match entry with
    | .parser category name priority => some (s!"parser {category} {name} {priority}", name)
    | _ => none

/-- The limit for the depth of recursion that Lean gives the kernel. -/
public def kernelDepth (options : Options) : USize :=
  from_lean 37 then kernelMaxRecDepth options else (maxRecDepth.get options).toUSize

/--
The extension in which Lean up to 4.37 writes down the axioms that visible declarations rest on. Later versions write nothing:
who wants to know it looks at the proofs.
-/
public def axiomExtensions : List Name :=
  from_lean 38 then [] else [exportedAxiomsExt.name]

/--
The axioms that something from an import rests on, as far as Lean knows it: `none` if its content has to tell. Up to 4.37, Lean
writes them down for everything that is visible. Later versions don't, so only an axiom itself has an answer here, and the
driver finds out where else in the imports something isn't proved.
-/
public def axiomsOfImport? (env : Environment) : Name → Option (Array Name) :=
  from_lean 38 then fun name => do
    discard <| env.getModuleIdxFor? name
    return if getOriginalConstKind? env name matches some .axiom then #[name] else #[]
  else (exportedAxiomsExt.getState (asyncMode := .sync) env).find? env

/-- What Lean has written into a compiled file about the axioms of the visible declarations, also about those without any. -/
public def writtenAxioms? (data : ModuleData) : Option (Array (Name × Array Name)) :=
  from_lean 38 then none
  else (data.entries.find? (·.1 == exportedAxiomsExt.name)).map fun (_, entries) => unsafe unsafeCast entries

/--
Whether this name stands for an axiom, and not for something of another file whose content isn't visible. That looks like an
axiom, too.
-/
public def isAxiom (env : Environment) (name : Name) : Bool :=
  (env.findAsync? name).any (·.kind matches .axiom) && from_lean 38 then
    getOriginalConstKind? env name matches some .axiom
  else
    -- A real axiom rests on itself.
    (exportedAxiomsExt.getState (asyncMode := .local) env).find? env name |>.all (·.contains name)

/--
From Lean 4.38 on, a library can forbid that its files run code of their own. Lean keeps that for the rest of a process. Returns
why a file with these options can't be checked in this one, if so.
-/
public def whyOtherRestrictions? (options : Options) : BaseIO (Option String) :=
  from_lean 38 then do
    restrictMetaIfRequested options
    if (← isMetaRestricted) && !meta.restrict.get options then
      return some "an earlier file had the option meta.restrict"
    return none
  else return none

/-- The same value, in which equal parts are in memory once. -/
public def shareParts (value : α) : α :=
  from_lean 38 then ShareCommon.shareCommon value else ShareCommon.shareCommon' value

/-- What a literal can be in any version of Lean. Only 4.38 and later have those of bytes. -/
public inductive LiteralValue where
  | number (value : Nat)
  | text (value : String)
  | bytes (value : ByteArray)

public def valueOfLiteral (literal : Literal) : LiteralValue :=
  from_lean 38 then match literal with
    | .natVal number => .number number
    | .strVal text => .text text
    | .byteArrayVal bytes => .bytes bytes
  else match literal with
    | .natVal number => .number number
    | .strVal text => .text text

public def literalOfBytes? (bytes : ByteArray) : Option Literal :=
  from_lean 38 then some (.byteArrayVal bytes) else none

/-- Changes all elaborators of a kind that are built into Lean or the worker. -/
public def changeBuiltins (kind : KeyedDeclsAttribute α) (change : α → α) : IO Unit :=
  from_lean 38 then
    kind.builtinsRef.modify (·.map fun entry => { entry with value := change entry.value })
  else
    kind.tableRef.modify fun table => table.fold (init := table) fun table key entries =>
      table.insert key (entries.map fun entry => { entry with value := change entry.value })

end Loial
