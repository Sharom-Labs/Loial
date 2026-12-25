module

public import Lean.Environment
import all Lean.Environment
import all Lean.ScopedEnvExtension
import Lean.Compiler.InitAttr
import Lean.Compiler.ModPkgExt

/-!
# States after imports, without reading a file twice

Lean's `importModules` reads modules, decides how much of each is visible, and builds an environment from them. Its
parts are used here one by one, so that a worker reads each module once and can build many environments from it.

`growState` goes further: it takes an environment that was built for some imports and adds modules to it. The result
has to be the same as building everything from the start. That holds if the added modules come last in Lean's module
order; `KeptState.fits` says whether they do.
-/

namespace Loial
open Lean

/-- The parts of a compiled module that a worker has read. They stay in memory until the worker ends. -/
structure ReadModule where
  parts : Array (ModuleData × CompactedRegion) := #[]
  irParts : Array (ModuleData × CompactedRegion) := #[]

public structure ReadModules where
  private artifacts : NameMap ImportArtifacts
  private known : IO.Ref (Std.HashMap Name ReadModule)

public def ReadModules.new (artifacts : NameMap ImportArtifacts) : IO ReadModules :=
  return { artifacts, known := ← IO.mkRef {} }

/-- Reads the parts that a module's setup names, or those next to its `.olean` file if it isn't in a setup. -/
private def ReadModules.get (modules : ReadModules) (name : Name) : IO ReadModule := do
  if let some known := (← modules.known.get)[name]? then
    return known
  let read ← match modules.artifacts.find? name with
    | some artifacts => pure {
        parts := ← readModuleDataParts (artifacts.oleanParts (inServer := false))
        irParts := ← readModuleDataParts artifacts.irParts }
    | none => pure { parts := ← readModuleDataPartsOfMod name, irParts := ← readIRPartsOfMod name }
  modules.known.modify (·.insert name read)
  return read

/--
Decides which modules a file sees, and how. This is `importModulesCore` for a file at the given level, except that the
modules come from `modules`. It must visit modules in the same order, because that order gives them their numbers.
-/
private partial def resolveImports (modules : ReadModules) (level : OLeanLevel) (imports : Array Import) :
    IO ImportState := do
  let (_, state) ← (go imports (importAll := true) (isExported := level < .private) (needsData := true)
    (needsIRTrans := false)).run {}
  return state
where
  go (imports : Array Import) (importAll isExported needsData needsIRTrans : Bool) : ImportStateM Unit := do
    for i in imports do
      let needsData := needsData && (i.isExported || importAll)
      let importAll := level == .private || importAll && i.importAll
      let isExported := isExported && i.isExported
      let needsIRTrans := needsIRTrans || needsData && i.isMeta
      let needsIR := needsIRTrans || importAll || level > .exported
      if !needsData && !needsIR then
        continue
      let irPhases := if importAll then .all else if needsIRTrans then .comptime else .runtime
      let follow (mod : ImportedModule) : ImportStateM Unit := do
        if let some data := mod.mainModule? then
          go data.imports importAll isExported needsData needsIRTrans
      let read ← modules.get i.module
      if let some known := (← get).moduleNameMap[i.module]? then
        let importAll := importAll || known.importAll
        let isExported := isExported || known.isExported
        let needsData := needsData || known.hasData
        let needsIRTrans := needsIRTrans || known.needsIRTrans
        let needsIR := needsIRTrans || importAll
        let irPhases := if irPhases == known.irPhases then irPhases else .all
        if importAll != known.importAll || isExported != known.isExported || needsIRTrans != known.needsIRTrans ||
            needsData != known.hasData || irPhases != known.irPhases then
          let mod := { known with
            importAll, isExported, irPhases, needsIRTrans, hasData := needsData
            parts := if needsData then read.parts else known.parts
            irParts := if needsIR then read.irParts else known.irParts }
          modify fun s => { s with moduleNameMap := s.moduleNameMap.insert i.module mod }
          if let some data := mod.mainModule? then
            go data.imports importAll isExported needsData needsIRTrans
        continue
      let mod : ImportedModule := { i with
        importAll, isExported, irPhases, needsIRTrans, hasData := needsData
        parts := if needsData then read.parts else #[]
        irParts := if needsIR then read.irParts else #[] }
      follow mod
      modify fun s => { s with
        moduleNameMap := s.moduleNameMap.insert i.module mod
        moduleNames := s.moduleNames.push i.module }

/-- An environment as it is after a file's imports, before its first command. -/
public structure KeptState where
  public env : Environment
  /-- The modules in Lean's order, with what is visible of each. -/
  private modules : Array ImportedModule

private def orderedModules (state : ImportState) : Array ImportedModule :=
  state.moduleNames.filterMap (state.moduleNameMap[·]?)

/-- Whether two files see the same of a module. -/
private def _root_.Lean.ImportedModule.isSameAs (left right : ImportedModule) : Bool :=
  left.module == right.module && left.importAll == right.importAll && left.isExported == right.isExported &&
    left.hasData == right.hasData && left.needsIRTrans == right.needsIRTrans && left.irPhases == right.irPhases

/-- Every environment is built with these settings, as `lean` does it for a file that starts with `module`. -/
public structure ImportSettings where
  options : Options
  isModule : Bool
  trustLevel : UInt32 := 1024

private def ImportSettings.level (settings : ImportSettings) : OLeanLevel :=
  if settings.isModule then .exported else .private

/-- Builds the environment for a file's imports from the start. -/
private def buildState (settings : ImportSettings) (imports : Array Import) (resolved : ImportState) :
    IO KeptState := do
  let env ← finalizeImport (leakEnv := true) (loadExts := true) (level := settings.level) resolved imports
    settings.options settings.trustLevel
  return { env, modules := orderedModules resolved }

/--
How the kept state relates to the modules that a file sees: `none` if it has a module that the file doesn't see in the
same way, else the modules to add, and whether the result has Lean's module order.
-/
private def KeptState.fits (state : KeptState) (wanted : Array ImportedModule)
    (positions : Std.HashMap Name Nat) : Option (Array ImportedModule × Bool) := Id.run do
  if state.modules.size > wanted.size then
    return none
  let mut isKept := Array.replicate wanted.size false
  let mut hasLeanOrder := true
  for mod in state.modules, number in 0...* do
    let some position := positions[mod.module]? | return none
    let some other := wanted[position]? | return none
    if !mod.isSameAs other then
      return none
    isKept := isKept.set! position true
    hasLeanOrder := hasLeanOrder && position == number
  let missing := (wanted.zip isKept).filterMap fun (mod, isKept) => if isKept then none else some mod
  return some (missing, hasLeanOrder)

/-- Adds a module's constants to a map, with the checks that `finalizeImport` makes. -/
private def addConstants (constants : Std.HashMap Name ConstantInfo) (data : ModuleData) :
    IO (Std.HashMap Name ConstantInfo) := do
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

/--
Adds the entries of new modules to an array of extension states. Returns the names of the extensions that got some.
The module numbers start at `first`.
-/
private unsafe def addEntries (states : Array EnvExtensionState) (first : Nat) (data : Array ModuleData) :
    IO (Array EnvExtensionState × NameSet) := do
  let mut states := states
  let mut changed : NameSet := {}
  let extensions ← persistentEnvExtensionsRef.get
  let numbers ← mkExtNameMap 0
  for extension in extensions do
    states := extension.toEnvExtension.modifyStateImpl states fun s =>
      { s with importedEntries := s.importedEntries ++ Array.replicate (first + data.size - s.importedEntries.size) #[] }
  for mod in data, offset in 0...* do
    for (name, entries) in mod.entries do
      if let some number := numbers[name]? then
        changed := changed.insert name
        states := extensions[number]!.toEnvExtension.modifyStateImpl states fun s =>
          { s with importedEntries := s.importedEntries.set! (first + offset) entries }
  return (states, changed)

/-- As `addEntries`, for the entries that only running code needs. Extensions without any keep an empty array. -/
private unsafe def addIREntries (states : Array EnvExtensionState) (first : Nat) (data : Array ModuleData) :
    IO (Array EnvExtensionState) := do
  let mut states := states
  let extensions ← persistentEnvExtensionsRef.get
  let numbers ← mkExtNameMap 0
  for mod in data, offset in 0...* do
    for (name, entries) in mod.entries do
      if let some number := numbers[name]? then
        states := extensions[number]!.toEnvExtension.modifyStateImpl states fun s =>
          let missing := first + data.size - s.importedEntries.size
          { s with importedEntries := (s.importedEntries ++ Array.replicate missing #[]).set! (first + offset) entries }
  return states

/-- Continues the import of a scoped extension with the entries of more modules. -/
private def growScoped (extension : ScopedEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState)
    (stack : ScopedEnvExtension.StateStack EnvExtensionEntry EnvExtensionEntry EnvExtensionState)
    (entries : Array (Array (ScopedEnvExtension.Entry EnvExtensionEntry))) :
    ImportM (ScopedEnvExtension.StateStack EnvExtensionEntry EnvExtensionEntry EnvExtensionState) := do
  let [top] := stack.stateStack | throw <| IO.userError "the kept state isn't at the start of a file"
  let mut state := top.state
  let mut scopedEntries := stack.scopedEntries
  for entry in entries.flatten do
    match entry with
    | .global entry => state := extension.descr.addEntry state (← extension.descr.ofOLeanEntry state entry)
    | .scoped ns entry => scopedEntries := scopedEntries.insert ns (← extension.descr.ofOLeanEntry state entry)
  return { stack with stateStack := [{ top with state }], scopedEntries }

/--
Adds modules to a kept state. An extension's state changes only if one of the modules has entries for it, and then its
own import function computes it again; for scoped extensions, such as the `simp` lemmas, it is enough to continue.
-/
private unsafe def growState (settings : ImportSettings) (state : KeptState) (imports : Array Import)
    (added : Array ImportedModule) : IO KeptState := do
  let some data := added.mapM (·.mainModule?) | throw <| IO.userError "a module has no data"
  let irData := added.map (·.irData? false |>.getD default)
  let base := state.env.base.private
  let first := state.modules.size
  let modules := state.modules ++ added
  let mut numbers := base.const2ModIdx
  let mut privateConstants := base.constants.map₁
  let mut publicConstants := state.env.base.public.constants.map₁
  for mod in added, data in data, irData in irData, offset in 0...* do
    let number : ModuleIdx := first + offset
    privateConstants ← addConstants privateConstants data
    for name in data.constNames ++ irData.extraConstNames do
      numbers := numbers.insertIfNew name number
    if settings.isModule && mod.isExported then
      if let some data := mod.publicModule? then
        publicConstants ← addConstants publicConstants data
  -- Modules of other files can have registered extensions since the state was made.
  let extensions ← EnvExtension.ensureExtensionsArraySize base.extensions
  let extGens ← EnvExtension.ensureGensArraySize base.extGens
  let (extensions, changed) ← addEntries extensions first data
  let irBaseExts ← addIREntries (← EnvExtension.ensureExtensionsArraySize base.irBaseExts) first irData
  -- An initializer can register anything, so such modules are only loaded the usual way.
  if changed.contains `Lean.regularInitAttr then
    throw <| IO.userError "a new module has initializers"
  let privateBase : Kernel.Environment := { base with
    const2ModIdx := numbers
    constants := .fromHashMap privateConstants false
    extensions, irBaseExts, extGens
    header := {
      trustLevel := settings.trustLevel, imports, isModule := settings.isModule
      modules := modules.map (·.toEffectiveImport)
      moduleData := base.header.moduleData ++ data
      regions := base.header.regions ++ added.flatMap (fun mod => (mod.parts ++ mod.irParts).map (·.2)) } }
  let mut env : Environment := { state.env with
    base.private := privateBase
    base.public := { privateBase with constants := .fromHashMap publicConstants false, header.regions := #[] }
    serverBaseExts := extensions
    checked := .pure privateBase
    importRealizationCtx? := none }
  let scopedExtensions ← scopedEnvExtensionsRef.get
  for extension in ← persistentEnvExtensionsRef.get do
    if changed.contains extension.name then
      let old := extension.toEnvExtension.getState (asyncMode := .sync) env
      let context := { env, opts := settings.options }
      let newState ← match scopedExtensions.find? (·.ext.name == extension.name) with
        | some scopedExtension =>
          let grown ← growScoped scopedExtension (unsafeCast old.state) (unsafeCast (old.importedEntries.extract first)) context
          pure (unsafeCast grown)
        | none => extension.addImportedFn old.importedEntries context
      env := extension.toEnvExtension.setState (asyncMode := .sync) (log := .unlogged) env
        { old with state := newState }
  -- As Lean does after an import. Otherwise, all threads count references to the tables with atomic operations.
  env ← Runtime.markPersistent env
  let context := { env := unsafeCast env, opts := settings.options, realizeMapRef := ← IO.mkRef {} }
  return { env := { env with importRealizationCtx? := some context }, modules }

/-- How the state for a file was made. -/
public structure StateReport where
  /-- Modules that a kept state didn't have yet. All of them, if no kept state fit. -/
  public addedModules : Nat
  /-- Whether the modules are in the order that Lean gives them. -/
  public hasLeanOrder : Bool
  public resolveMilliseconds : Nat
  public buildMilliseconds : Nat
  /-- Why the best kept state couldn't be extended, so that the state was built from the start. -/
  public extensionProblem : String := ""

/-- Builds a state with exactly these imports, from modules that were read before where possible. -/
public def exactState (settings : ImportSettings) (modules : ReadModules) (kept : Array KeptState)
    (imports : Array Import) : IO (KeptState × StateReport) := do
  -- Lean takes this permission back after every import.
  unsafe enableInitializersExecution
  withImporting do
  let start ← IO.monoMsNow
  let resolved ← resolveImports modules settings.level imports
  let wanted := orderedModules resolved
  let mut positions : Std.HashMap Name Nat := {}
  for mod in wanted, position in 0...* do
    positions := positions.insert mod.module position
  let mut best : Option (KeptState × Array ImportedModule × Bool) := none
  for state in kept do
    if let some (missing, hasLeanOrder) := state.fits wanted positions then
      if best.all fun (_, fewest, _) => missing.size < fewest.size then
        best := some (state, missing, hasLeanOrder)
  let resolvedAt ← IO.monoMsNow
  let mut extensionProblem := if best.isNone then "no kept state fits" else ""
  let mut extended : Option (KeptState × Nat × Bool) := none
  if let some (state, missing, hasLeanOrder) := best then
    try
      extended := some (← unsafe growState settings state imports missing, missing.size, hasLeanOrder)
    catch problem => extensionProblem := toString problem
  let (state, addedModules, hasLeanOrder) ← match extended with
    | some result => pure result
    | none => pure (← buildState settings imports resolved, wanted.size, true)
  let builtAt ← IO.monoMsNow
  return (state, {
    addedModules, hasLeanOrder, extensionProblem
    resolveMilliseconds := resolvedAt - start
    buildMilliseconds := builtAt - resolvedAt })

/--
The environment in which a file starts: a kept state with the file's own name and imports, and without the facts that
Lean has derived on demand for files that started from the same state.
-/
public def KeptState.startFile (state : KeptState) (setup : ModuleSetup) (imports : Array Import) :
    IO Environment := do
  let env := { state.env with base.private.header.imports := imports, base.public.header.imports := imports }
  let env := { env with checked := .pure env.base.private }
  let env := env.setMainModule setup.name |>.setModulePackage setup.package?
  let realizeMapRef ← IO.mkRef {}
  return { env with importRealizationCtx? := env.importRealizationCtx?.map fun context => { context with realizeMapRef } }

end Loial
