module

public import Lean.Environment
import all Lean.Environment
import all Lean.ScopedEnvExtension
import all Lean.Compiler.InitAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.ModPkgExt

/-!
# States after imports, without reading a file twice

Lean's `importModules` reads modules, decides how much of each is visible, and builds an environment from them. Its
parts are used here one by one, so that a worker reads each module once and can build many environments from it.

`growState` goes further: it takes an environment that was built for some imports and adds modules to it, as Lean's
import would do if they came last.

A file starts from a state that shows exactly what it imports, never more. With more, a file could pass that Lean
rejects, and proof searches could find what isn't there.
-/

namespace Loial
open Lean

/-- The parts of a compiled module that a worker has read or made. They stay in memory until the worker ends. -/
public structure ReadModule where
  /-- What importers see, what only editors need, and everything. -/
  public parts : Array (ModuleData × CompactedRegion) := #[]
  public irParts : Array (ModuleData × CompactedRegion) := #[]
  deriving Inhabited

/-- Where a module comes from. Modules with equal keys have equal content, whichever folder they are in. -/
public structure ModuleSource where
  public key : String
  /-- Empty if the worker has made the module itself. -/
  public parts : Array System.FilePath := #[]
  public irParts : Array System.FilePath := #[]
  deriving FromJson

public structure ReadModules where
  private artifacts : NameMap ImportArtifacts
  private known : IO.Ref (Std.HashMap String ReadModule)
  /-- For the current request. Modules that aren't listed are found by Lean's search path. -/
  private sources : IO.Ref (Std.HashMap Name ModuleSource)

public def ReadModules.new (artifacts : NameMap ImportArtifacts) : IO ReadModules :=
  return { artifacts, known := ← IO.mkRef {}, sources := ← IO.mkRef {} }

public def ReadModules.setSources (modules : ReadModules) (sources : Std.HashMap Name ModuleSource) : BaseIO Unit :=
  modules.sources.set sources

private def ReadModules.keyOf (modules : ReadModules) (name : Name) : BaseIO String :=
  return (← modules.sources.get)[name]?.elim name.toString (·.key)

public def ReadModules.add (modules : ReadModules) (key : String) (module : ReadModule) : BaseIO Unit :=
  modules.known.modify (·.insert key module)

public def ReadModules.find? (modules : ReadModules) (key : String) : BaseIO (Option ReadModule) :=
  return (← modules.known.get)[key]?

/-- Reads a module if it hasn't been read before. -/
public def ReadModules.read (modules : ReadModules) (source : ModuleSource) : IO ReadModule := do
  if let some known ← modules.find? source.key then
    return known
  if source.parts.isEmpty then
    throw <| IO.userError s!"the worker no longer has {source.key}"
  let read : ReadModule :=
    { parts := ← readModuleDataParts source.parts, irParts := ← readModuleDataParts source.irParts }
  modules.add source.key read
  return read

/-- Reads the parts that the request or a setup names, or those next to the module's `.olean` file. -/
private def ReadModules.get (modules : ReadModules) (name : Name) : IO ReadModule := do
  if let some source := (← modules.sources.get)[name]? then
    return ← modules.read source
  let key := name.toString
  if let some known ← modules.find? key then
    return known
  let read : ReadModule ← match modules.artifacts.find? name with
    | some artifacts => pure {
        parts := ← readModuleDataParts (artifacts.oleanParts (inServer := false))
        irParts := ← readModuleDataParts artifacts.irParts }
    | none => pure { parts := ← readModuleDataPartsOfMod name, irParts := ← readIRPartsOfMod name }
  modules.add key read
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
  /-- The keys of the modules, which say what their content is. -/
  public keys : Array String

private def orderedModules (state : ImportState) : Array ImportedModule :=
  state.moduleNames.filterMap (state.moduleNameMap[·]?)

/--
Modules whose initializers have all run in this process.

Lean runs a module's initializers once per process (`interpretedModInits`). If the first file sees the module only for
run time, Lean skips most of them but counts the module as done, and a later file would miss them. So this list is kept
in addition.
-/
private initialize fullyInitialized : IO.Ref NameSet ← IO.mkRef {}

private def hasInitializers (data : ModuleData) : Bool :=
  data.entries.any fun (name, entries) => name == `Lean.regularInitAttr && !entries.isEmpty

/-- Whether Lean's import would run an initializer for this module now. -/
private def _root_.Lean.ImportedModule.needsInitialization (mod : ImportedModule) : IO Bool := do
  unless [mod.mainModule?, mod.irData? false].any (·.any hasInitializers) do
    return false
  let ran ← if mod.irPhases == .runtime then interpretedModInits.get else fullyInitialized.get
  return !ran.contains mod.module

/--
Whether a module of a kept state can become what a file sees of it: `none` if not, and otherwise whether anything has to
be added. A state can't give anything back.
-/
private def _root_.Lean.ImportedModule.canBecome (kept wanted : ImportedModule) : IO (Option Bool) := do
  let fits := kept.importAll == wanted.importAll && (!kept.hasData || wanted.hasData) &&
    (!kept.isExported || wanted.isExported) && (!kept.needsIRTrans || wanted.needsIRTrans) &&
    kept.irParts.size ≤ wanted.irParts.size
  let sameCode := kept.needsIRTrans == wanted.needsIRTrans && kept.irPhases == wanted.irPhases &&
    kept.irParts.size == wanted.irParts.size
  if !fits || (!sameCode && (← wanted.needsInitialization)) then
    return none
  return some (!sameCode || kept.isExported != wanted.isExported || kept.hasData != wanted.hasData)

/-- Every environment is built with these settings, as `lean` does it for a file that starts with `module`. -/
public structure ImportSettings where
  options : Options
  isModule : Bool
  trustLevel : UInt32 := 1024

private def ImportSettings.level (settings : ImportSettings) : OLeanLevel :=
  if settings.isModule then .exported else .private

/-- The modules that a file sees, and how. -/
public structure WantedModules where
  private modules : Array ImportedModule
  private keys : Array String
  private positions : Std.HashMap Name Nat

/-- How a kept state has to be changed for a file. -/
private structure Fit where
  state : KeptState
  missing : Array ImportedModule := #[]
  missingKeys : Array String := #[]
  /-- Modules of which the file sees more, with their numbers. -/
  widened : Array (ModuleIdx × ImportedModule) := #[]

private def Fit.cost (fit : Fit) : Nat := fit.missing.size + fit.widened.size

/-- An error says what the state has that the file doesn't see. -/
private def KeptState.fits (state : KeptState) (wanted : WantedModules) : IO (Except String Fit) := ExceptT.run do
  let mut isKept := Array.replicate wanted.modules.size false
  let mut widened := #[]
  for mod in state.modules, key in state.keys, number in 0...* do
    let some position := wanted.positions[mod.module]? | throw s!"{mod.module} isn't imported"
    let some other := wanted.modules[position]? | throw s!"{mod.module} has no place"
    if wanted.keys[position]? != some key then
      throw s!"{mod.module} has changed"
    match ← mod.canBecome other with
    | none => throw s!"{mod.module} is imported in another way"
    | some true => widened := widened.push (number, other)
    | some false => pure ()
    isKept := isKept.set! position true
  let missing := (wanted.modules.zip isKept).filterMap fun (mod, isKept) => if isKept then none else some mod
  let missingKeys := (wanted.keys.zip isKept).filterMap fun (key, isKept) => if isKept then none else some key
  return { state, missing, missingKeys, widened }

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
Adds the entries of modules to an array of extension states, each with its module's number. `count` is the number of all
modules. Returns the names of the extensions that got some.
-/
private unsafe def addEntries (states : Array EnvExtensionState) (count : Nat)
    (data : Array (ModuleIdx × ModuleData)) : IO (Array EnvExtensionState × NameSet) := do
  let mut states := states
  let mut changed : NameSet := {}
  let extensions ← persistentEnvExtensionsRef.get
  let numbers ← mkExtNameMap 0
  for extension in extensions do
    states := extension.toEnvExtension.modifyStateImpl states fun s =>
      { s with importedEntries := s.importedEntries ++ Array.replicate (count - s.importedEntries.size) #[] }
  for (module, data) in data do
    for (name, entries) in data.entries do
      if let some number := numbers[name]? then
        changed := changed.insert name
        states := extensions[number]!.toEnvExtension.modifyStateImpl states fun s =>
          { s with importedEntries := s.importedEntries.set! module entries }
  return (states, changed)

/--
As `addEntries`, for the entries that only running code needs, each with its module's number. `count` is the number of
modules. Extensions without any entries keep an empty array.
-/
private unsafe def addIREntries (states : Array EnvExtensionState) (count : Nat)
    (data : Array (ModuleIdx × ModuleData)) : IO (Array EnvExtensionState) := do
  let mut states := states
  let extensions ← persistentEnvExtensionsRef.get
  let numbers ← mkExtNameMap 0
  for (module, data) in data do
    for (name, entries) in data.entries do
      if let some number := numbers[name]? then
        states := extensions[number]!.toEnvExtension.modifyStateImpl states fun s =>
          let missing := count - s.importedEntries.size
          { s with importedEntries := (s.importedEntries ++ Array.replicate missing #[]).set! module entries }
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
private unsafe def growState (settings : ImportSettings) (fit : Fit) (imports : Array Import) : IO KeptState := do
  let { state, missing := added, missingKeys := addedKeys, widened } := fit
  let first := state.modules.size
  let modules := widened.foldl (fun modules (number, mod) => modules.set! number mod) state.modules ++ added
  let base := state.env.base.private
  let numbered : Array (ModuleIdx × ImportedModule) := added.mapIdx fun offset mod => (first + offset, mod)
  -- Modules that are new, and those of which only running code was visible.
  let withNewData := widened.filter (fun (number, mod) => mod.hasData && !(state.modules[number]?.any (·.hasData))) ++ numbered
  -- An initializer can register anything, so a module's first import is the usual one.
  for (_, mod) in withNewData do
    if ← mod.needsInitialization then
      throw <| IO.userError s!"the initializers of {mod.module} haven't run"
  let some newData := withNewData.mapM fun (number, mod) => mod.mainModule?.map ((number, ·))
    | throw <| IO.userError "a module has no data"
  let code := (widened ++ numbered).map fun (number, mod) =>
    (number, mod.irData? false |>.getD default)
  let mut numbers := base.const2ModIdx
  let mut privateConstants := base.constants.map₁
  let mut publicConstants := state.env.base.public.constants.map₁
  let mut moduleData := base.header.moduleData ++ added.map fun _ => default
  for (number, data) in newData do
    privateConstants ← addConstants privateConstants data
    moduleData := moduleData.set! number data
    for name in data.constNames do
      numbers := numbers.insertIfNew name number
  for (number, data) in code do
    for name in data.extraConstNames do
      numbers := numbers.insertIfNew name number
  if settings.isModule then
    for (number, mod) in widened ++ numbered do
      let wasThere := state.modules[number]?.any fun old => old.isExported && old.hasData == mod.hasData
      if mod.isExported && !wasThere then
        if let some data := mod.publicModule? then
          publicConstants ← addConstants publicConstants data
  -- Modules of other files can have registered extensions since the state was made.
  let extensions ← EnvExtension.ensureExtensionsArraySize base.extensions
  let extGens ← EnvExtension.ensureGensArraySize base.extGens
  let (extensions, changed) ← addEntries extensions modules.size newData
  let irBaseExts ← addIREntries (← EnvExtension.ensureExtensionsArraySize base.irBaseExts) modules.size code
  let privateBase : Kernel.Environment := { base with
    const2ModIdx := numbers
    constants := .fromHashMap privateConstants false
    extensions, irBaseExts, extGens
    header := {
      trustLevel := settings.trustLevel, imports, isModule := settings.isModule
      modules := modules.map (·.toEffectiveImport)
      moduleData
      regions := base.header.regions ++ withNewData.flatMap (fun (_, mod) => (mod.parts ++ mod.irParts).map (·.2)) } }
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
          let grown ← growScoped scopedExtension (unsafeCast old.state) (unsafeCast (newData.map fun (number, _) => old.importedEntries[number]!)) context
          pure (unsafeCast grown)
        | none => extension.addImportedFn old.importedEntries context
      env := extension.toEnvExtension.setState (asyncMode := .sync) (log := .unlogged) env
        { old with state := newState }
  -- As Lean does after an import. Otherwise, all threads count references to the tables with atomic operations.
  env ← Runtime.markPersistent env
  let context := { env := unsafeCast env, opts := settings.options, realizeMapRef := ← IO.mkRef {} }
  return { env := { env with importRealizationCtx? := some context }, modules, keys := state.keys ++ addedKeys }

/-- How the state for a file was made. -/
public structure StateReport where
  /-- Modules that a kept state didn't have yet. All of them, if no kept state fit. -/
  public addedModules : Nat
  /-- Modules that were kept, but of which the file sees more than the state showed. -/
  public widenedModules : Nat := 0
  /-- Why no kept state could be extended, so that the state was built from the start. -/
  public extensionProblem : String := ""
  public resolveMilliseconds : Nat
  public buildMilliseconds : Nat

public def resolve (settings : ImportSettings) (modules : ReadModules) (imports : Array Import) :
    IO WantedModules := do
  let wanted := orderedModules (← resolveImports modules settings.level imports)
  let mut positions : Std.HashMap Name Nat := {}
  for mod in wanted, position in 0...* do
    positions := positions.insert mod.module position
  return { modules := wanted, keys := ← wanted.mapM (modules.keyOf ·.module), positions }

/--
Runs the initializers that Lean skipped when it met a module for the first time, because only its code for run time was
visible then. This is the end of `runInitAttrForMod`. Returns whether there were any.
-/
private unsafe def runSkippedInitializers (env : Environment) (options : Options) (modules : NameSet) : IO Bool := do
  let mut found := false
  for mod in env.header.modules, number in 0...* do
    if modules.contains mod.module then
      let entries := regularInitAttr.ext.getModuleEntries env number
      let entries := entries ++ (regularInitAttr.ext.getModuleIREntries env number).filter (!entries.contains ·)
      for (declaration, initializer) in entries do
        -- Those marked with `meta` ran at that time.
        unless isMarkedMeta env declaration do
          found := true
          if initializer.isAnonymous then
            let act ← IO.ofExcept <| env.evalConst (checkMeta := false) (IO Unit) options declaration
            act
          else
            runInit env options declaration initializer
  return found

private def stateOf (settings : ImportSettings) (imports : Array Import) (modules : Array ImportedModule)
    (keys : Array String) : IO KeptState := do
  let resolved : ImportState := {
    moduleNameMap := modules.foldl (fun map mod => map.insert mod.module mod) {}
    moduleNames := modules.map (·.module) }
  let complete := modules.filter (·.irPhases != .runtime)
  let (known, started) := (← fullyInitialized.get, ← interpretedModInits.get)
  let late := complete.filter fun mod => !known.contains mod.module && started.contains mod.module
  let build := finalizeImport (leakEnv := true) (loadExts := true) (level := settings.level) resolved imports
    settings.options settings.trustLevel
  let mut env ← build
  if !late.isEmpty then
    if ← unsafe runSkippedInitializers env settings.options (late.foldl (·.insert ·.module) {}) then
      -- They can have registered extensions.
      env ← build
  fullyInitialized.modify fun known => complete.foldl (·.insert ·.module) known
  return { env, modules, keys }

/-- Lean takes the permission to run initializers back after every import. -/
private def importing (act : IO α) : IO α := do
  unsafe enableInitializersExecution
  withImporting act

/-- Makes a state that shows exactly what a file imports, from the kept state that needs the fewest changes. -/
public def makeState (settings : ImportSettings) (modules : ReadModules) (kept : Array KeptState)
    (imports : Array Import) : IO (KeptState × StateReport) := importing do
  let start ← IO.monoMsNow
  let wanted ← resolve settings modules imports
  let mut best : Option Fit := none
  let mut problem := ""
  for state in kept do
    match ← state.fits wanted with
    | .error reason => if problem.isEmpty then problem := reason
    | .ok fit => if best.all (fit.cost < ·.cost) then best := some fit
  let resolvedAt ← IO.monoMsNow
  let mut made : Option (KeptState × Nat × Nat) := none
  if let some fit := best then
    problem := ""
    if fit.cost == 0 then
      made := some (fit.state, 0, 0)
    else
      try
        made := some (← unsafe growState settings fit imports, fit.missing.size, fit.widened.size)
      catch error => problem := toString error
  let (state, addedModules, widenedModules) ← match made with
    | some result => pure result
    | none => pure (← stateOf settings imports wanted.modules wanted.keys, wanted.modules.size, 0)
  return (state, {
    addedModules, widenedModules, extensionProblem := problem
    resolveMilliseconds := resolvedAt - start
    buildMilliseconds := (← IO.monoMsNow) - resolvedAt })

/-- How many of some files see each part of a module. -/
private structure Counts where
  seen : Nat := 0
  exported : Nat := 0
  data : Nat := 0
  code : Nat := 0
  runtime : Nat := 0
  comptime : Nat := 0
  irParts : Nat := 0

/-- Modules that a file sees with `import all` aren't counted: such files are few. -/
private def countModules (files : Array WantedModules) : Std.HashMap Name Counts := Id.run do
  let one (condition : Bool) := if condition then 1 else 0
  let mut counts : Std.HashMap Name Counts := {}
  for file in files do
    for mod in file.modules do
      if !mod.importAll then
        let count := counts.getD mod.module {}
        counts := counts.insert mod.module {
          seen := count.seen + 1
          exported := count.exported + one mod.isExported
          data := count.data + one mod.hasData
          code := count.code + one mod.needsIRTrans
          runtime := count.runtime + one (mod.irPhases != .comptime)
          comptime := count.comptime + one (mod.irPhases != .runtime)
          irParts := count.irParts + one (!mod.irParts.isEmpty) }
  return counts

/--
States to start from, chosen by what the given files import: one with what all of them see, and one with what at least
half of them see. What a file sees comes with everything that this needs, so both are complete in themselves. They show
of a module only what all files see of it for which the state is meant, because a state can't give anything back.
-/
public def sharedStates (settings : ImportSettings) (modules : ReadModules) (files : Array (Array Import)) :
    IO (Array KeptState) := importing do
  let files ← files.mapM (resolve settings modules)
  let counts := countModules files
  let mut states := #[]
  let half := (files.size + 1) / 2
  for enough in if half == files.size then [half] else [files.size, half] do
    let isChosen (name : Name) := counts[name]?.any (·.seen ≥ enough)
    let size := counts.fold (init := 0) fun size name _ => if isChosen name then size + 1 else size
    let fitting := files.filter fun file =>
      (file.modules.filter fun mod => !mod.importAll && isChosen mod.module).size == size
    let some first := fitting[0]? | continue
    let counts := countModules fitting
    let mut chosen := #[]
    let mut keys := #[]
    for mod in first.modules, key in first.keys do
      if mod.importAll || !isChosen mod.module then
        continue
      let count := counts.getD mod.module {}
      let read ← modules.get mod.module
      let hasData := count.data == count.seen
      let irPhases :=
        if count.runtime == count.seen && count.comptime == count.seen then .all
        else if count.comptime == count.seen then .comptime else .runtime
      chosen := chosen.push {
        module := mod.module, importAll := false, isExported := count.exported == count.seen, isMeta := false
        irPhases, hasData, needsIRTrans := count.code == count.seen
        parts := if hasData then read.parts else #[]
        irParts := if count.irParts == count.seen then read.irParts else #[] }
      keys := keys.push key
    states := states.push (← stateOf settings #[{ module := `Init }] chosen keys)
  return states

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
