module

public import Lean.Environment
public import Lean.Data.Json
public import LoialWorker.Initializers
import all LoialWorker.Initializers
import all Lean.Environment
import all Lean.ScopedEnvExtension
import all Lean.Compiler.InitAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.ModPkgExt
import all Lean.Util.CollectAxioms
import all Lean.ExtraModUses

/-!
# States after imports, without reading a file twice

Lean's `importModules` reads modules, decides how much of each is visible, and builds an environment from them. Its
parts are used here one by one, so that a worker reads each module once and can build many environments from it.

`growState` goes further: it takes an environment that was built for some imports and adds modules to it. The result has
to be what Lean's import gives. In particular, extensions process the entries of modules in the order in which Lean
visits them, and that can matter: the last instance or macro of the same priority wins.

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
  for i in imports do
    if i.module.isAnonymous then
      throw <| IO.userError "import failed, trying to import module with anonymous name"
  let (_, state) ← (go imports (importAll := true) (isExported := level < .private) (needsData := true)
    (needsIRTrans := false)).run {}
  if level < .private then
    for i in imports do
      if let some mod := state.moduleNameMap[i.module]?.bind (·.mainModule?) then
        if !mod.isModule then
          throw <| IO.userError s!"cannot import non-`module` {i.module} from `module`"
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
  /-- For each module, its place in the order in which extensions have processed them. -/
  private places : Array Nat

/-- Whether the module is among the imports. -/
public def KeptState.sees (state : KeptState) (name : Name) : Bool :=
  state.env.getModuleIdx? name |>.isSome

private def orderedModules (state : ImportState) : Array ImportedModule :=
  state.moduleNames.filterMap (state.moduleNameMap[·]?)

/--
Modules whose initializers have all run in this process.

Lean runs a module's initializers once per process (`interpretedModInits`). If the first file sees the module only for
run time, Lean skips most of them but counts the module as done, and a later file would miss them. So this list is kept
in addition.
-/
private initialize fullyInitialized : IO.Ref NameSet ← IO.mkRef {}

/-- Whether Lean's import would run an initializer for this module now. -/
private def _root_.Lean.ImportedModule.needsInitialization (mod : ImportedModule) : IO Bool := do
  unless hasVisibleInitializers mod do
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
  /-- For each module of the state, and then for each missing one, its place in the file's order. -/
  places : Array Nat := #[]
  /-- Whether the file has the modules of the state in the order of the state. -/
  isInOrder : Bool := true

private def Fit.cost (fit : Fit) : Nat := fit.missing.size + fit.widened.size + if fit.isInOrder then 0 else 1

/-- The numbers of modules, sorted by their places. -/
private def sortedByPlace (places : Array Nat) : Array Nat :=
  let numbers := Array.replicate (places.foldl (max · <| · + 1) 0) none
  (places.zipIdx.foldl (fun numbers (place, number) => numbers.set! place (some number)) numbers).filterMap id

/-- An error says what the state has that the file doesn't see. -/
private def KeptState.fits (state : KeptState) (wanted : WantedModules) : IO (Except String Fit) := ExceptT.run do
  let mut isKept := Array.replicate wanted.modules.size false
  let mut widened := #[]
  let mut places := #[]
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
    places := places.push position
  let mut last := 0
  let mut isInOrder := true
  for number in sortedByPlace state.places do
    isInOrder := isInOrder && last ≤ places[number]!
    last := places[number]!
  let missing := (wanted.modules.zip isKept).filterMap fun (mod, isKept) => if isKept then none else some mod
  let missingKeys := (wanted.keys.zip isKept).filterMap fun (key, isKept) => if isKept then none else some key
  let missingPlaces := isKept.zipIdx.filterMap fun (isKept, position) => if isKept then none else some position
  return { state, missing, missingKeys, widened, places := places ++ missingPlaces, isInOrder }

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
Whether an extension's state can be continued with the entries of new modules, instead of processing all entries again.
That is right only if the file has the earlier modules in the same order, and all new ones after them. Modules without
entries for the extension don't matter. `sorted` has all modules in the file's order.
-/
private def canContinue (entries : Array (Array α)) (oldPlaces : Array Nat) (isNew : Array Bool) (sorted : Array Nat) :
    Bool := Id.run do
  let mut last := 0
  let mut foundNew := false
  for number in sorted do
    if entries[number]!.isEmpty then
      continue
    if isNew[number]! then
      foundNew := true
    else
      let place := oldPlaces[number]!
      if foundNew || place < last then
        return false
      last := place
  return true

/-- What a part of the work on a state took. -/
public structure Step where
  public name : String
  public microseconds : Nat
  /-- Whether this is an extension that had to process all of its entries again. -/
  public isExtension : Bool := false
  deriving ToJson

/--
Extensions whose import function uses the place of a module's entries as the module's number. All others in Lean and the
packages of our library only go through the entries.
-/
private def wantsModuleNumbers : List Name :=
  -- Initializers have run already.
  [regularInitAttr.ext.name, exportedAxiomsExt.name, indirectModUseExt.name]

/--
Adds modules to a kept state. An extension's state changes only if one of the modules has entries for it, or if the file
has the modules in another order. Then its own import function computes it again. For scoped extensions, such as the
`simp` lemmas, it can be enough to continue.
-/
private unsafe def growState (settings : ImportSettings) (fit : Fit) (imports : Array Import) :
    IO (KeptState × Array Step) := do
  let steps ← IO.mkRef #[]
  let started ← IO.mkRef (← IO.monoNanosNow)
  let finish (name : String) (isExtension : Bool := false) : IO Unit := do
    let now ← IO.monoNanosNow
    let microseconds := (now - (← started.get)) / 1000
    steps.modify (·.push ({ name, isExtension, microseconds } : Step))
    started.set now
  let { state, missing := added, missingKeys := addedKeys, widened, places, isInOrder } := fit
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
  finish "constants"
  -- Modules of other files can have registered extensions since the state was made.
  let extensions ← EnvExtension.ensureExtensionsArraySize base.extensions
  let extGens ← EnvExtension.ensureGensArraySize base.extGens
  let (extensions, changed) ← addEntries extensions modules.size newData
  -- Extensions that weren't there when the state was made know nothing of its modules.
  let isLate (extension : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) :=
    extension.toEnvExtension.idx ≥ base.extensions.size
  let mut extensions := extensions
  for extension in ← persistentEnvExtensionsRef.get do
    if isLate extension then
      let entries := moduleData.map fun data => (data.entries.find? (·.1 == extension.name)).elim #[] (·.2)
      extensions := extension.toEnvExtension.modifyStateImpl extensions fun s => { s with importedEntries := entries }
  finish "entries"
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
  let sorted := sortedByPlace places
  let isNew := newData.foldl (fun isNew (number, _) => isNew.set! number true) (Array.replicate modules.size false)
  let newInOrder := sorted.filter (isNew[·]!)
  finish "environment"
  let scopedExtensions ← scopedEnvExtensionsRef.get
  for extension in ← persistentEnvExtensionsRef.get do
    let late := isLate extension
    if !late && isInOrder && !changed.contains extension.name then
      continue
    let old := extension.toEnvExtension.getState (asyncMode := .sync) env
    let context := { env, opts := settings.options }
    let continues := !late && canContinue old.importedEntries state.places isNew sorted
    if continues && !changed.contains extension.name then
      continue
    let newState ← match (if continues then scopedExtensions.find? (·.ext.name == extension.name) else none) with
      | some scopedExtension =>
        let entries := newInOrder.map (old.importedEntries[·]!)
        let grown ← growScoped scopedExtension (unsafeCast old.state) (unsafeCast entries) context
        pure (unsafeCast grown)
      | none =>
        let isByNumber := wantsModuleNumbers.contains extension.name
        extension.addImportedFn (if isByNumber then old.importedEntries else sorted.map (old.importedEntries[·]!)) context
    env := extension.toEnvExtension.setState (asyncMode := .sync) (log := .unlogged) env { old with state := newState }
    finish extension.name.toString (isExtension := !continues)
  -- Attributes can have been registered since the state was made, too.
  env ← updateEnvAttributes env
  -- Lean marks an environment as permanent after an import. That would keep the memory of each grown state forever.
  let context := { env := unsafeCast env, opts := settings.options, realizeMapRef := ← IO.mkRef {} }
  return ({
    env := { env with importRealizationCtx? := some context }, modules, keys := state.keys ++ addedKeys, places }, ← steps.get)

/-- How the state for a file was made. -/
public structure StateReport where
  /-- Modules that a kept state didn't have yet. All of them, if no kept state fit. -/
  public addedModules : Nat
  /-- Modules that were kept, but of which the file sees more than the state showed. -/
  public widenedModules : Nat := 0
  /-- Extensions that had to process all of their entries again. -/
  public steps : Array Step := #[]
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

/-- Why a file with these imports can't be checked in this process, if so. -/
public def WantedModules.whyNotHere? (wanted : WantedModules) : IO (Option String) :=
  Loial.whyNotHere? (levelsOf wanted.modules) wanted.positions.contains

/--
Shares files out to processes. The first index is for the process, and the second one for groups that it can check one
after the other: all files of a group initialize the same, and a later group nothing less than an earlier one. The files
of one group have to be finished before the next one begins.
-/
public def shareOut (settings : ImportSettings) (modules : ReadModules) (files : Array (Array Import)) :
    IO (Array (Array (Array Nat))) := do
  let mut groups : Array (NameMap Nat × Array Nat) := #[]
  for imports in files, file in 0...* do
    -- A file whose imports can't be found fails in any process.
    let levels ← try
        let wanted ← resolve settings modules imports
        pure (levelsOf wanted.modules)
      catch _ => pure {}
    match groups.findIdx? fun (others, _) => isWithin levels others && isWithin others levels with
    | some number => groups := groups.modify number fun (levels, files) => (levels, files.push file)
    | none => groups := groups.push (levels, #[file])
  let mut processes : Array (Array (NameMap Nat × Array Nat)) := #[]
  for group in groups.qsort (·.1.size < ·.1.size) do
    match processes.findIdx? (·.back?.any (isWithin ·.1 group.1)) with
    | some number => processes := processes.modify number (·.push group)
    | none => processes := processes.push #[group]
  return processes.map (·.map (·.2))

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
  -- What earlier files have changed must be noted before initializers change the same.
  discard findChangedReferences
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
  noteInitialized env settings.options (levelsOf modules)
  return { env, modules, keys, places := Array.range modules.size }

/-- Lean takes the permission to run initializers back after every import. -/
private def importing (act : IO α) : IO α := do
  unsafe enableInitializersExecution
  withImporting act

/--
Makes a state that shows exactly what a file imports, from the kept state that needs the fewest changes. The result is a
text if the file can't be checked in this process.
-/
public def makeState (settings : ImportSettings) (modules : ReadModules) (kept : Array KeptState)
    (imports : Array Import) : IO (String ⊕ KeptState × StateReport) := importing do
  let start ← IO.monoMsNow
  let wanted ← resolve settings modules imports
  if let some reason ← wanted.whyNotHere? then
    return .inl reason
  let mut best : Option Fit := none
  let mut problem := ""
  for state in kept do
    match ← state.fits wanted with
    | .error reason => if problem.isEmpty then problem := reason
    | .ok fit => if best.all (fit.cost < ·.cost) then best := some fit
  let resolvedAt ← IO.monoMsNow
  let mut steps := #[]
  let mut made : Option (KeptState × Nat × Nat) := none
  if let some fit := best then
    problem := ""
    if fit.cost == 0 then
      made := some (fit.state, 0, 0)
    else
      try
        let (state, taken) ← unsafe growState settings fit imports
        steps := taken
        made := some (state, fit.missing.size, max fit.widened.size (if fit.isInOrder then 0 else 1))
      catch error => problem := toString error
  let (state, addedModules, widenedModules) ← match made with
    | some result => pure result
    | none => pure (← stateOf settings imports wanted.modules wanted.keys, wanted.modules.size, 0)
  return .inr (state, {
    addedModules, widenedModules, steps, extensionProblem := problem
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
Gives all extensions that import nothing their first state again. Some of them hold a reference to a cache, which would
otherwise pass from one file to the next.
-/
private unsafe def withFreshStates (env : Environment) : IO Environment := do
  let isPersistent := (← persistentEnvExtensionsRef.get).foldl (init := ({} : Std.HashSet Nat))
    fun all extension => all.insert extension.toEnvExtension.idx
  let mut env := env
  for extension in ← EnvExtension.envExtensionsRef.get do
    if !isPersistent.contains extension.idx then
      env := extension.setState (asyncMode := .sync) (log := .unlogged) env (← extension.mkInitial)
  return env

/--
The environment in which a file starts: a kept state with the file's own name and imports, and without the facts that
Lean has derived on demand for files that started from the same state.
-/
public def KeptState.startFile (state : KeptState) (setup : ModuleSetup) (imports : Array Import) :
    IO Environment := do
  let env := { state.env with base.private.header.imports := imports, base.public.header.imports := imports }
  let env := { env with checked := .pure env.base.private }
  let env ← unsafe withFreshStates env
  let env := env.setMainModule setup.name |>.setModulePackage setup.package?
  let realizeMapRef ← IO.mkRef {}
  return { env with importRealizationCtx? := env.importRealizationCtx?.map fun context => { context with realizeMapRef } }

end Loial
