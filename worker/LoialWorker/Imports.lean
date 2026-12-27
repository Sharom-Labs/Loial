module

public import Lean.Environment
public import Lean.Data.Json
import Std.Data.HashMap.AdditionalOperations
public import LoialWorker.Initializers
public import LoialWorker.Fingerprint
import LoialWorker.Versions
import all LoialWorker.Initializers
import all Lean.Environment
import all Lean.ScopedEnvExtension
import all Lean.Compiler.InitAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.ModPkgExt
import all Lean.Util.CollectAxioms
import all Lean.ExtraModUses
import all Lean.Namespace
import Lean.Parser.Extension
import Lean.Elab.Tactic.Basic
import Lean.Elab.Command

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
  /-- Whether any part of it has initializers, and whether it defines syntax, if somebody has looked. -/
  public traits? : Option (Bool × Bool) := none
  deriving Inhabited

/-- What a part of the work on a state took. -/
public structure Step where
  public name : String
  public microseconds : Nat
  /-- Whether this is an extension that had to process all of its entries again. -/
  public isExtension : Bool := false
  deriving ToJson

/-- Where a module comes from. Modules with equal keys have equal content, whichever folder they are in. -/
public structure ModuleSource where
  public key : String
  /-- Empty if the worker has made the module itself. -/
  public parts : Array System.FilePath := #[]
  public irParts : Array System.FilePath := #[]
  deriving FromJson

/-- What can be said about a module once, without reading it again for every file. -/
private structure ModuleFacts where
  /-- A small number that stands for the module with this key. -/
  id : Nat
  key : String
  print : Fingerprint
  /-- Whether any part of it has initializers. -/
  initializes : Bool
  /-- Whether it can change what a text means: it has syntax, macros, or elaborators. -/
  definesSyntax : Bool
  deriving Inhabited

/-- What a module of the project adds to the syntax. -/
private structure OwnSyntax where
  print : Fingerprint
  /-- The kinds of syntax for which this module has macros or elaborators. -/
  kinds : Array Name := #[]
  /-- Whether one of them comes from another module, so that a macro elsewhere can lead to it. -/
  extendsOthers : Bool := false
  deriving Inhabited

public structure ReadModules where
  private artifacts : NameMap ImportArtifacts
  private known : IO.Ref (Std.HashMap String ReadModule)
  /-- The modules that Lean's search path finds, again by name. Every import looks here. -/
  private byName : IO.Ref (Std.HashMap Name ReadModule)
  /-- What is known about all modules with the keys that were in use. It takes a look at every entry of a module. -/
  private factsOfAll : IO.Ref (Std.HashMap (Name × String) ModuleFacts)
  /-- Those with the keys that are in use now. -/
  private facts : IO.Ref (Std.HashMap Name ModuleFacts)
  /-- For the current request. Modules that aren't listed are found by Lean's search path. -/
  private sources : IO.Ref (Std.HashMap Name ModuleSource)
  /-- For modules that the driver knows, a hash of everything that they were made from. -/
  private origins : IO.Ref (Std.HashMap Name String)
  /-- What `ownSyntaxOf` has found for modules of the project, with their origins. -/
  private syntaxOfOwn : IO.Ref (Std.HashMap Name (String × OwnSyntax))
  /-- The modules of the project. The others belong to its dependencies. -/
  private ownModules : IO.Ref NameSet

public def ReadModules.addOrigins (modules : ReadModules) (origins : Array (String × String)) (areOwn : Bool) :
    BaseIO Unit := do
  if areOwn then
    modules.ownModules.modify fun known => origins.foldl (init := known) (·.insert ·.1.toName)
    -- What was read from another version doesn't count anymore.
    let before ← modules.origins.get
    if origins.any fun (name, origin) => before[name.toName]?.any (· != origin) then
      -- What stands for the syntax of a module includes functions of other modules that it calls.
      modules.syntaxOfOwn.set {}
    for (name, origin) in origins do
      if before[name.toName]?.any (· != origin) then
        modules.byName.modify (·.erase name.toName)
        modules.facts.modify (·.erase name.toName)
  modules.origins.modify fun known => origins.foldl (init := known) fun known (name, origin) =>
    known.insert name.toName origin

/-- Tells where more modules of packages are. -/
public def ReadModules.withArtifacts (modules : ReadModules) (artifacts : NameMap ImportArtifacts) : ReadModules :=
  { modules with artifacts := artifacts.foldl (init := modules.artifacts) (·.insert · ·) }

public def ReadModules.new (artifacts : NameMap ImportArtifacts) : IO ReadModules :=
  return {
    artifacts, known := ← IO.mkRef {}, byName := ← IO.mkRef {}, factsOfAll := ← IO.mkRef {}
    facts := ← IO.mkRef {}, sources := ← IO.mkRef {}, origins := ← IO.mkRef {}, syntaxOfOwn := ← IO.mkRef {}
    ownModules := ← IO.mkRef {} }

/--
The same for another worktree, where the same names can stand for other modules. Everything that is known by the name of a
module of the project starts anew, in places of its own, so that nothing that still runs can write there. What is known by
content stays, and so do the modules of packages: all worktrees that a worker serves have the same ones.
-/
public def ReadModules.forAnotherFolder (modules : ReadModules) : BaseIO ReadModules := do
  let own ← modules.ownModules.get
  let byName := (← modules.byName.get).filter fun name _ => !own.contains name
  return { modules with
    byName := ← IO.mkRef byName, facts := ← IO.mkRef {}, sources := ← IO.mkRef {}, origins := ← IO.mkRef {}
    syntaxOfOwn := ← IO.mkRef {}, ownModules := ← IO.mkRef {} }

public def ReadModules.setSources (modules : ReadModules) (sources : Std.HashMap Name ModuleSource) : BaseIO Unit := do
  -- A module can have another key now, or none.
  let before ← modules.sources.get
  modules.facts.modify fun prints => before.fold (init := prints) fun prints name _ => prints.erase name
  modules.sources.set sources

/--
Stops counting references to a value, for good. Lean itself does that to everything that an initializer's value can reach,
and an extension can reach the environment that it was made in. If another thread counts references to the same at that
time, the counts are wrong afterwards, and something is freed that is still in use. So whatever a new environment has in
common with running threads must have gone through here before, while only one thread knew it.
-/
private def shareForever (value : α) : BaseIO α :=
  unsafe Runtime.markPersistent value

public def ReadModules.add (modules : ReadModules) (key : String) (module : ReadModule) : BaseIO Unit := do
  let module ← shareForever module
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

private def ReadModules.readFiles (modules : ReadModules) (name : Name) : IO ReadModule := do
  if let some artifacts := modules.artifacts.find? name then
    return {
      parts := ← readModuleDataParts (artifacts.oleanParts (inServer := false))
      irParts := ← readModuleDataParts artifacts.irParts }
  return { parts := ← readModuleDataPartsOfMod name, irParts := ← readIRPartsOfMod name }

/-- Reads the parts that the request or a setup names, or those next to the module's `.olean` file. -/
private def ReadModules.get (modules : ReadModules) (name : Name) : IO ReadModule := do
  if let some source := (← modules.sources.get)[name]? then
    return ← modules.read source
  if let some known := (← modules.byName.get)[name]? then
    return known
  let key := name.toString
  let read ← modules.readFiles name
  modules.add key read
  modules.byName.modify (·.insert name read)
  return read

/-- The extensions that decide how a text is read and elaborated, apart from what its names mean. -/
private def syntaxExtensions : List Name := [
  Parser.parserExtension.ext.name, Elab.macroAttribute.ext.ext.name, Elab.Term.termElabAttribute.ext.ext.name,
  Elab.Command.commandElabAttribute.ext.ext.name, Elab.Tactic.tacticElabAttribute.ext.ext.name]

private def hasEntriesOf (extensions : List Name) (data : ModuleData) : Bool :=
  data.entries.any fun (name, entries) => !entries.isEmpty && extensions.contains name

/-- Whether a module has initializers, and whether it can change what a text means. -/
private def traitsOf (read : ReadModule) : Bool × Bool :=
  let all := read.parts ++ read.irParts
  (all.any (hasInitializers ·.1), all.any (hasEntriesOf syntaxExtensions ·.1))

/-- Reads modules side by side that the current request doesn't name a version of. What can't be read is left out. -/
private def ReadModules.readSome (modules : ReadModules) (names : Array Name) (tasks : Nat) : IO (Array ReadModule) := do
  let size := names.size / (4 * tasks) + 1
  let mut running := #[]
  for number in 0...4 * tasks do
    let names := names.extract (number * size) ((number + 1) * size)
    if !names.isEmpty then
      running := running.push <| ← IO.asTask do
        names.filterMapM fun name => do
          let read := do
            let read ← modules.readFiles name
            -- The system reads a page when somebody first looks at it, so that is done here, too.
            shareForever { read with traits? := some (traitsOf read) }
          return (← read.toBaseIO).toOption.map (name, ·)
  let read ← running.flatMapM fun task => IO.ofExcept task.get
  modules.known.modify fun known => read.foldl (init := known) fun known (name, module) =>
    known.insertIfNew name.toString module
  modules.byName.modify fun known => read.foldl (init := known) fun known (name, module) => known.insertIfNew name module
  return read.map (·.2)

/--
Reads all modules of packages of which it is known where they are, and then everything that these import, side by side.
There are thousands of them, and opening one file after the other is most of the time that a new worker needs. What can't be
read is left to `get`, which says why.
-/
public def ReadModules.readAhead (modules : ReadModules) (tasks : Nat) : IO Unit := do
  let mut names := modules.artifacts.toArray.map (·.1)
  let mut seen := NameSet.ofArray names
  while !names.isEmpty do
    let read ← modules.readSome names tasks
    names := #[]
    for module in read do
      for (data, _) in module.parts ++ module.irParts do
        for { module, .. } in data.imports do
          if !seen.contains module then
            seen := seen.insert module
            names := names.push module

/--
Gives a module its `id`, or returns what is known by now. This is one step: with the same number for two modules, a state could
count as one with other modules. Today, requests are worked on one after the other, but nothing here relies on that.
-/
private def addFacts (all : IO.Ref (Std.HashMap (Name × String) ModuleFacts)) (name : Name) (facts : ModuleFacts) :
    BaseIO ModuleFacts :=
  all.modifyGet fun known => match known[(name, facts.key)]? with
    | some facts => (facts, known)
    | none =>
      let facts := { facts with id := known.size }
      (facts, known.insert (name, facts.key) facts)

/-- For a test: adds the same modules from many tasks at once, and returns how many different numbers there are for them. -/
public def numbersOfModules (count tasks : Nat) : IO Nat := do
  let all ← IO.mkRef {}
  let running ← (List.range tasks).mapM fun task => IO.asTask (prio := .dedicated) do
    (List.range count).mapM fun number => do
      let number := (number + task * 7) % count
      let facts ← addFacts all (.num `module number)
        { id := 0, key := "", print := fingerprintText "", initializes := false, definesSyntax := false }
      return (number, facts.id)
  let found ← running.flatMapM fun task => IO.ofExcept task.get
  let ids := found.foldl (init := ({} : Std.HashMap Nat Nat)) fun ids (number, id) => ids.insert number id
  unless found.all fun (number, id) => ids[number]? == some id do
    throw <| IO.userError "one module has two numbers"
  return (Std.HashSet.ofList (ids.toList.map (·.2))).size

private def ReadModules.factsOf (modules : ReadModules) (name : Name) : IO ModuleFacts := do
  let source := (← modules.sources.get)[name]?
  if let some known := (← modules.facts.get)[name]? then
    if source.all (·.key == known.key) then
      return known
  -- Other versions of a module of the project have other keys.
  let key ← match source with
    | some source => pure source.key
    | none =>
      let origin := (← modules.origins.get).getD name ""
      pure <| if (← modules.ownModules.get).contains name then s!"{name}@{origin}" else name.toString
  let facts ← match (← modules.factsOfAll.get)[(name, key)]? with
    | some known => pure known
    | none =>
      let read ← modules.get name
      let (initializes, definesSyntax) := read.traits?.getD (traitsOf read)
      addFacts modules.factsOfAll name
        { id := 0, key, print := fingerprintText s!"{name} {key}", initializes, definesSyntax }
  modules.facts.modify (·.insert name facts)
  return facts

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
      if let some known := (← get).moduleNameMap[i.module]? then
        let importAll := importAll || known.importAll
        let isExported := isExported || known.isExported
        let needsData := needsData || known.hasData
        let needsIRTrans := needsIRTrans || known.needsIRTrans
        let needsIR := needsIRTrans || importAll
        let irPhases := if irPhases == known.irPhases then irPhases else .all
        if importAll != known.importAll || isExported != known.isExported || needsIRTrans != known.needsIRTrans ||
            needsData != known.hasData || irPhases != known.irPhases then
          let read ← modules.get i.module
          let mod := { known with
            importAll, isExported, irPhases, needsIRTrans, hasData := needsData
            parts := if needsData then read.parts else known.parts
            irParts := if needsIR then read.irParts else known.irParts }
          modify fun s => { s with moduleNameMap := s.moduleNameMap.insert i.module mod }
          -- With what this visit shows, as Lean does it, and not with everything that is known by now.
          follow mod
        continue
      let read ← modules.get i.module
      let mod : ImportedModule := { i with
        importAll, isExported, irPhases, needsIRTrans, hasData := needsData
        parts := if needsData then read.parts else #[]
        irParts := if needsIR then read.irParts else #[] }
      follow mod
      modify fun s => { s with
        moduleNameMap := s.moduleNameMap.insert i.module mod
        moduleNames := s.moduleNames.push i.module }

/-- Every environment is built with these settings, as `lean` does it for a file that starts with `module`. -/
public structure ImportSettings where
  options : Options
  isModule : Bool
  trustLevel : UInt32 := 1024

/-- Extensions can read the options when they process imports, so a state is good only for the same ones. -/
private def ImportSettings.isSame (one other : ImportSettings) : Bool :=
  one.isModule == other.isModule && one.trustLevel == other.trustLevel && toString one.options == toString other.options

private def ImportSettings.level (settings : ImportSettings) : OLeanLevel :=
  if settings.isModule then .exported else .private

/-- An environment as it is after a file's imports, before its first command. -/
public structure KeptState where
  public env : Environment
  /-- The modules in Lean's order, with what is visible of each. -/
  private modules : Array ImportedModule
  /-- The keys of the modules, which say what their content is. -/
  public keys : Array String
  private prints : Array Fingerprint
  private ids : Array Nat
  /-- For each module, what `viewOf` says. -/
  private views : Array Nat
  /-- For each module, its place in the order in which extensions have processed them. -/
  private places : Array Nat
  /-- The numbers of the modules in that order. -/
  private sorted : Array Nat
  private settings : ImportSettings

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

/-- The modules that a file sees, and how. -/
public structure WantedModules where
  private modules : Array ImportedModule
  private facts : Array ModuleFacts
  /-- For each module, what `viewOf` says. -/
  private views : Array Nat
  /-- By a module's `id`, one more than its position, or 0. -/
  private placeOfId : Array Nat
  private positions : Std.HashMap Name Nat
  /-- Only these can initialize something. -/
  private initializing : Array ImportedModule

/-- How a kept state has to be changed for a file. -/
private structure Fit where
  state : KeptState
  missing : Array ImportedModule := #[]
  missingFacts : Array ModuleFacts := #[]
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

private instance : Inhabited ImportedModule :=
  ⟨{ module := .anonymous, irPhases := .runtime, hasData := false, needsIRTrans := false, parts := #[], irParts := #[] }⟩

/-- How a file sees a module, as one number. Comparing these is much faster than comparing modules. -/
private def viewOf (mod : ImportedModule) : Nat :=
  let bit (condition : Bool) (value : Nat) := if condition then value else 0
  let phases := match mod.irPhases with | .runtime => 0 | .comptime => 1 | .all => 2
  bit mod.importAll 1 + bit mod.isExported 2 + bit mod.hasData 4 + bit mod.needsIRTrans 8 + 16 * phases
    + 64 * mod.irParts.size

/-- An error says what the state has that the file doesn't see. -/
private def KeptState.fits (state : KeptState) (wanted : WantedModules) : IO (Except String Fit) := ExceptT.run do
  let mut isKept := Array.replicate wanted.modules.size false
  let mut widened := #[]
  let mut places := Array.emptyWithCapacity wanted.modules.size
  for number in 0...state.ids.size do
    let place := wanted.placeOfId.getD state.ids[number]! 0
    if place == 0 then
      throw s!"{state.modules[number]!.module} isn't imported, or it has changed"
    let position := place - 1
    if state.views[number]! != wanted.views[position]! then
      let other := wanted.modules[position]!
      match ← state.modules[number]!.canBecome other with
      | none => throw s!"{other.module} is imported in another way"
      | some true => widened := widened.push (number, other)
      | some false => pure ()
    isKept := isKept.set! position true
    places := places.push position
  let mut last := 0
  let mut isInOrder := true
  for number in state.sorted do
    isInOrder := isInOrder && last ≤ places[number]!
    last := places[number]!
  let mut missing := #[]
  let mut missingFacts := #[]
  for position in 0...isKept.size do
    if !isKept[position]! then
      missing := missing.push wanted.modules[position]!
      missingFacts := missingFacts.push wanted.facts[position]!
      places := places.push position
  return { state, missing, missingFacts, widened, places, isInOrder }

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

/-- The state of a scoped extension after the entries of some modules, as Lean's import has it on its way. -/
private structure Checkpoint where
  state : EnvExtensionState
  scopedEntries : ScopedEnvExtension.ScopedEntries EnvExtensionEntry

/-- Checkpoints of one extension by the fingerprint of the modules so far, in two generations. -/
private structure Checkpoints where
  recent : Std.HashMap Fingerprint Checkpoint := {}
  older : Std.HashMap Fingerprint Checkpoint := {}

/-- When this many are recent, the older ones go. -/
private def checkpointLimit : Nat := 100

/-- Checkpoints are this many modules with entries apart, and one more is at the end. -/
private def checkpointDistance : Nat := 64

private def Checkpoints.add (all : Checkpoints) (print : Fingerprint) (checkpoint : Checkpoint) : Checkpoints :=
  if all.recent.size ≥ checkpointLimit then { recent := .ofList [(print, checkpoint)], older := all.recent }
  else { all with recent := all.recent.insert print checkpoint }

private initialize checkpoints : IO.Ref (NameMap Checkpoints) ← IO.mkRef {}

/--
Computes the state of a scoped extension for modules in the file's order. Files mostly agree on the order for a long
way. So this keeps the state after every few modules, and goes on from the last one that has seen exactly the same
modules in the same order. `modules` has their entries, each with a fingerprint that says which entries these are.
-/
private def importScoped (extension : ScopedEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState)
    (start : Fingerprint) (modules : Array (Fingerprint × Array (ScopedEnvExtension.Entry EnvExtensionEntry))) :
    ImportM (ScopedEnvExtension.StateStack EnvExtensionEntry EnvExtensionEntry EnvExtensionState) := do
  let modules := modules.filter (!·.2.isEmpty)
  let mut prints := #[start]
  for (print, _) in modules do
    prints := prints.push (prints.back!.mix print)
  let mut all := (← checkpoints.get).find? extension.ext.name |>.getD {}
  let mut done := 0
  let mut found : Option Checkpoint := none
  for back in 0...prints.size do
    let place := prints.size - 1 - back
    if let some checkpoint := all.recent[prints[place]!]? then
      (done, found) := (place, some checkpoint)
      break
    if let some checkpoint := all.older[prints[place]!]? then
      (done, found) := (place, some checkpoint)
      all := all.add prints[place]! checkpoint
      break
  let mut { state, scopedEntries } ← match found with
    | some checkpoint => pure checkpoint
    | none => pure { state := ← extension.descr.mkInitial, scopedEntries := {} : Checkpoint }
  for place in done...modules.size do
    for entry in modules[place]!.2 do
      match entry with
      | .global entry => state := extension.descr.addEntry state (← extension.descr.ofOLeanEntry state entry)
      | .scoped ns entry => scopedEntries := scopedEntries.insert ns (← extension.descr.ofOLeanEntry state entry)
    let next := place + 1
    if next % checkpointDistance == 0 || next == modules.size then
      all := all.add prints[next]! { state, scopedEntries }
  checkpoints.modify (·.insert extension.ext.name all)
  return { stateStack := [{ state := extension.descr.finalizeImport state }], scopedEntries }

/-- The next state from the start makes them again. -/
public def forgetCheckpoints : BaseIO Unit := checkpoints.set {}

/-- For each module, what its entries are. With `import all`, it has others. -/
private def printsOfData (modules : Array ImportedModule) (prints : Array Fingerprint) : Array Fingerprint :=
  prints.zipWith (bs := modules) fun print mod => if mod.importAll then print.mix (fingerprintText "all") else print

/-- Initializers can change what an extension starts with. -/
private def printOfInitialized (levels : NameMap Nat) : Fingerprint :=
  fingerprintText (toString levels.toList)

/-- What the work on the last state from the start took. -/
private initialize stepsOfState : IO.Ref (Nat × Array Step) ← IO.mkRef (0, #[])

/-- Notes the end of a step. The short ones aren't noted. -/
private def noteStep (name : String) (isExtension : Bool := false) : BaseIO Unit := do
  let now ← IO.monoNanosNow
  stepsOfState.modify fun (last, steps) =>
    let microseconds := (now - last) / 1000
    if microseconds < 3000 then (last, steps) else (now, steps.push { name, microseconds, isExtension })

/--
Computes the states of all extensions after an import. This is Lean's `finalizePersistentExtensions`, except that scoped
extensions leave checkpoints. The number of extensions can grow on the way, when initializers run.
-/
private unsafe def importExtensions (env : Environment) (options : Options) (prints : Array Fingerprint)
    (initializedPrint : Fingerprint) (number : Nat) : IO Environment := do
  let descriptions ← persistentEnvExtensionsRef.get
  let some description := descriptions[number]? | return env
  let state := description.toEnvExtension.getState (asyncMode := .sync) env
  let attributes ← getNumBuiltinAttributes
  let context := { env, opts := options }
  let newState ← match (← scopedEnvExtensionsRef.get).find? (·.ext.name == description.name) with
    | some extension =>
      let made ← importScoped extension initializedPrint (unsafeCast (prints.zip state.importedEntries)) context
      pure (unsafeCast made)
    | none => description.addImportedFn state.importedEntries context
  let mut env := startExtension description.toEnvExtension env { state with state := newState }
  noteStep description.name.toString (isExtension := true)
  if description.name == regularInitAttr.ext.name then
    runInitAttrs env options
    noteStep "initializers of modules"
  env ← Lean.ensureExtensionsArraySize env
  if (← persistentEnvExtensionsRef.get).size > descriptions.size || (← getNumBuiltinAttributes) > attributes then
    let extensions ← setImportedEntries env.base.private.extensions env.header.moduleData descriptions.size
    env := env.setCheckedSync { env.base.private with extensions }
    env ← updateEnvAttributes env
  importExtensions env options prints initializedPrint (number + 1)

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

/--
Extensions whose import function uses the place of a module's entries as the module's number. All others in Lean and the
packages of our library only go through the entries. The one for namespaces looks whether a module is a public import. The
order matters only for `indirectModUseExt`; `sortIndirectUses` takes care of that.
-/
private def wantsModuleNumbers : List Name :=
  -- Initializers have run already.
  [regularInitAttr.ext.name, exportedAxiomsExt.name, indirectModUseExt.name, namespacesExt.name]

/--
Puts the modules that say something about a name into the file's order. `indirectModUseExt` lists their numbers in the order
of the state, and Lean writes the uses of modules into the compiled file in the order of this list.
-/
private def sortIndirectUses (places : Array Nat) (state : List IndirectModUse × Std.HashMap Name (Array ModuleIdx)) :
    List IndirectModUse × Std.HashMap Name (Array ModuleIdx) :=
  (state.1, state.2.map fun _ numbers =>
    if numbers.size < 2 then numbers else numbers.qsort fun one other => places[one]! < places[other]!)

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
  let { state, missing := added, missingFacts, widened, places, isInOrder } := fit
  let first := state.modules.size
  let prints := state.prints ++ missingFacts.map (·.print)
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
  let privateBase ← withCounters base { base with
    const2ModIdx := numbers
    constants := .fromHashMap privateConstants false
    extensions, irBaseExts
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
  let printsOfData := printsOfData modules prints
  let initializedPrint := printOfInitialized (← initialized.get)
  finish "environment"
  let scopedExtensions ← scopedEnvExtensionsRef.get
  let isMorePublic := widened.any fun (number, mod) => mod.isExported && !state.modules[number]?.any (·.isExported)
  for extension in ← persistentEnvExtensionsRef.get do
    let late := isLate extension
    let hasChanged := changed.contains extension.name || (isMorePublic && extension.name == namespacesExt.name)
    if !late && isInOrder && !hasChanged then
      continue
    let old := extension.toEnvExtension.getState (asyncMode := .sync) env
    let context := { env, opts := settings.options }
    let continues := !late && canContinue old.importedEntries state.places isNew sorted
    if continues && !hasChanged then
      continue
    let scoped? := scopedExtensions.find? (·.ext.name == extension.name)
    let newState ← match scoped? with
      | some scopedExtension =>
        if !continues then
          let modules := sorted.map fun number => (printsOfData[number]!, old.importedEntries[number]!)
          let made ← importScoped scopedExtension initializedPrint (unsafeCast modules) context
          pure (unsafeCast made)
        else
          let entries := newInOrder.map (old.importedEntries[·]!)
          let grown ← growScoped scopedExtension (unsafeCast old.state) (unsafeCast entries) context
          pure (unsafeCast grown)
      | none =>
        let isByNumber := wantsModuleNumbers.contains extension.name
        let entries := if isByNumber then old.importedEntries else sorted.map (old.importedEntries[·]!)
        let made ← extension.addImportedFn entries context
        pure <| if extension.name == indirectModUseExt.name then unsafeCast (sortIndirectUses places (unsafeCast made)) else made
    env := startExtension extension.toEnvExtension env { old with state := newState }
    finish extension.name.toString (isExtension := !continues)
  -- Attributes can have been registered since the state was made, too.
  env ← updateEnvAttributes env
  -- Lean marks an environment as permanent after an import. That would keep the memory of each grown state forever.
  let context := { env := unsafeCast env, opts := settings.options, realizeMapRef := ← IO.mkRef {} }
  return ({
    env := { env with importRealizationCtx? := some context }, modules, prints, places, sorted
    keys := state.keys ++ missingFacts.map (·.key), ids := state.ids ++ missingFacts.map (·.id), views := modules.map viewOf, settings }, ← steps.get)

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
  /-- The syntax, macros, and elaborators of the imports, if it was asked for. -/
  public importedSyntax : ImportedSyntax

public def resolve (settings : ImportSettings) (modules : ReadModules) (imports : Array Import) :
    IO WantedModules := do
  let wanted := orderedModules (← resolveImports modules settings.level imports)
  let mut positions : Std.HashMap Name Nat := {}
  for mod in wanted, position in 0...* do
    positions := positions.insert mod.module position
  let facts ← wanted.mapM (modules.factsOf ·.module)
  let initializing := (wanted.zip facts).filterMap fun (mod, facts) => if facts.initializes then some mod else none
  let mut placeOfId := Array.replicate (facts.foldl (max · <| ·.id + 1) 0) 0
  for { id, .. } in facts, position in 0...* do
    placeOfId := placeOfId.set! id (position + 1)
  return { modules := wanted, facts, views := wanted.map viewOf, placeOfId, positions, initializing }

private def ReadModules.originOf (modules : ReadModules) (mod : Name) : IO String := do
  if let some origin := (← modules.origins.get)[mod]? then
    return origin
  let read ← modules.get mod
  let mut content : UInt64 := 0
  for (_, region) in read.parts ++ read.irParts do
    content := mixHash content (hash (← IO.FS.readBinFile region.filePath))
  let origin := toString content
  modules.origins.modify (·.insert mod origin)
  return origin

/-- What a module adds to `syntaxExtensions`. -/
private structure SyntaxEntries where
  texts : Array String := #[]
  /-- The declarations that this uses. -/
  names : Array Name := #[]
  /-- The kinds that the module defines, and those for which it has macros or elaborators. -/
  defined : NameSet := {}
  kinds : NameSet := {}
  deriving Inhabited

private unsafe def syntaxIn (read : ReadModule) : SyntaxEntries := Id.run do
  let mut found : SyntaxEntries := {}
  for (data, _) in read.parts ++ read.irParts do
    for (extension, entries) in data.entries do
      if !syntaxExtensions.contains extension then
        continue
      for entry in entries do
        if extension == Parser.parserExtension.ext.name then
          let (place, entry) := placeOf (unsafeCast entry : ScopedEnvExtension.Entry Parser.ParserExtension.OLeanEntry)
          let (text, name?) := match entry with
            | .token token => (s!"token {token}", none)
            | .kind kind => (s!"kind {kind}", none)
            | .category category name behavior => (s!"category {category} {name} {repr behavior}", none)
            | .parser category name priority => (s!"parser {category} {name} {priority}", some name)
          found := { found with texts := found.texts.push s!"{place} {text}", names := found.names ++ name?.toArray }
          if let .kind kind := entry then
            found := { found with defined := found.defined.insert kind }
        else
          let (place, entry) := placeOf (unsafeCast entry : ScopedEnvExtension.Entry KeyedDeclsAttribute.OLeanEntry)
          found := { found with
            texts := found.texts.push s!"{place} {extension} {entry.key} {entry.declName}"
            names := found.names.push entry.declName, kinds := found.kinds.insert entry.key }
  return found
where
  /-- The namespace that has to be open. -/
  placeOf {α : Type} : ScopedEnvExtension.Entry α → String × α
    | .global entry => ("everywhere", entry)
    | .scoped space entry => (s!"in {space}", entry)

/--
Stands for the syntax, macros, and elaborators of a module of the project: what they are for, their code, and the code of all
functions of the project that they call. Everything that the module was made from would be too much: then a change of any
definition at the bottom of a project would make all recordings above useless.
-/
private def ReadModules.syntaxPrintOf (modules : ReadModules) (texts : Texts) (mod : Name) (entries : SyntaxEntries) :
    IO Fingerprint := do
  let own ← modules.ownModules.get
  let find? := texts.find? mod
  let isOutside (name : Name) := return (← texts.moduleOf? mod name).any (!own.contains ·)
  let (_, called, _) ← (entries.names.forM (findCalled texts.env find? isOutside)).run ({}, none)
  let infos ← called.toArray.filterMapM find?
  let table : NameMap ConstantInfo := infos.foldl (init := {}) fun all info => all.insert info.name info
  let mut print := entries.texts.foldl (init := fingerprintText mod.toString) fun print text => print.mix (fingerprintText text)
  let infos := infos.qsort fun a b => a.name.toString < b.name.toString
  let prints : FingerprintM Fingerprint := infos.foldlM (init := print) fun print info =>
    return print.mix (fingerprintText info.name.toString) |>.mix (← fingerprintConstant info)
  print := prints.run' { isCode := true } |>.run fun name => (table.find? name).or (texts.env.find? name)
  -- Functions of dependencies count with their whole modules.
  let mut outside : NameSet := {}
  for info in infos do
    for name in info.getUsedConstantsAsSet do
      if let some other ← texts.moduleOf? mod name then
        if !own.contains other && !isLeanModule other then
          outside := outside.insert other
  for other in outside.toArray.qsort (·.toString < ·.toString) do
    print := print.mix (fingerprintText s!"{other} {← modules.originOf other}")
  return print

/--
The syntax of the imports. For the project, that is what stands for each kind with macros or elaborators: all syntax that
the module can see that defines them, because a macro's result can use it. Rules for a kind of another module count for every
block, because the macros of still other modules can lead to them.
-/
private def ReadModules.importedSyntax (modules : ReadModules) (wanted : WantedModules) (env : Environment) :
    IO ImportedSyntax := do
  let own ← modules.ownModules.get
  let mut texts? : Option Texts := none
  let mut found : Array (Name × OwnSyntax) := #[]
  /- For each module, those in `found` that it sees, as the bits of a number. -/
  let mut seen : Std.HashMap Name Nat := {}
  let mut ofKinds : NameMap Nat := {}
  let mut everywhere := 0
  -- Imports come first.
  for mod in wanted.modules, facts in wanted.facts do
    if !own.contains mod.module || (found.isEmpty && !facts.definesSyntax) then
      continue
    let read ← modules.get mod.module
    let mut sees := (read.parts.back?.elim #[] (·.1.imports)).foldl (init := 0) fun all imported =>
      all ||| seen.getD imported.module 0
    if facts.definesSyntax then
      let origin ← modules.originOf mod.module
      let mine ← match (← modules.syntaxOfOwn.get)[mod.module]?.filter (·.1 == origin) with
        | some (_, mine) => pure mine
        | none =>
          let texts ← match texts? with
            | some texts => pure texts
            | none => Texts.new env fun name => return (← modules.get name).parts.back?.map (·.1)
          texts? := some texts
          let entries := unsafe syntaxIn read
          let mine : OwnSyntax := {
            print := ← modules.syntaxPrintOf texts mod.module entries, kinds := entries.kinds.toArray
            extendsOthers := !entries.kinds.toArray.all entries.defined.contains }
          modules.syntaxOfOwn.modify (·.insert mod.module (origin, mine))
          pure mine
      sees := sees ||| (1 <<< found.size)
      found := found.push (mod.module, mine)
      for kind in mine.kinds do
        ofKinds := ofKinds.insert kind (sees ||| (ofKinds.find? kind).getD 0)
      if mine.extendsOthers then
        everywhere := everywhere ||| sees
    seen := seen.insert mod.module sees
  -- By name, because another import can change the order of the modules.
  let sorted := (found.mapIdx fun number (name, mine) => (name.toString, number, mine.print)).qsort (·.1 < ·.1)
  let together (bits : Nat) := sorted.foldl (init := fingerprintText "") fun all (_, number, print) =>
    if bits.testBit number then all.mix print else all
  return {
    everywhere := together everywhere
    ofKinds := ofKinds.foldl (init := {}) fun all kind bits => all.insert kind (together bits)
    isOwn := own.contains, originOf := modules.originOf }

/--
The versions of the modules with initializers that this process has met first. Lean runs initializers once for each name of a
module, so another version would get the values of the first one.
-/
private initialize initializedVersions : IO.Ref (NameMap String) ← IO.mkRef {}

private def noteVersions (modules : Array ImportedModule) (facts : Array ModuleFacts) : BaseIO Unit := do
  for mod in modules, facts in facts do
    if facts.initializes then
      initializedVersions.modify fun known =>
        if known.contains mod.module then known else known.insert mod.module facts.key

/-- Why a file with these imports can't be checked in this process, if so. -/
public def WantedModules.whyNotHere? (wanted : WantedModules) : IO (Option String) := do
  let versions ← initializedVersions.get
  for mod in wanted.modules, facts in wanted.facts do
    if facts.initializes && (versions.find? mod.module).any (· != facts.key) then
      return s!"an earlier version of {mod.module} was initialized"
  Loial.whyNotHere? (levelsOf wanted.initializing) wanted.positions.contains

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
        pure (levelsOf wanted.initializing)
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

/--
Makes a state from the start. A permanent one costs less to use, because nobody counts references to it, but its memory
is never free again. So that is only for the few states that many files share.
-/
private def stateOf (isPermanent : Bool) (settings : ImportSettings) (readModules : ReadModules) (imports : Array Import)
    (modules : Array ImportedModule) (facts : Array ModuleFacts) : IO KeptState := do
  let resolved : ImportState := {
    moduleNameMap := modules.foldl (fun map mod => map.insert mod.module mod) {}
    moduleNames := modules.map (·.module) }
  -- What earlier files have changed must be noted before initializers change the same.
  discard findChangedReferences
  noteVersions modules facts
  let complete := modules.filter (·.irPhases != .runtime)
  let (known, started) := (← fullyInitialized.get, ← interpretedModInits.get)
  let late := complete.filter fun mod => !known.contains mod.module && started.contains mod.module
  let prints := facts.map (·.print)
  let initializedPrint := printOfInitialized (← initializedWith (levelsOf modules))
  stepsOfState.set (← IO.monoNanosNow, #[])
  let new ← newlyInitialized (levelsOf modules)
  let ownData (name : Name) : IO (Option ModuleData) := return (← readModules.get name).parts.back?.map (·.1)
  -- The review of what initializers create needs only the texts, so it runs beside the rest. The initializers of the
  -- same modules run at that time, see `shareForever`.
  let review : IO.Ref (Option (Task (Except IO.Error Unit))) ← IO.mkRef none
  let build : IO Environment := do
    let env ← finalizeImport (leakEnv := isPermanent) (loadExts := false) (level := settings.level) resolved imports
      settings.options settings.trustLevel
    noteStep "constants"
    let env ← if new.isEmpty then pure env else shareForever env
    if !new.isEmpty && (← review.get).isNone then
      review.set (← findUnknownState env (new.contains ·) ownData |>.asTask)
    let env ← unsafe importExtensions env settings.options (printsOfData modules prints) initializedPrint 0
    let env ← if isPermanent then unsafe Runtime.markPersistent env else pure env
    noteStep "permanent"
    let context := { env := unsafe unsafeCast env, opts := settings.options, realizeMapRef := ← IO.mkRef {} }
    return { env with importRealizationCtx? := some context }
  let mut env ← build
  if !late.isEmpty then
    if ← unsafe runSkippedInitializers env settings.options (late.foldl (·.insert ·.module) {}) then
      -- They can have registered extensions.
      env ← build
  fullyInitialized.modify fun known => complete.foldl (·.insert ·.module) known
  if let some review ← review.get then
    IO.ofExcept (← IO.wait review)
  noteInitialized env settings.options (levelsOf modules) new
  noteStep "unknown state"
  let inOrder := Array.range modules.size
  return {
    env, modules, prints, places := inOrder, sorted := inOrder
    keys := facts.map (·.key), ids := facts.map (·.id), views := modules.map viewOf, settings }

/-- Lean takes the permission to run initializers back after every import. -/
private def importing (act : IO α) : IO α := do
  unsafe enableInitializersExecution
  withImporting act

/--
Makes a state that shows exactly what a file imports, from the kept state that needs the fewest changes. The result is a
text if the file can't be checked in this process.
-/
public def makeState (settings : ImportSettings) (modules : ReadModules) (kept : Array KeptState)
    (imports : Array Import) (wantsSyntax : Bool := false) : IO (String ⊕ KeptState × StateReport) := importing do
  let start ← IO.monoMsNow
  let clock ← IO.mkRef (← IO.monoNanosNow)
  let lap (name : String) : IO Step := do
    let now ← IO.monoNanosNow
    let microseconds := (now - (← clock.get)) / 1000
    clock.set now
    return { name, microseconds }
  let mut steps := #[]
  let wanted ← resolve settings modules imports
  steps := steps.push (← lap "imports")
  if let some reason ← wanted.whyNotHere? then
    return .inl reason
  noteVersions wanted.modules wanted.facts
  steps := steps.push (← lap "initializers")
  let mut best : Option Fit := none
  let mut problem := ""
  for state in kept do
    unless state.settings.isSame settings do
      continue
    match ← state.fits wanted with
    | .error reason => if problem.isEmpty then problem := reason
    | .ok fit => if best.all (fit.cost < ·.cost) then best := some fit
  let resolvedAt ← IO.monoMsNow
  steps := steps.push (← lap "choice")
  let mut made : Option (KeptState × Nat × Nat) := none
  if let some fit := best then
    problem := ""
    if fit.cost == 0 then
      made := some (fit.state, 0, 0)
    else
      try
        let (state, taken) ← unsafe growState settings fit imports
        steps := steps ++ taken
        made := some (state, fit.missing.size, max fit.widened.size (if fit.isInOrder then 0 else 1))
      catch error => problem := toString error
  let (state, addedModules, widenedModules) ← match made with
    | some result => pure result
    | none => pure (← stateOf false settings modules imports wanted.modules wanted.facts, wanted.modules.size, 0)
  if made.isNone then
    steps := steps ++ (← stepsOfState.get).2
  let buildMilliseconds := (← IO.monoMsNow) - resolvedAt
  let _ ← lap "state"
  let importedSyntax ← if wantsSyntax then modules.importedSyntax wanted state.env else pure {}
  steps := steps.push (← lap "syntax")
  return .inr (state, {
    addedModules, widenedModules, steps, extensionProblem := problem, importedSyntax
    resolveMilliseconds := resolvedAt - start, buildMilliseconds })

/-- How many of some files see each part of a module. -/
private structure Counts where
  seen : Nat := 0
  exported : Nat := 0
  data : Nat := 0
  code : Nat := 0
  runtime : Nat := 0
  comptime : Nat := 0
  irParts : Nat := 0
  all : Nat := 0

/--
Whether a module can be in a shared state. Files with `import all` are few in projects that use the module system. A file
without `module` sees everything that way.
-/
private def canShare (settings : ImportSettings) (mod : ImportedModule) : Bool := !settings.isModule || !mod.importAll

private def countModules (settings : ImportSettings) (files : Array WantedModules) : Std.HashMap Name Counts := Id.run do
  let one (condition : Bool) := if condition then 1 else 0
  let mut counts : Std.HashMap Name Counts := {}
  for file in files do
    for mod in file.modules do
      if canShare settings mod then
        let count := counts.getD mod.module {}
        counts := counts.insert mod.module {
          seen := count.seen + 1
          exported := count.exported + one mod.isExported
          data := count.data + one mod.hasData
          code := count.code + one mod.needsIRTrans
          runtime := count.runtime + one (mod.irPhases != .comptime)
          comptime := count.comptime + one (mod.irPhases != .runtime)
          irParts := count.irParts + one (!mod.irParts.isEmpty)
          all := count.all + one mod.importAll }
  return counts

/--
States to start from, chosen by what the given files import: one with what all of them see, and one with what at least
half of them see. What a file sees comes with everything that this needs, so both are complete in themselves. They show
of a module only what all files see of it for which the state is meant, because a state can't give anything back.
-/
public def sharedStates (settings : ImportSettings) (modules : ReadModules) (files : Array (Array Import)) :
    IO (Array KeptState) := importing do
  let files ← files.mapM (resolve settings modules)
  let counts := countModules settings files
  let mut states := #[]
  let half := (files.size + 1) / 2
  for enough in if half == files.size then [half] else [files.size, half] do
    let isChosen (name : Name) := counts[name]?.any (·.seen ≥ enough)
    let size := counts.fold (init := 0) fun size name _ => if isChosen name then size + 1 else size
    let fitting := files.filter fun file =>
      (file.modules.filter fun mod => canShare settings mod && isChosen mod.module).size == size
    let some first := fitting[0]? | continue
    let counts := countModules settings fitting
    let mut chosen := #[]
    let mut chosenFacts := #[]
    for mod in first.modules, facts in first.facts do
      if !canShare settings mod || !isChosen mod.module then
        continue
      let count := counts.getD mod.module {}
      let read ← modules.get mod.module
      let hasData := count.data == count.seen
      let irPhases :=
        if count.runtime == count.seen && count.comptime == count.seen then .all
        else if count.comptime == count.seen then .comptime else .runtime
      let importAll := count.all == count.seen
      chosen := chosen.push {
        module := mod.module, importAll, isExported := count.exported == count.seen, isMeta := false
        irPhases, hasData, needsIRTrans := count.code == count.seen
        parts := if importAll then mod.parts else if hasData then read.parts else #[]
        irParts := if count.irParts == count.seen then read.irParts else #[] }
      chosenFacts := chosenFacts.push facts
    states := states.push (← stateOf true settings modules #[{ module := `Init }] chosen chosenFacts)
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
      env := startExtension extension env (← extension.mkInitial)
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

/--
Empties the caches of facts that Lean has derived on demand for a file. What they hold can refer to the caches
themselves, and then reference counting never frees it. `lean` doesn't mind, because it ends after one file.
-/
public def releaseCaches (env : Environment) : BaseIO Unit := do
  if let some context := env.importRealizationCtx? then
    context.realizeMapRef.set {}
  for (_, context) in env.localRealizationCtxMap do
    context.realizeMapRef.set {}

/-- The same, but leaves out the caches that other environments also use. -/
public def releaseUnusedCaches (env : Environment) (others : Array Environment) : BaseIO Unit := do
  let mut used : Std.HashSet USize := {}
  for next in others do
    if let some context := next.importRealizationCtx? then
      used := used.insert (unsafe ptrAddrUnsafe context.realizeMapRef)
    for (_, context) in next.localRealizationCtxMap do
      used := used.insert (unsafe ptrAddrUnsafe context.realizeMapRef)
  if let some context := env.importRealizationCtx? then
    unless used.contains (unsafe ptrAddrUnsafe context.realizeMapRef) do
      context.realizeMapRef.set {}
  for (_, context) in env.localRealizationCtxMap do
    unless used.contains (unsafe ptrAddrUnsafe context.realizeMapRef) do
      context.realizeMapRef.set {}

end Loial
