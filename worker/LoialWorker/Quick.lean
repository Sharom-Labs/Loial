module

public import LoialWorker.Check
import all LoialWorker.Check
import LoialWorker.Facts
import LoialWorker.Replay
import all Lean.Environment
import all Lean.CompactedRegion
import all Lean.Elab.Frontend
import all Lean.DeclarationRange
import Lean.PrivateName
import all Lean.OriginalConstKind
import all Lean.Util.CollectAxioms

/-!
# Checking a file while it is being edited

Nothing is written for later use. The result is kept in memory in the form in which importers would see it, so that
the files that depend on this one can be checked next.
-/

namespace Loial
open Lean Elab

public structure QuickRequest where
  public name : String
  public file : String
  public text : String
  public package : Option PkgId
  /-- The modules of the project that the file sees, with where they come from. -/
  public sources : Array (String × ModuleSource)
  /-- The version that the project was built with. The answer says what is different from it. -/
  public compiled : Option ModuleSource
  /-- What `compiled` was made from, if known. Then its proofs can be reused. -/
  public compiledText : Option String
  /-- Declarations of other files that say something else than when `compiled` was made. -/
  public changed : Array String
  /-- Reuse nothing. -/
  public fresh : Bool
  /-- For each command. -/
  public limitMilliseconds : Nat
  /-- Where to write what importers would see. The driver compares it with the compiled file, and removes it. -/
  public interface : System.FilePath
  deriving FromJson

/-- The driver can ask to stop a check while it runs. -/
public initialize stopRequested : IO.Ref Bool ← IO.mkRef false

public def answer (value : Json) : IO Unit :=
  send value

private partial def nameOfDeclaration? (stx : Syntax) : Option Syntax :=
  stx.find? (·.isOfKind ``Parser.Command.declId)

private def allCommands (first : Language.Lean.CommandParsedSnapshot) : Array USize := Id.run do
  let mut addresses := #[]
  let mut current := some first
  while true do
    let some command := current | break
    addresses := addresses.push (unsafe ptrAddrUnsafe command.elabSnap.resultSnap.task)
    current := command.nextCmdSnap?.map (·.get)
  return addresses

private inductive Outcome where
  | finished (errors : Nat) (last : Language.Lean.CommandParsedSnapshot) (withMessages : Array String)
  /-- Some commands have no result, so nothing can be said about the file. -/
  | stopped

/-- Waits for a task, but not longer than until a command is stopped. -/
private partial def waitFor (task : Task α) (deadline : Nat) : IO (Option α) := do
  if ← IO.hasFinished task then
    return some task.get
  if (← stopRequested.get) || (← IO.monoMsNow) ≥ deadline then
    return none
  IO.sleep 1
  waitFor task deadline

/--
Tells the driver about each command as soon as it is finished, with its proof.

Lean gives no message for a command that is stopped. So once a command has run out of time, the whole check is stopped,
and its results aren't used.
-/
private def reportCommands (input : Parser.InputContext) (first : Language.Lean.CommandParsedSnapshot)
    (old : Std.HashSet USize) (start limit : Nat) : IO Outcome := do
  let since (time : Nat) : IO Nat := return ((← IO.monoNanosNow) - time) / 1000000
  let mut errors := 0
  let mut withMessages := #[]
  let mut command := first
  repeat
    let began ← IO.monoNanosNow
    let deadline := (← IO.monoMsNow) + limit
    let tree := Language.toSnapshotTree command.elabSnap
    let line := (input.fileMap.toPosition (command.stx.getPos?.getD 0)).line
    let name := (nameOfDeclaration? command.stx).map (·[0].getId.toString)
    let stop : IO Outcome := do
      Language.SnapshotTask.cancelRec { stx? := none, cancelTk? := none, task := .pure command }
      send (json% {
        "event": "command",
        "line": $(line), "name": $(name), "stopped": true, "milliseconds": $(← since start),
        "ownMilliseconds": $(← since began) })
      return .stopped
    let some _ ← waitFor (← tree.waitAll) deadline | return ← stop
    let next? ← match command.nextCmdSnap? with
      | none => pure none
      | some next => match ← waitFor next.task deadline with
        | some next => pure (some next)
        | none => return ← stop
    let mut messages := #[]
    let mut commandErrors := 0
    for snapshot in #[command.toSnapshot] ++ tree.getAll do
      for message in snapshot.diagnostics.msgLog.unreported do
        if message.severity matches .error then
          commandErrors := commandErrors + 1
        messages := messages.push (json% {
          "severity": $(toJson message.severity),
          "line": $(message.pos.line),
          "column": $(message.pos.column),
          "text": $(← message.data.toString) })
    errors := errors + commandErrors
    if !messages.isEmpty then
      withMessages := withMessages ++ name.toArray
    let isOld := old.contains (unsafe ptrAddrUnsafe command.elabSnap.resultSnap.task)
    let reused ← reusedProofs.get
    let isReused := (nameOfDeclaration? command.stx).any fun declaration => reused.any (declaration[0].getId.isSuffixOf ·)
    if name.isSome || !messages.isEmpty then
      send (json% {
        "event": "command",
        "line": $(line), "name": $(name), "unchanged": $(isOld), "reused": $(isReused), "errors": $(commandErrors),
        "milliseconds": $(← since start), "ownMilliseconds": $(← since began), "messages": $(messages) })
    match next? with
    | some next => command := next
    | none =>
      -- Every file has an end, unless Lean was stopped before it.
      return if Parser.isTerminalCommand command.stx then .finished errors command withMessages else .stopped
  return .stopped

/-- What the compiled files of the checked version would contain. -/
private def moduleOf (env : Environment) : IO ReadModule := do
  -- There is no file behind it. Only the functions that unload modules look at regions, and nothing calls them.
  let region : CompactedRegion := {
    filePath := "", size := 0, isMemoryMapped := false, baseAddr := 0, bufferOffset := 0
    root := unsafe unsafeCast () }
  let entries ← computeExtEntries env
  let part (level : OLeanLevel) : IO (ModuleData × CompactedRegion) :=
    return (← mkModuleData env level entries, region)
  return {
    parts := #[← part .exported, ← part .server, ← part .private]
    irParts := #[(default, region), (mkIRData env, region)] }

/--
Declarations that importers see and that name one of `changed`, directly or through each other. Whoever uses them can
unfold them and meet the changed one.
-/
private def affectedBy (data : ModuleData) (changed : NameSet) : NameSet := Id.run do
  let mut affected := changed
  let mut size := 0
  -- Declarations can come before those that they use.
  while affected.size != size do
    size := affected.size
    for info in data.constants do
      if !affected.contains info.name && info.getUsedConstantsAsSet.any (affected.contains ·) then
        affected := affected.insert info.name
  return affected

/--
The extensions of which importers see something else. Their entries can have any type, so this compares the bytes that
Lean would write for them. `scratch` is a file name to write them to.
-/
private unsafe def changedExtensions (scratch : System.FilePath) (now earlier : ModuleData) : IO (Array String) := do
  let bytesOf (entries : Array EnvExtensionEntry) : IO ByteArray := do
    -- Equal parts can be shared or not, depending on where they come from.
    let entries := ShareCommon.shareCommon' entries
    saveModuleData scratch `entries { (default : ModuleData) with entries := #[(`entries, entries)] }
    IO.FS.readBinFile scratch
  -- These describe declarations, and those are compared by themselves.
  let isExtra (name : Name) := name == privateConstKindsExt.name || name == exportedAxiomsExt.name
  let entriesOf (data : ModuleData) := data.entries.filter fun (name, entries) => !entries.isEmpty && !isExtra name
  let old := entriesOf earlier
  let new := entriesOf now
  let mut changed := #[]
  for (name, entries) in new do
    let same ← match old.find? (·.1 == name) with
      | none => pure false
      | some (_, before) =>
        if entries.size == before.size then
          pure ((← bytesOf entries) == (← bytesOf before))
        else pure false
    unless same do
      changed := changed.push name.toString
  for (name, _) in old do
    unless new.any (·.1 == name) do
      changed := changed.push name.toString
  if ← scratch.pathExists then
    IO.FS.removeFile scratch
  return changed

private def compareWith (state : KeptState) (now : ModuleData) (earlier : Option ModuleData) : Json := Id.run do
  let nowFacts := factsOf state.env now
  let oldFacts := earlier.elim {} (factsOf state.env)
  let mut added := #[]
  let mut changed := #[]
  let mut axioms := #[]
  let mut newAxioms := #[]
  for (name, print, used) in nowFacts.declarations.toArray.qsort (Name.lt ·.1 ·.1) do
    let additional := used.filter fun name => name ∉ [``propext, ``Classical.choice, ``Quot.sound]
    let known := (oldFacts.declarations[name]?).elim #[] (·.2)
    if !additional.isEmpty then
      axioms := axioms.push (json% [ $(name.toString), $(additional.map toString) ])
    if additional.any (!known.contains ·) then
      newAxioms := newAxioms.push (json% [ $(name.toString), $((additional.filter (!known.contains ·)).map toString) ])
    match oldFacts.declarations[name]? with
    | none => added := added.push name.toString
    | some (oldPrint, _) => if oldPrint != print then changed := changed.push name.toString
  let removed := oldFacts.declarations.toArray.filterMap fun (name, _) =>
    if nowFacts.declarations.contains name then none else some name.toString
  return json% {
    "declarations": $(nowFacts.declarations.size), "added": $(added), "changed": $(changed), "removed": $(removed),
    "axioms": $(axioms), "newAxioms": $(newAxioms) }

/-- Files kept open for the next edit. Each one holds the states of all of its commands. -/
private def openFilesLimit : Nat := 4

/--
Checks a version of a file. Everything that can go wrong with the file itself, such as an import that doesn't exist, is
in the answer.
-/
public def quickCheck (worker : Worker) (request : QuickRequest) : IO (Worker × Json) := do
  let start ← IO.monoNanosNow
  let since (time : Nat) : IO Nat := return ((← IO.monoNanosNow) - time) / 1000000
  let name := request.name.toName
  let input := Parser.mkInputContext request.text request.file
  let (header, parserState, messages) ← Parser.parseHeader input
  if messages.hasErrors then
    let texts ← messages.toList.mapM (·.toString)
    return (worker, json% { "ok": false, "problem": $("\n".intercalate texts) })
  worker.modules.setSources <| .ofList (request.sources.toList.map fun (name, source) => (name.toName, source))
  let imports := headerToImports header
  if (HeaderSyntax.isModule header) != worker.settings.isModule then
    let problem := "the file and the worker don't both use the module system"
    return (worker, json% { "ok": false, "refused": $(problem) })
  let made ← (makeState worker.settings worker.modules (worker.shared ++ worker.kept) imports).toBaseIO
  let (state, report) ← match made with
    | .ok (.inr made) => pure made
    | .ok (.inl reason) => return (worker, json% { "ok": false, "refused": $(reason) })
    | .error problem => return (worker, json% { "ok": false, "problem": $(toString problem) })
  let mut worker := worker.keep state report
  let stateMilliseconds ← since start
  -- Results of the commands before the edit stay valid only if the file still sees exactly the same.
  let headerText := String.Pos.Raw.extract request.text 0 parserState.pos
  let last := if request.fresh then none else worker.opened.find? fun file =>
    file.name == name && file.header == headerText && file.keys == state.keys
  let (startState, startParser) ← match last with
    | some file => pure (file.start, file.parserState)
    | none =>
      let setup := { name, package? := request.package, isModule := worker.settings.isModule }
      let env ← state.startFile setup imports
      -- Lean then keeps the results of single commands, as it does for an editor.
      let options := internal.cmdlineSnapshots.set worker.settings.options false
      pure (Command.mkState env {} (← Language.Lean.reparseOptions options), parserState)
  let compiledParts ← request.compiled.mapM fun source => return (← worker.modules.read source).parts.map (·.1)
  let compiled := compiledParts.bind (·.back?)
  let changed := request.changed.foldl (init := ({} : NameSet)) fun names name => names.insert name.toName
  let compiledProofs := do
    guard !request.fresh
    return Earlier.ofCompiled (← request.compiledText) (← compiled) changed
  let good := last.bind (·.goodProofs) <|> compiledProofs
  reusedProofs.set #[]
  earlierVersions.set <| (last.map (·.proofs)).toArray ++ good.toArray
  let commands ← Language.Lean.processCommands input startParser startState (last.map fun file =>
    (file.input, file.commands))
  let commands := commands.get
  let old := last.elim {} fun file => Std.HashSet.ofArray (allCommands file.commands)
  let outcome ← reportCommands input commands old start request.limitMilliseconds
  let checkedMilliseconds ← since start
  let result := json% {
    "leanVersion": $(Lean.versionString),
    "reusedProofs": $((← reusedProofs.get).map toString),
    "continued": $(last.isSome),
    "addedModules": $(report.addedModules),
    "extensionProblem": $(report.extensionProblem),
    "stateMilliseconds": $(stateMilliseconds),
    "checkedMilliseconds": $(checkedMilliseconds)
  }
  let .finished errors final withMessages := outcome
    -- The last finished check stays the one to continue from.
    | return (worker, result.mergeObj (json% { "ok": false, "stopped": true }))
  let env := final.elabSnap.resultSnap.get.cmdState.env
  let hadMessages := declRangeExt.getState (asyncMode := .sync) env |>.foldl (init := ({} : NameSet)) fun names name _ =>
    if withMessages.any (·.toName.isSuffixOf (privateToUserName name)) then names.insert name else names
  let proofs := Earlier.ofEnvironment request.text env hadMessages
  let file : OpenFile := {
    name, header := headerText, keys := state.keys, input, parserState := startParser, start := startState, commands
    proofs, goodProofs := if errors == 0 then none else good }
  let opened := (worker.opened.filter (·.name != name)).push file
  worker := { worker with opened := opened.extract (opened.size - openFilesLimit) }
  let result := result.mergeObj (json% { "ok": $(errors == 0), "errors": $(errors) })
  if errors != 0 then
    return (worker, result)
  let module ← moduleOf env
  let key := s!"made:{worker.made}"
  worker.modules.add key module
  worker := { worker with made := worker.made + 1 }
  let #[(exported, _), _, (content, _)] := module.parts | throw <| IO.userError "the module has no parts"
  saveModuleData request.interface name exported
  let comparison := compareWith state content compiled
  let isSame ← match request.compiled.bind (·.parts[0]?) with
    | some path => pure ((← IO.FS.readBinFile path) == (← IO.FS.readBinFile request.interface))
    | none => pure false
  let extensions ← match compiledParts.bind (·[0]?) with
    | some earlier =>
      if isSame then pure #[]
      else unsafe changedExtensions (request.interface.addExtension "part") exported earlier
    | none => pure #[]
  let own := ["changed", "removed"].flatMap fun field =>
    (comparison.getObjValAs? (List String) field).toOption.getD []
  let affected := affectedBy exported ((own.map (·.toName) ++ changed.toList).foldl (·.insert ·) {})
  return (worker, result.mergeObj comparison |>.mergeObj (json% {
    "key": $(key),
    "sameInterface": $(isSame),
    "extensions": $(extensions),
    "affected": $(affected.toArray.map toString),
    "totalMilliseconds": $(← since start) }))

end Loial
