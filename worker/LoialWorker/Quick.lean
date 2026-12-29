module

public import LoialWorker.Check
import all LoialWorker.Check
import LoialWorker.Axioms
import LoialWorker.Facts
import LoialWorker.Passed
import LoialWorker.Recording
import LoialWorker.Replay
import all Lean.Environment
import all Lean.CompactedRegion
import all Lean.Elab.Frontend
import all Lean.DeclarationRange
import LoialWorker.Versions
import Lean.PrivateName
import all Lean.OriginalConstKind
import all Lean.Util.CollectAxioms

/-!
# Checking a file while it is being edited

The result is written in the form in which importers see it, but not to the place where Lake wants it: proofs can have
been reused. So the files that depend on this one can be checked next.
-/

namespace Loial
open Lean Elab

public structure QuickRequest where
  /-- The worktree. -/
  public folder : System.FilePath
  public name : String
  public file : String
  public text : String
  public package : Option PkgId
  /-- The project's options for the file, and arguments such as `-Dname=value`. -/
  public options : LeanOptions
  public arguments : Array String
  /-- The modules of the project that the file sees, with where they come from. -/
  public sources : Array (String × ModuleSource)
  /-- The version that the project was built with. The answer says what is different from it. -/
  public compiled : Option ModuleSource
  /-- What `compiled` was made from, if known. Then its proofs can be reused. -/
  public compiledText : Option String
  /-- Modules of the project, imported directly or not, that are another version than the one `compiled` was made with: that one, and
  the one that the file sees now. -/
  public changedImports : Array (String × ModuleSource × ModuleSource)
  /-- Whether the file can use a macro that includes another file. Then no earlier proof is used. -/
  public readsFiles : Bool
  /-- Reuse nothing. -/
  public fresh : Bool
  /-- Theorems whose earlier proofs don't fit anymore. -/
  public distrusted : Array String
  /-- Proofs from builds, for a file that has no earlier version. -/
  public recordings : Array Recording
  /-- For these, hashes of what the modules of the project and of packages were made from. -/
  public origins : Array (String × String)
  public packageOrigins : Array (String × String)
  /-- For each command. -/
  public limitMilliseconds : Nat
  /-- The key that the result gets, and where its `.olean` file is written. -/
  public key : String
  public olean : System.FilePath
  deriving FromJson

/-- `-Dname=value`, as on Lean's command line. Options that libraries define are read again after the import. -/
public def addOption (options : Options) (argument : String) : IO Options := do
  let some setting := argument.dropPrefix? "-D" | throw <| IO.userError s!"unknown argument {argument}"
  let name :: value := setting.copy.splitOn "=" | throw <| IO.userError s!"unknown argument {argument}"
  let value := "=".intercalate value
  let some declaration := (← getOptionDecls).find? name.toName
    -- Lean does the same: `reparseOptions` checks these when their definitions are there.
    | return options.set name.toName value
  Language.Lean.setOption options declaration name.toName value

/-- The driver can ask to stop a check while it runs, or while it waits for its turn. All requests up to this one, in the
order in which they came, are to be stopped. -/
public initialize lastStoppedRequest : IO.Ref Nat ← IO.mkRef 0

/-- The number of the last quick check that has begun. -/
public initialize runningRequest : IO.Ref Nat ← IO.mkRef 0

public def answer (value : Json) : IO Unit :=
  send value

private partial def nameOfDeclaration? (stx : Syntax) : Option Syntax :=
  stx.find? (·.isOfKind ``Parser.Command.declId)

private structure Finished where
  errors : Nat := 0
  last : Language.Lean.CommandParsedSnapshot
  withMessages : Array String := #[]
  /-- Theorems whose proofs were taken from an earlier version, and those of them that have errors now. -/
  untested : Array String := #[]
  misfits : Array String := #[]
  /-- Reused proofs that the kernel wasn't asked about, because it had accepted them before. -/
  skipped : Array String := #[]
  /-- Lines of commands without a name, such as examples, that rest on `sorry`. -/
  unproved : Array Nat := #[]

private inductive Outcome where
  | finished (result : Finished)
  /-- Some commands have no result, so nothing can be said about the file. -/
  | stopped

/-- Waits for a task, but not longer than until a command is stopped. -/
private partial def waitFor (task : Task α) (deadline : Nat) : IO (Option α) := do
  if ← IO.hasFinished task then
    return some task.get
  if (← runningRequest.get) ≤ (← lastStoppedRequest.get) || (← IO.monoMsNow) ≥ deadline then
    return none
  IO.sleep 1
  waitFor task deadline

/--
Tells the driver about each command as soon as it is finished, with its proof.

Lean gives no message for a command that is stopped. So once a command has run out of time, the whole check is stopped,
and its results aren't used.
-/
private def reportCommands (input : Parser.InputContext) (first : Language.Lean.CommandParsedSnapshot)
    (old : Std.HashSet USize) (untested skipped : Array String) (session : PassingSession) (start limit : Nat) : IO Outcome := do
  let since (time : Nat) : IO Nat := return ((← IO.monoNanosNow) - time) / 1000000
  let mut result : Finished := { last := first }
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
      -- A tactic can go on for a while. After the answer, the worker can turn to another worktree, and what still ran would find
      -- another working directory and other modules under the same names. It could also write to what the next check uses. So
      -- there is no answer before everything has ended. The driver ends a worker for which that takes too long.
      discard <| IO.wait (← (Language.toSnapshotTree first).waitAll)
      return .stopped
    let some _ ← waitFor (← tree.waitAll) deadline | return ← stop
    let next? ← match command.nextCmdSnap? with
      | none => pure none
      | some next => match ← waitFor next.task deadline with
        | some next => pure (some next)
        | none => return ← stop
    let isOld := old.contains (unsafe ptrAddrUnsafe command.elabSnap.resultSnap.task)
    let reused ← reusedProofs.get
    let isReused := (nameOfDeclaration? command.stx).any fun declaration => reused.any (declaration[0].getId.isSuffixOf ·)
    let mut messages := #[]
    let mut commandErrors := 0
    for snapshot in #[command.toSnapshot] ++ tree.getAll do
      for message in snapshot.diagnostics.msgLog.unreported do
        if isReused && isAboutTacticsThatRan message then
          continue
        if message.severity matches .error then
          commandErrors := commandErrors + 1
        if name.isNone && message.data.hasTag (· == `hasSorry) then
          result := { result with unproved := result.unproved.push line }
        messages := messages.push (json% {
          "severity": $(toJson message.severity),
          "line": $(message.pos.line),
          "column": $(message.pos.column),
          "text": $(← message.data.toString) })
    result := { result with errors := result.errors + commandErrors }
    if !messages.isEmpty then
      result := { result with withMessages := result.withMessages ++ name.toArray }
    if isReused || isOld && name.any untested.contains then
      result := { result with untested := result.untested ++ name.toArray }
    -- The text of a wrapped theorem can have run. No error counts before Lean has seen the theorem as it is.
    let isWrapped := (← wrappedTheorems.get).any fun known => name.any (·.toName == known)
    if commandErrors > 0 && (isReused || isOld && name.any untested.contains || isWrapped) then
      result := { result with misfits := result.misfits ++ name.toArray }
    -- For a command that didn't run again, the kernel wasn't asked either, so what was left out there is still left out.
    let isSkipped ← if isOld then pure (name.any skipped.contains) else
      pure <| isReused && (← session.skippedTheorems).any fun known => name.any (·.toName.isSuffixOf known)
    if isSkipped then
      result := { result with skipped := result.skipped ++ name.toArray }
    if name.isSome || !messages.isEmpty then
      send (json% {
        "event": "command",
        "line": $(line), "name": $(name), "unchanged": $(isOld), "reused": $(isReused), "errors": $(commandErrors),
        "milliseconds": $(← since start), "ownMilliseconds": $(← since began), "messages": $(messages) })
    match next? with
    | some next => command := next
    | none =>
      -- Every file has an end, unless Lean was stopped before it.
      return if Parser.isTerminalCommand command.stx then .finished { result with last := command } else .stopped
  return .stopped

/-- What the compiled files of the checked version would contain. -/
private def moduleOf (env : Environment) : IO ReadModule := do
  -- There is no file behind it. Only the functions that unload modules look at regions, and nothing calls them.
  let region : CompactedRegion := {
    filePath := "", size := 0, isMemoryMapped := false, baseAddr := 0, bufferOffset := 0
    root := unsafe unsafeCast () }
  let entries ← computeExtEntries env
  let part (level : OLeanLevel) : IO (ModuleData × CompactedRegion) :=
    return (finishModuleData (← mkModuleData env level entries), region)
  if !env.header.isModule then
    return { parts := #[(finishModuleData (← mkModuleData env), region)] }
  return {
    parts := #[← part .exported, ← part .server, ← part .private]
    irParts := #[(finishModuleData default, region), (finishModuleData (mkIRData env), region)] }

/-- Writes the same files as `writeModule`, which would do the work of `moduleOf` again. -/
private def ReadModule.write (module : ReadModule) (name : Name) (olean : System.FilePath) : IO Unit := do
  if let #[(data, _)] := module.parts then
    saveModuleData olean name data
  else
    let named (levels : Array System.FilePath) (parts : Array (ModuleData × CompactedRegion)) :=
      levels.zip (parts.map (·.1))
    saveModuleDataParts name <|
      named (#[OLeanLevel.exported, .server, .private].map (·.adjustFileName olean)) module.parts
    saveModuleDataParts (name ++ `ir) <| named (#["ir.sig", "ir"].map olean.withExtension) module.irParts

private def compareWith (state : KeptState) (now : ModuleData) (earlier : Option ModuleData) : Json := Id.run do
  let nowFacts := factsOf state.env now
  let oldFacts := earlier.elim {} (factsOf state.env)
  let mut added := #[]
  let mut changed := #[]
  -- Also for what isn't counted as a declaration, such as the function for a default value.
  let axioms := (additionalAxiomsIn state.env now).map fun (name, axioms) => (name.toString, axioms.map toString)
  for (name, print, _) in nowFacts.declarations.toArray.qsort (Name.lt ·.1 ·.1) do
    match oldFacts.declarations[name]? with
    | none => added := added.push name.toString
    | some (oldPrint, _) => if oldPrint != print then changed := changed.push name.toString
  let removed := oldFacts.declarations.toArray.filterMap fun (name, _) =>
    if nowFacts.declarations.contains name then none else some name.toString
  return json% {
    "declarations": $(nowFacts.declarations.size), "added": $(added), "changed": $(changed), "removed": $(removed),
    "axioms": $(axioms) }

/-- Empties the caches of a check that isn't kept anymore, except for those that one of the others also uses. -/
private def OpenFile.release (file : OpenFile) (others : Array OpenFile) : BaseIO Unit :=
  releaseUnusedCaches (lastEnvironment file.commands) (others.map (lastEnvironment ·.commands))

/--
The theorems with other proofs in the imports, compared with the last build. If anything else is different there, or if it can't be found
out, there is no answer, and nothing of that build is used.
-/
private def otherProofsInImports? (env : Environment) (scratch : System.FilePath) (modules : ReadModules)
    (changed : Array (String × ModuleSource × ModuleSource)) : BaseIO (Option NameSet) := do
  let find : IO (Option NameSet) := do
    let mut found := {}
    for (_, before, now) in changed do
      let some names ← otherProofs? env scratch (← modules.read before) (← modules.read now) | return none
      found := names.foldl (·.insert ·) found
    return some found
  return (← find.toBaseIO).toOption.join

/-- Allocates memory in blocks of many sizes. The result depends on all of them, so that the compiler leaves nothing out. -/
@[noinline] private def allocateSome (seed : Nat) : BaseIO Nat := do
  let mut sum := 0
  for size in 0...64 do
    let mut blocks : Array (Array Nat) := #[]
    for _ in 0...200 do
      blocks := blocks.push (Array.replicate (size * 2 + seed) seed)
    sum := sum + blocks.foldl (· + ·.size) 0
  for size in 1...8 do
    sum := sum + (Array.replicate (size * 200000 + seed) seed).size
  return sum

/--
Memory goes back to the system through the thread that has allocated it, and only when that one allocates something again. So
this lets all threads of the pool do that. Each one waits a moment for the others, because one thread could take all tasks.
It is a request of its own after `rest`: the task of that request refers to what the worker was before, until it has ended.
-/
public def returnMemory : BaseIO Unit := do
  let count := ((← IO.getEnv "LEAN_NUM_THREADS").bind (·.toNat?)).getD 1
  for _ in 0...3 do
    let started ← IO.mkRef 0
    let tasks ← (List.range count).mapM fun number => BaseIO.asTask (prio := .max) do
      started.modify (· + 1)
      for _ in 0...50 do
        if (← started.get) < count then
          IO.sleep 1
      allocateSome (number + 1)
    for task in tasks do
      discard <| IO.wait task
    discard <| allocateSome 1
    -- The allocator doesn't give it back at once, for the case that somebody wants it again.
    IO.sleep 20

/--
Forgets what only saves time, for a worker that nobody has asked for a while. What it has read of modules stays, also because
it is the only one to have some of the project's. So do the shared states, which are permanent. No file may be running.
-/
public def Worker.rest (worker : Worker) : BaseIO Worker := do
  for file in worker.opened do
    file.release #[]
  forgetBuiltFiles
  forgetSession
  forgetCheckpoints
  reusedProofs.set #[]
  wrappedTheorems.set #[]
  offerProofs #[] "" {}
  renewCaches #[]
  return { worker with kept := #[], opened := #[] }

/--
Keeps no more than this from now on. The next check only takes longer. Files of a build can be running: they hold the
states that they need themselves.
-/
public def Worker.limit (worker : Worker) (keptStates openFiles : Nat) : BaseIO Worker := do
  let opened := worker.opened.extract (worker.opened.size - openFiles)
  for file in worker.opened.extract 0 (worker.opened.size - openFiles) do
    file.release opened
  let kept := worker.kept.extract (worker.kept.size - keptStates)
  return { worker with keptStates, openFiles, opened, kept }

/--
Turns to another worktree. The working directory belongs to the process, so a worker serves one worktree at a time. States and
open files stay: they say themselves what they were made from.

Nothing of an earlier check runs anymore. Requests are worked on one after the other, and `reportCommands` waits for all
tasks of a check, with linters and the kernel, before there is an answer, also if the check was stopped. Only a thread that
code in a file has started by itself could go on, and Lean doesn't wait for such a thread either. Its result can't get into
another check: for that, it would need a reference that outlives the check, and a file that sees one is refused.
-/
private def Worker.moveTo (worker : Worker) (folder : System.FilePath) : IO Worker := do
  if worker.folder == folder then
    return worker
  IO.Process.setCurrentDir folder
  return { worker with folder, modules := ← worker.modules.forAnotherFolder }

/--
Checks a version of a file. Everything that can go wrong with the file itself, such as an import that doesn't exist, is
in the answer.
-/
public def quickCheck (worker : Worker) (request : QuickRequest) : IO (Worker × Json) := do
  let start ← IO.monoNanosNow
  let since (time : Nat) : IO Nat := return ((← IO.monoNanosNow) - time) / 1000000
  let name := request.name.toName
  let isThis (file : OpenFile) := file.folder == request.folder && file.name == name
  let worker ← worker.moveTo request.folder
  let input := Parser.mkInputContext request.text request.file
  let (header, parserState, messages) ← Parser.parseHeader input
  if messages.hasErrors then
    let texts ← messages.toList.mapM (·.toString)
    return (worker, json% { "ok": false, "problem": $("\n".intercalate texts) })
  worker.modules.setSources <| .ofList (request.sources.toList.map fun (name, source) => (name.toName, source))
  let imports := headerToImports header
  let options ← request.arguments.foldlM addOption worker.settings.options
  let options := options.mergeBy (fun _ _ fromProject => fromProject) request.options.toOptions
  let settings := { worker.settings with options, isModule := HeaderSyntax.isModule header }
  if let some reason ← whyOtherRestrictions? options then
    return (worker, json% { "ok": false, "refused": $(reason) })
  worker.modules.addOrigins (areOwn := true) request.origins
  worker.modules.addOrigins (areOwn := false) request.packageOrigins
  let made ← (makeState (wantsSyntax := !request.recordings.isEmpty) settings worker.modules (worker.shared ++ worker.kept) imports).toBaseIO
  let (state, report) ← match made with
    | .ok (.inr made) => pure made
    | .ok (.inl reason) => return (worker, json% { "ok": false, "refused": $(reason) })
    | .error problem => return (worker, json% { "ok": false, "problem": $(toString problem) })
  let mut worker := worker.keep state report
  if let some reason ← takeProcess? state.sees (lintersThatDecide? options request.text state.sees) then
    return (worker, json% { "ok": false, "refused": $(reason) })
  renewCaches state.keys
  let stateMilliseconds ← since start
  -- Results of the commands before the edit stay valid only if the file still sees exactly the same.
  let headerText := String.Pos.Raw.extract request.text 0 parserState.pos
  let optionsText := toString options
  let last := worker.opened.find? fun file =>
    isThis file && file.header == headerText && file.keys == state.keys && file.options == optionsText
  let isUnchanged (path : System.FilePath) (content : UInt64) : IO Bool :=
    return (← (hash <$> IO.FS.readBinFile path).toBaseIO).toOption == some content
  let last ← match last with
    | some file => do
      let areUnchanged ← file.filesRead.allM fun (path, content) => isUnchanged path content
      pure (if areUnchanged && !request.fresh then some file else none)
    | none => pure none
  -- After a misfit, all commands run again.
  let continued := if request.distrusted.isEmpty then last else none
  let (startState, startParser) ← match last with
    | some file => pure (file.start, file.parserState)
    | none =>
      let setup := { name, package? := request.package, isModule := settings.isModule }
      noteModules name worker.modules
      let env ← state.startFile setup imports
      -- Lean then keeps the results of single commands, as it does for an editor.
      let options := internal.cmdlineSnapshots.set options false
      pure (Command.mkState env {} (← Language.Lean.reparseOptions options), parserState)
  let compiled ← request.compiled.mapM fun source => return (← worker.modules.read source).parts.back?.map (·.1)
  let compiled := compiled.join
  let session ← startPassing request.text startState.env (last.map (·.passed))
  let ofLast := last.bind (·.goodProofs)
  let compiledProofs ← match request.compiledText, compiled with
    | some text, some data => do
      if request.fresh || request.readsFiles || ofLast.isSome then
        pure none
      else
        let others? ← otherProofsInImports? startState.env (request.olean.addExtension "entries") worker.modules request.changedImports
        pure <| others?.map (Earlier.ofCompiled text data)
    | _, _ => pure none
  let good := ofLast <|> compiledProofs
  reusedProofs.set #[]
  wrappedTheorems.set #[]
  let offered := if request.readsFiles then #[] else (last.map (·.proofs)).toArray ++ good.toArray
  let ownModules := request.sources.foldl (init := ({} : NameSet)) fun names (name, _) => names.insert name.toName
  offerProofs (offered.map (·.without request.distrusted)) request.text ownModules
  let canReplay := last.isNone && good.isNone && !request.fresh && !request.recordings.isEmpty
  if canReplay then
    startReplays name request.text report.importedSyntax request.recordings
  discard <| takeFilesRead name
  let commands ← Language.Lean.processCommands input startParser startState (continued.map fun file =>
    (file.input, file.commands))
  let commands := commands.get
  let old := continued.elim {} fun file => Std.HashSet.ofArray (allCommands file.commands)
  let outcome ← reportCommands input commands old (continued.elim #[] (·.untested)) (continued.elim #[] (·.skipped))
    session start request.limitMilliseconds
  let replays ← endSession name
  let filesRead := (continued.elim #[] (·.filesRead)) ++ (← takeFilesRead name)
  let result := json% {
    "leanVersion": $(Lean.versionString),
    "continued": $(continued.isSome),
    "addedModules": $(report.addedModules),
    "extensionProblem": $(report.extensionProblem),
    "stateMilliseconds": $(stateMilliseconds),
    "steps": $(report.steps),
    "checkedMilliseconds": $(← since start),
    "filesRead": $(filesReadToJson filesRead),
    "replayed": $(replays.blocks.size),
    "reasons": $(Json.mkObj <| replays.reasons.toList.map fun (reason, count) => (reason, toJson count))
  }
  let .finished finished := outcome
    -- The last finished check stays the one to continue from.
    | return (worker, result.mergeObj (json% { "ok": false, "stopped": true }))
  let env := finished.last.elabSnap.resultSnap.get.cmdState.env
  let helperName := helperNameInText? env request.text <|>
    if finished.errors != 0 then helperNameInTextOnly? request.text else none
  let hadMessages := declRangeExt.getState (asyncMode := .sync) env |>.foldl (init := ({} : NameSet)) fun names name _ =>
    if finished.withMessages.any (·.toName.isSuffixOf (privateToUserName name)) then names.insert name else names
  let proofs := Earlier.ofEnvironment request.text env hadMessages
  let passed ← session.finish env
  let file : OpenFile := {
    folder := request.folder, name, header := headerText, options := optionsText, keys := state.keys, filesRead, untested := finished.untested, skipped := finished.skipped
    input, parserState := startParser, start := startState, commands, proofs, passed
    hasErrors := finished.errors != 0
    goodProofs := if finished.errors == 0 then none else good <|> last.bind fun last =>
      if last.hasErrors then none else some last.proofs }
  let opened := (worker.opened.filter (!isThis ·)).push file
  let opened := opened.extract (opened.size - worker.openFiles)
  for old in worker.opened do
    unless opened.any (fun kept => kept.folder == old.folder && kept.name == old.name) && !isThis old do
      old.release opened
  worker := { worker with opened }
  let result := result.mergeObj (json% {
    "ok": $(finished.errors == 0), "helperName": $(helperName.map toString), "errors": $(finished.errors), "untested": $(finished.untested), "skipped": $(finished.skipped),
    "misfits": $(finished.misfits), "unproved": $(finished.unproved) })
  if finished.errors != 0 then
    return (worker, result)
  -- With `fresh`, no recording and no earlier proof was used, so there it is what Lean itself says.
  if !request.fresh then
    let commandMessages := collectCommandLints (Language.toSnapshotTree commands) none #[]
    if let some reason := lostError? env (additionalAxioms env) commandMessages request.text then
      return (worker, result.mergeObj (json% { "ok": false, "lostError": $(reason) }))
  let module ← moduleOf env
  module.write name request.olean
  worker.modules.add request.key module
  let some (content, _) := module.parts.back? | throw <| IO.userError "the module has no parts"
  return (worker, result.mergeObj (compareWith state content compiled) |>.mergeObj (json% {
    "totalMilliseconds": $(← since start) }))

end Loial
