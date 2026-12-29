module

public import Lean.Elab.Frontend
import all Lean.Elab.Frontend
public import LoialWorker.Imports
import LoialWorker.Axioms
import LoialWorker.Versions
public import LoialWorker.Recording
public import LoialWorker.Passed
public import LoialWorker.Replay
public import LoialWorker.ShortForm
import LoialWorker.Facts
import Lean.Compiler.LCNF.EmitC
import all Lean.Elab.BuiltinTerm

/-!
# Checking one file

After the imports, this does what `Lean.Elab.runFrontend` and Lean's command line do. Both do the import themselves,
so they can't be called with an environment that is there already.
-/

namespace Loial
open Lean Elab

public structure CheckRequest where
  public source : System.FilePath
  /-- What is in the file. The driver has read it for the record, and the worker must not see anything else. -/
  public text : String
  public setup : ModuleSetup
  public olean : System.FilePath
  public ilean : System.FilePath
  public c : System.FilePath
  public recordings : Array Recording
  /-- Modules that were finished since the last request, with a hash of everything that they were made from. -/
  public origins? : Option (Array (String × String))
  /-- Whether the next request can be for the same file. Then the results of its commands are kept. -/
  public keeps? : Option Bool
  /-- Whether commands before the first change needn't run again. -/
  public continues? : Option Bool
  /-- The number of threads, if other files can need them, too. -/
  public threads? : Option Nat
  deriving FromJson

public def allCommands (first : Language.Lean.CommandParsedSnapshot) : Array USize := Id.run do
  let mut addresses := #[]
  let mut current := some first
  while true do
    let some command := current | break
    addresses := addresses.push (unsafe ptrAddrUnsafe command.elabSnap.resultSnap.task)
    current := command.nextCmdSnap?.map (·.get)
  return addresses

/-- The last build of a file in a process that stays. It may have had errors. -/
private structure BuiltFile where
  name : Name
  /-- What the file saw: its header, the options, and the keys of all modules. -/
  header : String
  options : String
  keys : Array String
  input : Parser.InputContext
  parserState : Parser.ModuleParserState
  filesRead : Array (System.FilePath × UInt64)
  start : Command.State
  commands : Language.Lean.CommandParsedSnapshot
  /-- With their recordings. -/
  blocks : Array Block
  declared : Std.HashMap Nat Declared

private initialize builtFiles : IO.Ref (Array BuiltFile) ← IO.mkRef #[]

/-- Each one holds the states and the info trees of all of its commands. -/
private def builtFilesLimit : Nat := 2

/-- The last finished check of a file that is being edited. It may have had errors. -/
public structure OpenFile where
  /-- The worktree that it belongs to. Another one can have a module of the same name. -/
  public folder : System.FilePath
  public name : Name
  /-- What the file saw: its header, and the keys of all modules. -/
  public header : String
  public options : String
  public keys : Array String
  public input : Parser.InputContext
  public parserState : Parser.ModuleParserState
  /-- Other files that it has read, with hashes of what was in them. -/
  public filesRead : Array (System.FilePath × UInt64)
  /-- Theorems whose proofs were taken from an earlier version, so that their text wasn't tested. -/
  public untested : Array String
  /-- Those of them that the kernel had accepted before, and wasn't asked about again. -/
  public skipped : Array String
  public start : Command.State
  public commands : Language.Lean.CommandParsedSnapshot
  public proofs : Earlier
  public passed : PassedProofs
  public hasErrors : Bool
  /-- The last version without errors, if that isn't this one. -/
  public goodProofs : Option Earlier

public structure Worker where
  /-- The worktree that the worker serves. This is also the working directory of the process. -/
  public folder : System.FilePath := ""
  public settings : ImportSettings
  public modules : ReadModules
  /-- States with what many files need. -/
  public shared : Array KeptState
  /-- States of earlier files, from the oldest to the one used last. -/
  public kept : Array KeptState := #[]
  /-- Files that were checked while someone edits them, from the oldest to the one used last. -/
  public opened : Array OpenFile := #[]
  /-- How many states of earlier files are kept, in addition to the shared ones. Each has tables of its own, with 30 to 150 MB
  for our library. The driver knows how much memory there is, and changes these numbers. -/
  public keptStates : Nat := 4
  /-- Each open file holds the states of all of its commands. -/
  public openFiles : Nat := 4

/-- The snapshot that Lean would have after the header, with the commands running. -/
private def startCommands (inputCtx : Parser.InputContext) (header : HeaderSyntax)
    (parserState : Parser.ModuleParserState) (messages : MessageLog) (env : Environment) (options : Options)
    (last : Option BuiltFile) : IO (Language.Lean.InitialSnapshot × Command.State × Language.Lean.CommandParsedSnapshot) := do
  let state := Command.mkState env messages options
  -- Lean puts the header into the info tree, from which the `.ilean` file is made.
  let imports := header.raw[2].getArgs.toList.map fun stx =>
    InfoTree.node (.ofCommandInfo { elaborator := `import, stx }) #[].toPArray'
  let tree := InfoTree.context (.commandCtx { env, fileMap := inputCtx.fileMap, ngen := { namePrefix := `_import } })
    (.node (.ofCommandInfo { elaborator := `header, stx := header }) imports.toPArray')
  let state := { state with infoState := { enabled := true, trees := #[tree].toPArray' } }
  let state := last.elim state (·.start)
  let commands ← Language.Lean.processCommands inputCtx parserState state (last.map fun file => (file.input, file.commands))
  let diagnostics ← Language.Snapshot.Diagnostics.ofMessageLog messages
  let snapshot : Language.Lean.InitialSnapshot := {
    ictx := inputCtx, stx := header, diagnostics := .empty
    metaSnap := .finished header { diagnostics := .empty }
    result? := some {
      parserState
      processedSnap := .finished header {
        diagnostics := .empty
        metaSnap := .finished header { diagnostics, infoTree? := some tree }
        result? := some { cmdState := state, firstCmdSnap := { stx? := none, cancelTk? := none, task := commands } } } } }
  return (snapshot, state, commands.get)

/--
Where answers go. It isn't the standard output: code in the files can write there, and so can programs that it starts.
-/
private initialize answers : IO.Ref (Option IO.FS.Handle) ← IO.mkRef none

/-- Opens the pipe that the driver has made, and says that it needn't keep its name any longer. -/
public def openAnswers : IO Unit := do
  let some path ← IO.getEnv "LOIAL_ANSWERS" | throw <| IO.userError "`loial` starts this program; it can't run alone"
  answers.set (some (← IO.FS.Handle.mk path .write))

/-- What files have read while they were elaborated, by the name of the module. Changes are single steps. -/
private initialize filesRead : IO.Ref (NameMap (Array (System.FilePath × UInt64))) ← IO.mkRef {}

public def takeFilesRead (module : Name) : BaseIO (Array (System.FilePath × UInt64)) :=
  filesRead.modifyGet fun all => ((all.find? module).getD #[], all.erase module)

/-- Does what Lean does, and notes which file the text depends on. -/
private def elabIncludeStr : Term.TermElab := fun stx expected? => do
  let `(include_str $path:term) := stx | throwUnsupportedSyntax
  let some folder := (System.FilePath.mk (← getFileName)).parent | throwUnsupportedSyntax
  -- Lean does the same below. Names that this numbers must not be missing there.
  let (coreState, metaState) := (← getThe Core.State, ← getThe Meta.State)
  let path ← Term.evalFilePath path
  set coreState
  set metaState
  let path := folder / path
  -- Not read here, because the file could be another one by then.
  let read ← Term.elabIncludeStr stx expected?
  let .lit (.strVal text) := read | throwError "`include_str` has given something else than a text"
  let module := (← getEnv).mainModule
  filesRead.modify fun all => all.insert module (((all.find? module).getD #[]).push (path, hash text.toUTF8))
  return read

initialize Term.termElabAttribute.addBuiltin ``includeStr `Loial.elabIncludeStr elabIncludeStr

public def filesReadToJson (files : Array (System.FilePath × UInt64)) : Json :=
  toJson <| files.map fun (path, content) => json% [ $(path.toString), $(toString content) ]

/-- One line for the driver, in a single step. -/
public def send (value : Json) : IO Unit := do
  let some output ← answers.get | throw <| IO.userError "there is nobody to answer"
  output.putStr (value.compress ++ "\n")
  output.flush

/-- The recordings of the file in the order of their blocks: a number for a replayed one, or a new one. -/
private def recordingsOf (session : Session) : Array Json :=
  let blocks := session.blocks.qsort (·.position < ·.position)
  blocks.map fun block =>
    match block.kept, block.content with
    | some recording, _ | none, .inr recording => toJson recording
    | none, .inl number => toJson number

/-- Keeps a new state for later files. -/
public def Worker.keep (worker : Worker) (state : KeptState) (report : StateReport) : Worker :=
  if report.addedModules + report.widenedModules == 0 then
    worker
  else
    let kept := worker.kept.push state
    { worker with kept := kept.extract (kept.size - worker.keptStates) }

/-- Waits for all commands. -/
private def collectMessages (snapshots : Language.SnapshotTree) : IO (Array Message) := do
  IO.wait (← snapshots.waitAll)
  return snapshots.getAll.flatMap (·.diagnostics.msgLog.unreported.toArray)

/-- Whether a message says of tactics in a replayed block that they never ran. -/
private def isAboutReplay (session : Session) (fileMap : FileMap) (message : Message) : Bool :=
  isAboutTacticsThatRan message &&
    let position := fileMap.ofPosition message.pos
    session.blocks.any fun block => block.content matches .inl _ && block.position <= position && position < block.stop

/-- The messages as `lean --json` prints them, and whether one is an error. -/
private def showMessages (messages : Array Message) (fileMap : FileMap) (session : Session) : IO (Array Json × Bool) := do
  let mut texts := #[]
  let mut hasErrors := false
  for message in messages do
    if isAboutReplay session fileMap message then
      continue
    hasErrors := hasErrors || message.severity matches .error
    texts := texts.push (← message.toJson)
  return (texts, hasErrors)

/--
The last check of a file without errors, which knows nothing of recordings: why its `sorry` looks like the rest of an error
that got lost, if so. For each error, Lean puts in a `sorry` that is marked as its own (`synthetic`), and one that somebody
has written is in the text. A macro that hides one looks the same, and then `lean` has to decide, too.
-/
private def lostError? (env : Environment) (axioms : Array (Name × Array Name)) (commands : Array (Option Syntax × MessageLog))
    (source : String) : Option String := Id.run do
  let names (text : String) := ["sorry", "admit", "stop"].any fun word => (text.splitOn word).length > 1
  for (stx?, messages) in commands do
    if messages.toArray.any (·.data.hasTag (· == `hasSorry)) then
      let text := match stx?.bind (·.getRange?) with
        | some range => String.Pos.Raw.extract source range.start range.stop
        | none => source
      if !names text then
        return some "Lean warns about `sorry` in a command that doesn't have it"
  if !axioms.any (·.2.contains ``sorryAx) then
    return none
  for (name, info) in (env.setExporting false).checked.get.constants.map₂.toList do
    let terms := #[info.type] ++ (info.value? (allowOpaque := true)).toArray
    if terms.any (·.hasSyntheticSorry) || terms.any (·.hasSorry) && !names source then
      return some s!"{privateToUserName name} has a `sorry` that isn't in the text"
  return none

/-- Files that are being checked, and whether another one ran at the same time at any point. -/
private initialize activeFiles : IO.Ref (NameMap Bool) ← IO.mkRef {}

/-- The folder in which this process works. Code in a file can change it, and that must not reach later files. -/
private initialize startFolder : System.FilePath ← IO.currentDir

/--
If a shared reference has changed while several files were checked, it isn't known which of them did it, and what the
others have seen. So none of them counts.
-/
private def checkingWithOthers (file : Name) (state : KeptState) (check : IO Json) : IO Json := do
  let isAlone ← activeFiles.modifyGet fun files =>
    let others : NameMap Bool := files.foldl (fun files name _ => files.insert name true) {}
    (files.isEmpty, others.insert file !files.isEmpty)
  if isAlone then
    renewCaches state.keys
  let answer ← try check finally IO.Process.setCurrentDir startFolder
  let hadCompany ← activeFiles.modifyGet fun files => ((files.find? file).getD true, files.erase file)
  if hadCompany then
    if ← areCachesFilled then
      builtFiles.modify (·.filter (·.name != file))
      return json% { "ok": false, "refused": "a search has looked at the imports while several files were checked" }
    for (name, mod) in ← findChangedReferences do
      if state.sees mod then
        builtFiles.modify (·.filter (·.name != file))
        return json% { "ok": false, "refused": $(s!"{name} has changed while several files were checked") }
  return answer

/-- The environment after the last command. It waits for the command. -/
public def lastEnvironment (first : Language.Lean.CommandParsedSnapshot) : Environment := Id.run do
  let mut current := first
  while true do
    let some next := current.nextCmdSnap? | break
    current := next.get
  return current.elabSnap.resultSnap.get.cmdState.env

/-- Empties the caches of a build that isn't kept anymore, except for those that another one also uses. -/
private def BuiltFile.release (file : BuiltFile) (next? : Option Environment) : BaseIO Unit :=
  releaseUnusedCaches (lastEnvironment file.commands) next?.toArray

/-- Forgets the last builds of files. No file may be running. -/
public def forgetBuiltFiles : BaseIO Unit := do
  for file in ← builtFiles.swap #[] do
    file.release none

/-- The last build of a file, if its commands would find everything as it was. -/
private def lastBuild? (request : CheckRequest) (header options : String) (keys : Array String) : IO (Option BuiltFile) := do
  unless request.continues?.getD false do
    return none
  let some file := (← builtFiles.get).find? (·.name == request.setup.name) | return none
  unless file.header == header && file.options == options && file.keys == keys do
    return none
  let areSame ← file.filesRead.allM fun (path, content) =>
    return (← (hash <$> IO.FS.readBinFile path).toBaseIO).toOption == some content
  return if areSame then some file else none

/--
Prepares the check of a file, and returns the rest as an action that can run beside others. States are made here, one
after the other, because imports can run initializers.
-/
public def prepareCheck (worker : Worker) (request : CheckRequest) : IO (Worker × IO Json) := do
  let source := request.text
  let setup := request.setup
  let inputCtx := Parser.mkInputContext source request.source.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  if messages.hasErrors then
    let texts ← messages.toList.mapM (·.toJson)
    return (worker, return json% { "ok": false, "messages": $(texts) })
  let imports := setup.imports?.getD (headerToImports header)
  if (HeaderSyntax.isModule header) != worker.settings.isModule then
    throw <| IO.userError s!"{request.source} and this worker don't both use the module system"
  worker.modules.addOrigins (areOwn := true) (request.origins?.getD #[])
  let (state, report) ← match ← makeState (wantsSyntax := true) worker.settings worker.modules
      (worker.shared ++ worker.kept) imports with
    | .inl reason => return (worker, return json% { "ok": false, "refused": $(reason) })
    | .inr made => pure made
  let worker := worker.keep state report
  if let some (mod, name) ← unknownStateFor? state.sees then
    let reason := s!"code can change {name}, so it needs a process of its own"
    return (worker, return json% {
      "ok": false, "refused": $(reason), "unknownState": $(name), "unknownStateIn": $(mod) })
  noteModules setup.name worker.modules
  let env ← state.startFile setup imports
  let env := installSearches env
  let options ← Language.Lean.reparseOptions worker.settings.options
  if let some linters := lintersThatDecide? options source state.sees then
    let reason := s!"other files could have changed {linters}"
    return (worker, return json% { "ok": false, "refused": $(reason), "needsLean": true, "helperName": $((helperNameInTextOnly? source).map toString) })
  let messages := checkDeprecatedImports env imports options inputCtx (HeaderSyntax.startPos header) messages
    (headerStx? := header)
  let headerText := String.Pos.Raw.extract source 0 parserState.pos
  let last ← lastBuild? request headerText (toString options) state.keys
  let check := do
    let keeps := request.keeps?.getD false
    try
      let answer ← finish request inputCtx header parserState messages env options report last fun file =>
        { file with header := headerText, options := toString options, keys := state.keys }
      if !keeps then
        releaseCaches env
      return answer
    catch problem =>
      builtFiles.modify (·.filter (·.name != setup.name))
      releaseCaches env
      throw problem
  return (worker, checkingWithOthers setup.name state check)
where
  finish (request : CheckRequest) (inputCtx : Parser.InputContext) (header : HeaderSyntax)
    (parserState : Parser.ModuleParserState) (messages : MessageLog) (env : Environment) (options : Options)
    (report : StateReport) (last : Option BuiltFile) (complete : BuiltFile → BuiltFile) : IO Json := do
  let setup := request.setup
  let keeps := request.keeps?.getD false
  let options := if keeps then internal.cmdlineSnapshots.set options false else options
  let same := last.elim 0 fun file => (file.input.inputString.firstDiffPos inputCtx.inputString).byteIdx
  let declared := (last.elim {} (·.declared)).filter fun _ one => one.stop.byteIdx < same
  startSession setup.name inputCtx.inputString report.importedSyntax request.recordings declared
  let (snapshot, start, commands) ← startCommands inputCtx header parserState messages env options last
  let snapshots := Language.toSnapshotTree snapshot
  let messages ← collectMessages snapshots
  let recorded ← endSession setup.name
  let (commandsKept, keptUntil) := last.elim (0, 0) fun file => commandsInBoth file.commands commands
  let kept := (last.elim #[] (·.blocks)).filter (·.position < keptUntil)
  let own := recorded.blocks.filter (keptUntil ≤ ·.position)
  let recorded := recorded.withBlocks (kept ++ own)
  let filesRead := (last.elim #[] (·.filesRead)) ++ (← takeFilesRead setup.name)
  if keeps then
    let file := complete {
      name := setup.name, header := "", options := "", keys := #[], input := inputCtx, parserState, filesRead, start, commands
      declared := recorded.declared
      blocks := recorded.blocks.filterMap fun block =>
        return { block with kept := some (← recorded.recordingOf? block) } }
    let old ← builtFiles.modifyGet fun files =>
      let others := files.filter (·.name != setup.name)
      let first := others.size + 1 - builtFilesLimit
      (files.filter (·.name == setup.name) ++ others.extract 0 first, (others.extract first).push file)
    let final := (Language.Lean.waitForFinalCmdState? snapshot).map (·.env)
    for file in old do
      file.release (if file.name == setup.name then final else none)
  let (messages, hasErrors) ← showMessages messages inputCtx.fileMap recorded
  let some final := Language.Lean.waitForFinalCmdState? snapshot
    | return json% { "ok": false, "messages": $(messages) }
  let helperName := helperNameInText? final.env inputCtx.inputString <|>
    if hasErrors then helperNameInTextOnly? inputCtx.inputString else none
  let trees := snapshots.getAll.filterMap (·.infoTree?)
  let answer := json% {
    "ok": $(!hasErrors),
    "helperName": $(helperName.map toString),
    "leanVersion": $(Lean.versionString),
    "addedModules": $(report.addedModules),
    "widenedModules": $(report.widenedModules),
    "steps": $(report.steps),
    "messages": $(messages),
    "resolveMilliseconds": $(report.resolveMilliseconds),
    "buildMilliseconds": $(report.buildMilliseconds),
    "extensionProblem": $(report.extensionProblem),
    "replayed": $((recorded.blocks.filter (·.content matches .inl _)).size),
    "filesRead": $(filesReadToJson filesRead),
    "commandsKept": $(commandsKept),
    "searched": $((recorded.blocks.filter fun block => block.content matches .inr _ && block.kept.isNone).size),
    "replayMilliseconds": $(recorded.replayMicroseconds / 1000),
    "searchMilliseconds": $((recorded.blocks.filter (·.kept.isNone)).foldl (fun sum block => sum + block.content.elim (fun _ => 0) (·.microseconds)) 0 / 1000),
    "tactics": $(Json.mkObj (recorded.tactics.toList.map fun (name, costs) => (name, toJson costs))),
    "reasons": $(Json.mkObj (recorded.reasons.toList.map fun (reason, count) => (reason, toJson count))),
    "recordings": $(recordingsOf recorded)
  }
  if hasErrors then
    if !keeps then
      releaseCaches final.env
    return answer
  let found := additionalAxioms final.env
  let axioms := found.map fun (name, axioms) => (name.toString, axioms.map toString)
  let answer := answer.mergeObj (json% { "axioms": $(axioms) })
  if let some reason := lostError? final.env found (collectCommandLints snapshots none #[]) inputCtx.inputString then
    if !keeps then
      releaseCaches final.env
    return answer.mergeObj (json% { "ok": false, "refused": $(reason), "needsLean": true, "hasUnwrittenSorry": true })
  let mut env := final.env
  for task in lateLintEntries snapshot final do
    env := Linter.codeQualityLogExt.modifyState env (· ++ task.get)
  let finalOptions := final.scopes[0]!.opts
  -- `lean` forgets the syntax of a command when it is done, so it stores no positions for these messages.
  let isKeptByLean (stx : Syntax) := Parser.isTerminalCommand stx || stx.isOfKind ``Parser.Module.header
  let commandLints := (collectCommandLints snapshots none #[]).map fun (stx?, messages) =>
    -- Lean writes these into the compiled file, too.
    let left (all : PersistentArray Message) := all.toArray.filter (!isAboutReplay recorded inputCtx.fileMap ·) |>.toPArray'
    (stx?.filter isKeptByLean, { messages with reported := left messages.reported, unreported := left messages.unreported })
  let lintedEnv ← Linter.recordLints inputCtx.fileMap env commandLints
  writeModule (writeIR := !Compiler.compiler.postponeCompile.get finalOptions) lintedEnv request.olean
  let (references, decls) ← (Server.findModuleRefs inputCtx.fileMap trees (localVars := false)).toLspModuleRefs
  let ilean : Server.Ilean :=
    { module := setup.name, directImports := Server.collectImports header, references, decls }
  IO.FS.writeFile request.ilean (toJson ilean).compress
  let c ← Compiler.LCNF.emitC setup.name |>.toIO' { fileName := request.source.toString, fileMap := default } { env }
  IO.FS.writeFile request.c c
  if !keeps then
    releaseCaches final.env
  return answer
  /-- How many commands of the last build are also in this one, and where the first other one starts. -/
  commandsInBoth (last now : Language.Lean.CommandParsedSnapshot) : Nat × String.Pos.Raw := Id.run do
    let old := Std.HashSet.ofArray (allCommands last)
    let mut current := now
    let mut count := 0
    let mut stop : String.Pos.Raw := 0
    while old.contains (unsafe ptrAddrUnsafe current.elabSnap.resultSnap.task) do
      count := count + 1
      stop := current.parserState.pos
      let some next := current.nextCmdSnap? | break
      current := next.get
    return (count, stop)

end Loial
