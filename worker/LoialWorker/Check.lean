module

public import Lean.Elab.Frontend
import all Lean.Elab.Frontend
public import LoialWorker.Imports
public import LoialWorker.Recording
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
  public setup : ModuleSetup
  public olean : System.FilePath
  public ilean : System.FilePath
  public c : System.FilePath
  public recordings : Array Recording
  /-- Modules that were finished since the last request, with a hash of everything that they were made from. -/
  public origins? : Option (Array (String × String))
  deriving FromJson

/-- The last finished check of a file that is being edited. It may have had errors. -/
public structure OpenFile where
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
  public start : Command.State
  public commands : Language.Lean.CommandParsedSnapshot
  public proofs : Earlier
  /-- The last version without errors, if that isn't this one. -/
  public goodProofs : Option Earlier

public structure Worker where
  public settings : ImportSettings
  public modules : ReadModules
  /-- States with what many files need. -/
  public shared : Array KeptState
  /-- States of earlier files, from the oldest to the one used last. -/
  public kept : Array KeptState := #[]
  /-- Files that were checked while someone edits them, from the oldest to the one used last. -/
  public opened : Array OpenFile := #[]

/-- Each kept state has tables of its own, with 30 to 150 MB for our library. The shared states are kept in addition. -/
public def keptStatesLimit : Nat := 4

/-- The snapshot that Lean would have after the header, with the commands running. -/
private def startCommands (inputCtx : Parser.InputContext) (header : HeaderSyntax)
    (parserState : Parser.ModuleParserState) (messages : MessageLog) (env : Environment) (options : Options) :
    IO Language.Lean.InitialSnapshot := do
  let state := Command.mkState env messages options
  -- Lean puts the header into the info tree, from which the `.ilean` file is made.
  let imports := header.raw[2].getArgs.toList.map fun stx =>
    InfoTree.node (.ofCommandInfo { elaborator := `import, stx }) #[].toPArray'
  let tree := InfoTree.context (.commandCtx { env, fileMap := inputCtx.fileMap, ngen := { namePrefix := `_import } })
    (.node (.ofCommandInfo { elaborator := `header, stx := header }) imports.toPArray')
  let state := { state with infoState := { enabled := true, trees := #[tree].toPArray' } }
  let commands ← Language.Lean.processCommands inputCtx parserState state
  let diagnostics ← Language.Snapshot.Diagnostics.ofMessageLog messages
  return {
    ictx := inputCtx, stx := header, diagnostics := .empty
    metaSnap := .finished header { diagnostics := .empty }
    result? := some {
      parserState
      processedSnap := .finished header {
        diagnostics := .empty
        metaSnap := .finished header { diagnostics, infoTree? := some tree }
        result? := some { cmdState := state, firstCmdSnap := { stx? := none, cancelTk? := none, task := commands } } } } }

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
  let path := folder / (← Term.evalFilePath path)
  let content := hash (← IO.FS.readBinFile path)
  let module := (← getEnv).mainModule
  filesRead.modify fun all => all.insert module (((all.find? module).getD #[]).push (path, content))
  Term.elabIncludeStr stx expected?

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
    match block.content with
    | .inl number => toJson number
    | .inr recording => toJson recording

/-- Keeps a new state for later files. -/
public def Worker.keep (worker : Worker) (state : KeptState) (report : StateReport) : Worker :=
  if report.addedModules + report.widenedModules == 0 then
    worker
  else
    let kept := worker.kept.push state
    { worker with kept := kept.extract (kept.size - keptStatesLimit) }

/-- Waits for all commands. -/
private def collectMessages (snapshots : Language.SnapshotTree) : IO (Array Message) := do
  IO.wait (← snapshots.waitAll)
  return snapshots.getAll.flatMap (·.diagnostics.msgLog.unreported.toArray)

/-- The messages as `lean --json` prints them, and whether one is an error. -/
private def showMessages (messages : Array Message) (fileMap : FileMap) (session : Session) : IO (Array Json × Bool) := do
  let replayed := session.blocks.filter (·.content matches .inl _)
  let mut texts := #[]
  let mut hasErrors := false
  for message in messages do
    if isAboutTacticsThatRan message then
      let position := fileMap.ofPosition message.pos
      if replayed.any fun block => block.position <= position && position < block.stop then
        continue
    hasErrors := hasErrors || message.severity matches .error
    texts := texts.push (← message.toJson)
  return (texts, hasErrors)

/-- Files that are being checked, and whether another one ran at the same time at any point. -/
private initialize activeFiles : IO.Ref (NameMap Bool) ← IO.mkRef {}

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
  let answer ← try check finally pure ()
  let hadCompany ← activeFiles.modifyGet fun files => ((files.find? file).getD true, files.erase file)
  if hadCompany then
    if ← areCachesFilled then
      return json% { "ok": false, "refused": "a search has looked at the imports while several files were checked" }
    for (name, mod) in ← findChangedReferences do
      if state.sees mod then
        return json% { "ok": false, "refused": $(s!"{name} has changed while several files were checked") }
  return answer

/--
Prepares the check of a file, and returns the rest as an action that can run beside others. States are made here, one
after the other, because imports can run initializers.
-/
public def prepareCheck (worker : Worker) (request : CheckRequest) : IO (Worker × IO Json) := do
  let source ← IO.FS.readFile request.source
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
  let (state, report) ← match ← makeState (wantsSyntaxPrint := true) worker.settings worker.modules
      (worker.shared ++ worker.kept) imports with
    | .inl reason => return (worker, return json% { "ok": false, "refused": $(reason) })
    | .inr made => pure made
  let worker := worker.keep state report
  if let some name ← unknownStateFor? state.sees then
    let reason := s!"code can change {name}, so it needs a process of its own"
    return (worker, return json% { "ok": false, "refused": $(reason), "unknownState": $(name) })
  let env ← state.startFile setup imports
  let env := installSearches env
  let options ← Language.Lean.reparseOptions worker.settings.options
  let messages := checkDeprecatedImports env imports options inputCtx (HeaderSyntax.startPos header) messages
    (headerStx? := header)
  let check := do
    try finish request inputCtx header parserState messages env options report
    finally releaseCaches env
  return (worker, checkingWithOthers setup.name state check)
where
  finish (request : CheckRequest) (inputCtx : Parser.InputContext) (header : HeaderSyntax)
    (parserState : Parser.ModuleParserState) (messages : MessageLog) (env : Environment) (options : Options)
    (report : StateReport) : IO Json := do
  let setup := request.setup
  startSession setup.name inputCtx.inputString report.syntaxPrint request.recordings
  let snapshot ← startCommands inputCtx header parserState messages env options
  let snapshots := Language.toSnapshotTree snapshot
  let messages ← collectMessages snapshots
  let recorded ← endSession setup.name
  let (messages, hasErrors) ← showMessages messages inputCtx.fileMap recorded
  let some final := Language.Lean.waitForFinalCmdState? snapshot
    | return json% { "ok": false, "messages": $(messages) }
  let trees := snapshots.getAll.filterMap (·.infoTree?)
  let answer := json% {
    "ok": $(!hasErrors),
    "leanVersion": $(Lean.versionString),
    "addedModules": $(report.addedModules),
    "widenedModules": $(report.widenedModules),
    "steps": $(report.steps),
    "messages": $(messages),
    "resolveMilliseconds": $(report.resolveMilliseconds),
    "buildMilliseconds": $(report.buildMilliseconds),
    "extensionProblem": $(report.extensionProblem),
    "replayed": $((recorded.blocks.filter (·.content matches .inl _)).size),
    "filesRead": $(filesReadToJson (← takeFilesRead setup.name)),
    "searched": $((recorded.blocks.filter (·.content matches .inr _)).size),
    "replayMilliseconds": $(recorded.replayMicroseconds / 1000),
    "searchMilliseconds": $(recorded.blocks.foldl (fun sum block => sum + block.content.elim (fun _ => 0) (·.microseconds)) 0 / 1000),
    "tactics": $(Json.mkObj (recorded.tactics.toList.map fun (name, costs) => (name, toJson costs))),
    "reasons": $(Json.mkObj (recorded.reasons.toList.map fun (reason, count) => (reason, toJson count))),
    "recordings": $(recordingsOf recorded)
  }
  if hasErrors then
    releaseCaches final.env
    return answer
  let axioms := (additionalAxioms final.env).map fun (name, axioms) => (name.toString, axioms.map toString)
  let answer := answer.mergeObj (json% { "axioms": $(axioms) })
  let mut env := final.env
  let logTasks := Language.Lean.foldCmdSnaps? snapshot #[]
    (· ++ ·.elabSnap.resultSnap.get.codeQualityEntryTasks) |>.getD #[]
  for task in logTasks do
    env := Linter.codeQualityLogExt.modifyState env (· ++ task.get)
  let finalOptions := final.scopes[0]!.opts
  let lintedEnv ← Linter.recordLints inputCtx.fileMap env (collectCommandLints snapshots none #[])
  writeModule (writeIR := !Compiler.compiler.postponeCompile.get finalOptions) lintedEnv request.olean
  let (references, decls) ← (Server.findModuleRefs inputCtx.fileMap trees (localVars := false)).toLspModuleRefs
  let ilean : Server.Ilean :=
    { module := setup.name, directImports := Server.collectImports header, references, decls }
  IO.FS.writeFile request.ilean (toJson ilean).compress
  let c ← Compiler.LCNF.emitC setup.name |>.toIO' { fileName := request.source.toString, fileMap := default } { env }
  IO.FS.writeFile request.c c
  releaseCaches final.env
  return answer

end Loial
