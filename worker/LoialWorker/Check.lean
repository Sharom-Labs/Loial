module

public import Lean.Elab.Frontend
import all Lean.Elab.Frontend
public import LoialWorker.Imports
public import LoialWorker.Recording
public import LoialWorker.Replay
import Lean.Compiler.LCNF.EmitC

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
  deriving FromJson

/-- The last finished check of a file that is being edited. It may have had errors. -/
public structure OpenFile where
  public name : Name
  /-- What the file saw: its header, and the keys of all modules. -/
  public header : String
  public keys : Array String
  public input : Parser.InputContext
  public parserState : Parser.ModuleParserState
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
  /-- Numbers the modules that the worker makes itself. -/
  public made : Nat := 0

/-- Each kept state has tables of its own, so there must be a limit. -/
public def keptStatesLimit : Nat := 64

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

/-- One line for the driver, in a single step. Any other line is output of the files that are being checked. -/
public def send (mark : String) (value : Json) : IO Unit := do
  let output ← IO.getStdout
  output.putStr s!"\x1e{mark} {value.compress}\n"
  output.flush

/-- The recordings of the file in the order of their blocks: a number for a replayed one, or a new one. -/
private def recordingsOf (session : Session) : Array Json :=
  let blocks := session.blocks.qsort (·.position < ·.position)
  blocks.map fun block =>
    match block.content with
    | .inl number => toJson number
    | .inr recording =>
      -- A finished proof leaves nothing to prove.
      (toJson recording).mergeObj (json% { "kind": "proof", "remaining": $("".pushn '0' 32) })

/-- Keeps a new state for later files. -/
public def Worker.keep (worker : Worker) (state : KeptState) (report : StateReport) : Worker :=
  if report.addedModules + report.widenedModules == 0 then
    worker
  else
    let kept := worker.kept.push state
    { worker with kept := kept.extract (kept.size - keptStatesLimit) }

/-- Waits for all commands. Returns their messages as `lean --json` prints them, and whether one is an error. -/
private def collectMessages (snapshots : Language.SnapshotTree) : IO (Array Json × Bool) := do
  IO.wait (← snapshots.waitAll)
  let mut texts := #[]
  let mut hasErrors := false
  for snapshot in snapshots.getAll do
    for message in snapshot.diagnostics.msgLog.unreported do
      hasErrors := hasErrors || message.severity matches .error
      texts := texts.push (← message.toJson)
  return (texts, hasErrors)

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
  let (state, report) ← makeState worker.settings worker.modules (worker.shared ++ worker.kept) imports
  let worker := worker.keep state report
  let env ← state.startFile setup imports
  let options ← Language.Lean.reparseOptions worker.settings.options
  let messages := checkDeprecatedImports env imports options inputCtx (HeaderSyntax.startPos header) messages
    (headerStx? := header)
  return (worker, finish request inputCtx header parserState messages env options report)
where
  finish (request : CheckRequest) (inputCtx : Parser.InputContext) (header : HeaderSyntax)
    (parserState : Parser.ModuleParserState) (messages : MessageLog) (env : Environment) (options : Options)
    (report : StateReport) : IO Json := do
  let setup := request.setup
  startSession setup.name request.recordings
  let snapshot ← startCommands inputCtx header parserState messages env options
  let snapshots := Language.toSnapshotTree snapshot
  let (messages, hasErrors) ← collectMessages snapshots
  let recorded ← endSession setup.name
  let some final := Language.Lean.waitForFinalCmdState? snapshot
    | return json% { "ok": false, "messages": $(messages) }
  let trees := snapshots.getAll.filterMap (·.infoTree?)
  let answer := json% {
    "ok": $(!hasErrors),
    "leanVersion": $(Lean.versionString),
    "addedModules": $(report.addedModules),
    "widenedModules": $(report.widenedModules),
    "messages": $(messages),
    "resolveMilliseconds": $(report.resolveMilliseconds),
    "buildMilliseconds": $(report.buildMilliseconds),
    "extensionProblem": $(report.extensionProblem),
    "replayed": $((recorded.blocks.filter (·.content matches .inl _)).size),
    "searched": $((recorded.blocks.filter (·.content matches .inr _)).size),
    "replayMilliseconds": $(recorded.replayMicroseconds / 1000),
    "searchMilliseconds": $(recorded.blocks.foldl (fun sum block => sum + block.content.elim (fun _ => 0) (·.microseconds)) 0 / 1000),
    "reasons": $(Json.mkObj (recorded.reasons.toList.map fun (reason, count) => (reason, toJson count))),
    "recordings": $(recordingsOf recorded)
  }
  if hasErrors then
    return answer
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
  return answer

end Loial
