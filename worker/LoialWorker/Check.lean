module

public import Lean.Elab.Frontend
import all Lean.Elab.Frontend
public import LoialWorker.Imports
public import LoialWorker.Recording
import Lean.Compiler.LCNF.EmitC
import Lean.ExtraModUses
import all Lean.ExtraModUses
import Lean.Util.FoldConsts

/-!
# Checking one file

After the imports, this does what `Lean.Elab.runFrontend` and Lean's command line do. Both do the import themselves,
so they can't be called with an environment that is there already.
-/

namespace Loial
open Lean Elab

public structure CheckRequest where
  public source : System.FilePath
  public setup : System.FilePath
  public olean : System.FilePath
  public ilean : System.FilePath
  public c : System.FilePath
  /-- Make a state with exactly the file's imports, instead of using the loaded one as it is. -/
  public exactImports : Bool
  /-- Keep that state, and start later files from it. -/
  public keepState : Bool
  /-- List the modules that the file used. -/
  public reportUses : Bool
  public record : Bool
  public recordings : Array Recording
  deriving FromJson

public structure Worker where
  public settings : ImportSettings
  public modules : ReadModules
  public loaded : KeptState
  /-- States of earlier files, from the oldest to the one used last. -/
  public kept : Array KeptState := #[]

/-- Each kept state has tables of its own, so there must be a limit. -/
private def keptStatesLimit : Nat := 64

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
The modules that a file used, in the way in which `lake shake` finds them: those of all constants in its declarations,
and those that Lean has recorded for `simp` lemmas, notation, attributes, and the like. In addition, the modules of all
options that it sets.
-/
private def usedModules (env : Environment) (trees : Array InfoTree) : Array Json := Id.run do
  let mut uses : Std.HashSet ExtraModUse := {}
  for use in extraModUses.getEntries (asyncMode := .sync) env do
    uses := uses.insert use
  let moduleOf (name : Name) := env.getModuleIdxFor? name |>.bind (env.header.moduleNames[·]?)
  let exported := env.setExporting true
  let constants := env.checked.get.constants.foldStage2 (fun names name _ => names.push name) #[]
  for name in constants do
    for (view, isExported) in [(exported, true), (env.setExporting false, false)] do
      let some info := view.find? name | continue
      for used in info.getUsedConstantsAsSet do
        if let some module := moduleOf used then
          uses := uses.insert { module, isExported, isMeta := false }
  for tree in trees do
    uses := tree.foldInfo (init := uses) fun _ info uses =>
      match info with
      | .ofOptionInfo info =>
        match moduleOf info.declName with
        | some module => uses.insert { module, isExported := false, isMeta := true }
        | none => uses
      | _ => uses
  return uses.toArray.map fun use =>
    json% { "module": $(use.module), "exported": $(use.isExported), "meta": $(use.isMeta) }

/-- The recordings of the file in the order of their blocks: a number for a replayed one, or a new one. -/
private def recordingsOf (session : Session) : Array Json :=
  let blocks := session.blocks.qsort (·.position < ·.position)
  blocks.map fun block =>
    match block.content with
    | .inl number => toJson number
    | .inr recording =>
      -- A finished proof leaves nothing to prove.
      (toJson recording).mergeObj (json% { "kind": "proof", "remaining": $("".pushn '0' 32) })

public def checkFile (worker : Worker) (request : CheckRequest) : IO (Worker × Json) := do
  let source ← IO.FS.readFile request.source
  let setup ← ModuleSetup.load request.setup
  let inputCtx := Parser.mkInputContext source request.source.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  if messages.hasErrors then
    return (worker, json% { "ok": false })
  let imports := setup.imports?.getD (headerToImports header)
  let mut worker := worker
  let mut state := worker.loaded
  let mut report : StateReport :=
    { addedModules := 0, hasLeanOrder := true, resolveMilliseconds := 0, buildMilliseconds := 0 }
  if request.exactImports then
    let kept := if request.keepState then worker.kept.push worker.loaded else #[]
    (state, report) ← exactState worker.settings worker.modules kept imports
    if request.keepState then
      let kept := worker.kept.push state
      worker := { worker with kept := kept.extract (kept.size - keptStatesLimit) }
  let env ← state.startFile setup imports
  let options ← Language.Lean.reparseOptions worker.settings.options
  let messages := checkDeprecatedImports env imports options inputCtx (HeaderSyntax.startPos header) messages
    (headerStx? := header)
  session.set (if request.record then some (Session.new request.recordings) else none)
  let snapshot ← startCommands inputCtx header parserState messages env options
  let snapshots := Language.toSnapshotTree snapshot
  let hasErrors ← snapshots.runAndReport options (json := true)
  let some final := Language.Lean.waitForFinalCmdState? snapshot
    | return (worker, json% { "ok": false })
  let recorded := (← session.swap none).getD (Session.new #[])
  let mut answer := json% {
    "ok": $(!hasErrors),
    "leanVersion": $(Lean.versionString),
    "addedModules": $(report.addedModules),
    "hasLeanOrder": $(report.hasLeanOrder),
    "resolveMilliseconds": $(report.resolveMilliseconds),
    "buildMilliseconds": $(report.buildMilliseconds),
    "extensionProblem": $(report.extensionProblem),
    "replayed": $((recorded.blocks.filter (·.content matches .inl _)).size),
    "searched": $((recorded.blocks.filter (·.content matches .inr _)).size),
    "failedReplays": $(recorded.failedReplays),
    "recordings": $(recordingsOf recorded)
  }
  if hasErrors then
    return (worker, answer)
  let mut env := final.env
  let logTasks := Language.Lean.foldCmdSnaps? snapshot #[]
    (· ++ ·.elabSnap.resultSnap.get.codeQualityEntryTasks) |>.getD #[]
  for task in logTasks do
    env := Linter.codeQualityLogExt.modifyState env (· ++ task.get)
  let finalOptions := final.scopes[0]!.opts
  let lintedEnv ← Linter.recordLints inputCtx.fileMap env (collectCommandLints snapshots none #[])
  writeModule (writeIR := !Compiler.compiler.postponeCompile.get finalOptions) lintedEnv request.olean
  let trees := snapshots.getAll.filterMap (·.infoTree?)
  let (references, decls) ← (Server.findModuleRefs inputCtx.fileMap trees (localVars := false)).toLspModuleRefs
  let ilean : Server.Ilean :=
    { module := setup.name, directImports := Server.collectImports header, references, decls }
  IO.FS.writeFile request.ilean (toJson ilean).compress
  let c ← Compiler.LCNF.emitC setup.name |>.toIO' { fileName := request.source.toString, fileMap := default } { env }
  IO.FS.writeFile request.c c
  if request.reportUses then
    answer := answer.mergeObj (json% { "uses": $(usedModules env trees) })
  return (worker, answer)

end Loial
