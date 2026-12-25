module

public import Lean.Elab.Frontend
import LoialWorker.Check
import LoialWorker.Facts

/-!
# The worker: requests on standard input, answers on standard output

One JSON object per line. An answer starts with a mark; any other line is a message about the file being checked.
-/

open Lean Loial

private structure LoadRequest where
  setup : System.FilePath
  isModule : Bool
  imports : Array Import
  deriving FromJson

/-- `-Dname=value`, as on Lean's command line. Options that libraries define are read again after the import. -/
private def addOption (options : Options) (argument : String) : IO Options := do
  let some setting := argument.dropPrefix? "-D" | throw <| IO.userError s!"unknown argument {argument}"
  let name :: value := setting.copy.splitOn "=" | throw <| IO.userError s!"unknown argument {argument}"
  let value := "=".intercalate value
  let some declaration := (← getOptionDecls).find? name.toName
    -- Lean does the same: `reparseOptions` checks these when their definitions are there.
    | return options.set name.toName value
  Language.Lean.setOption options declaration name.toName value

private def load (options : Options) (request : LoadRequest) : IO (Worker × Json) := do
  let setup ← ModuleSetup.load request.setup
  setup.dynlibs.forM Lean.loadDynlib
  setup.plugins.forM fun plugin => Lean.loadPlugin plugin.path plugin.initFn?
  let options := internal.cmdlineSnapshots.setIfNotSet options true
  let options := Elab.async.setIfNotSet options true
  let options := options.mergeBy (fun _ _ fromSetup => fromSetup) setup.options.toOptions
  let settings := { options, isModule := request.isModule }
  let modules ← ReadModules.new setup.importArts
  let (loaded, report) ← exactState settings modules #[] request.imports
  return ({ settings, modules, loaded }, json% {
    "addedModules": $(report.addedModules),
    "resolveMilliseconds": $(report.resolveMilliseconds),
    "buildMilliseconds": $(report.buildMilliseconds)
  })

/-- Reads compiled files of one module, as different builds have written them. -/
private def facts (worker : Worker) (request : Json) : IO (Worker × Json) := do
  let imports ← IO.ofExcept (request.getObjValAs? (Array Import) "imports")
  let oleans ← IO.ofExcept (request.getObjValAs? (Array System.FilePath) "oleans")
  let (state, _) ← exactState worker.settings worker.modules #[] imports
  return (worker, json% { "facts": $(← oleans.mapM (factsOf state.env)) })

private def answer (value : Json) : IO Unit := do
  let output ← IO.getStdout
  output.putStrLn s!"\x1eloial {value.compress}"
  output.flush

private partial def serve (options : Options) (worker? : Option Worker) : IO Unit := do
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then
    return
  let result ← EIO.toIO' do
    let request ← IO.ofExcept (Json.parse line)
    match ← IO.ofExcept (request.getObjValAs? String "command"), worker? with
    | "load", _ => load options (← IO.ofExcept (fromJson? request))
    | "check", some worker => checkFile worker (← IO.ofExcept (fromJson? request))
    | "facts", some worker => facts worker request
    | command, _ => throw <| IO.userError s!"can't do '{command}' now"
  match result with
  | .ok (worker, value) =>
    answer value
    serve options (some worker)
  | .error problem =>
    -- The state can be broken now. The driver starts a new worker.
    answer (json% { "error": $(toString problem) })

public def main (arguments : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  serve (← arguments.foldlM addOption {}) none
  return 0
