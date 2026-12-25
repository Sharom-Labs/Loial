module

public import Lean.Elab.Frontend
import LoialWorker.Check
import LoialWorker.Facts
import LoialWorker.Quick
import LoialWorker.Recording

/-!
# The worker: requests on standard input, answers on a pipe

One JSON object per line. Answers go to a pipe that only this process has. On its standard output is what code in the
files prints.
-/

open Lean Loial

private structure LoadRequest where
  setup : ModuleSetup
  isModule : Bool
  /-- The imports of the files that will be checked, or of some of them. -/
  files : Array (Array Import)
  /-- Whether finished proofs are recorded, and not only what searches found. -/
  recordsProofs? : Option Bool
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
  let setup := request.setup
  setup.dynlibs.forM Lean.loadDynlib
  setup.plugins.forM fun plugin => Lean.loadPlugin plugin.path plugin.initFn?
  let options := internal.cmdlineSnapshots.setIfNotSet options true
  let options := Elab.async.setIfNotSet options true
  let options := options.mergeBy (fun _ _ fromSetup => fromSetup) setup.options.toOptions
  let settings := { options, isModule := request.isModule }
  let modules ← ReadModules.new setup.importArts
  recordsProofs.set (request.recordsProofs?.getD true)
  return ({ settings, modules, shared := #[] }, json% {
    "leanVersion": $(Lean.versionString), "processes": $(← shareOut settings modules request.files) })

/-- Makes states that many of the given files can start from. Files that were checked before don't need theirs anymore. -/
private def prepare (worker : Worker) (request : Json) : IO (Worker × Json) := do
  let files ← IO.ofExcept (request.getObjValAs? (Array (Array Import)) "files")
  let shared ← sharedStates worker.settings worker.modules files
  return ({ worker with shared, kept := #[] }, json% { "sharedStates": $(shared.map (·.keys.size)) })

/-- Reads compiled files of one module, as different builds have written them. -/
private def facts (worker : Worker) (request : Json) : IO (Worker × Json) := do
  let imports ← IO.ofExcept (request.getObjValAs? (Array Import) "imports")
  let oleans ← IO.ofExcept (request.getObjValAs? (Array System.FilePath) "oleans")
  let .inr (state, _) ← makeState worker.settings worker.modules worker.shared imports
    | throw <| IO.userError "these imports need a new process"
  return (worker, json% { "facts": $(← oleans.mapM (factsOfFile state.env)) })

private def withId (id : Json) (value : Json) : Json :=
  value.mergeObj (json% { "id": $(id) })

/--
Reads requests until the input ends. Files of a build are checked side by side: each check is a task in Lean's pool of
threads, in which their proofs also run, so the size of the pool limits everything together. This thread isn't in the
pool, so it leaves the work to it.

A quick check can be stopped while it runs, so it goes on beside this thread, and only the next request waits for it.
-/
private partial def serve (options : Options) (worker : Task (Except IO.Error (Option Worker))) : IO Unit := do
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then
    return
  let request ← IO.ofExcept (Json.parse line)
  let id := request.getObjValD "id"
  let command ← IO.ofExcept (request.getObjValAs? String "command")
  if command == "stop" then
    stopRequested.set true
    return ← serve options worker
  let worker? ← IO.ofExcept (← IO.wait worker)
  let run (prio : Task.Priority) (act : IO (Worker × Json)) : IO (Task (Except IO.Error (Option Worker))) :=
    IO.asTask (prio := prio) do
      try
        let (worker, value) ← act
        answer (withId id value)
        return some worker
      catch problem =>
        -- The state can be broken now. The driver starts a new worker.
        answer (withId id (json% { "error": $(toString problem) }))
        throw problem
  let next ← match command, worker? with
    | "load", _ => run .max do load options (← IO.ofExcept (fromJson? request))
    | "check", some worker =>
      let preparation ← IO.asTask (prio := .max) do prepareCheck worker (← IO.ofExcept (fromJson? request))
      match ← IO.wait preparation with
      | .error problem => run .max (throw problem)
      | .ok (worker, rest) =>
        discard <| IO.asTask do
          let value ← try rest catch problem => pure (json% { "error": $(toString problem) })
          answer (withId id value)
        pure (.pure (.ok (some worker)))
    | "quick", some worker =>
      stopRequested.set false
      -- It mostly waits for its commands, so it has a thread of its own.
      run .dedicated do quickCheck worker (← IO.ofExcept (fromJson? request))
    | "prepare", some worker => run .max do prepare worker request
    | "facts", some worker => run .max do facts worker (← IO.ofExcept (fromJson? request))
    | command, _ => run .max (throw <| IO.userError s!"can't do '{command}' now")
  serve options next

public def main (arguments : List String) : IO UInt32 := do
  openAnswers
  answer (json% { "event": "ready" })
  initSearchPath (← findSysroot)
  serve (← arguments.foldlM addOption {}) (.pure (.ok none))
  return 0
