module

public import Lean.Elab.Frontend
import LoialWorker.Check
import LoialWorker.Facts
import LoialWorker.Initializers
import LoialWorker.Places
import LoialWorker.Quick
import LoialWorker.Recording
import LoialWorker.Versions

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
  /-- For modules of packages, a hash of everything that each was made from. -/
  origins? : Option (Array (String × String))
  deriving FromJson

private def load (options : Options) (request : LoadRequest) : IO (Worker × Json) := do
  let setup := request.setup
  setup.dynlibs.forM Lean.loadDynlib
  setup.plugins.forM fun plugin => Lean.loadPlugin plugin.path plugin.initFn?
  let options := internal.cmdlineSnapshots.setIfNotSet options true
  let options := Elab.async.setIfNotSet options true
  let options := options.mergeBy (fun _ _ fromSetup => fromSetup) setup.options.toOptions
  -- See `shareForever`.
  let options ← unsafe Runtime.markPersistent options
  discard <| whyOtherRestrictions? options
  let settings := { options, isModule := request.isModule }
  let modules ← ReadModules.new setup.importArts
  recordsProofs.set (request.recordsProofs?.getD true)
  modules.readAhead 8
  modules.addOrigins (areOwn := false) (request.origins?.getD #[])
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

/-- Looks for axioms and `sorry` in compiled files. -/
private def axioms (worker : Worker) (request : Json) : IO (Worker × Json) := do
  let foreign ← IO.ofExcept ((request.getObjVal? "foreign").bind foreignOfJson)
  let files ← IO.ofExcept (request.getObjValAs? (Array (Array System.FilePath × Bool)) "files")
  return (worker, json% { "axioms": $(← files.mapM fun (parts, looksAtTerms) => axiomsOfFile foreign parts looksAtTerms) })

/-- Looks which declarations of packages rest on axioms or `sorry`. -/
private def axiomsOfPackages (worker : Worker) (request : Json) : IO (Worker × Json) := do
  if let .ok whole := request.getObjValAs? (Array System.FilePath) "wholeFile" then
    let foreign ← IO.ofExcept ((request.getObjVal? "foreign").bind foreignOfJson)
    return (worker, json% { "axioms": $(#[← axiomsOfWholeFile foreign whole]) })
  let files ← IO.ofExcept (request.getObjValAs? (Array (Array System.FilePath × Bool)) "files")
  return (worker, json% { "axioms": $(← files.mapM fun (parts, namesSorry) => axiomsOfPackageFile parts namesSorry) })

/-- Lists the unknown state that comes with some imports, so that somebody can review it. -/
private def listState (worker : Worker) (request : Json) : IO (Worker × Json) := do
  let imports ← IO.ofExcept (request.getObjValAs? (Array Import) "imports")
  let .inr _ ← makeState worker.settings worker.modules worker.shared imports
    | throw <| IO.userError "these imports need a new process"
  let states := (← unknownState.get).toList.toArray.flatMap fun (mod, states) => states.map fun state =>
    json% { "module": $(mod), "name": $(state.name), "print": $(state.print), "wasReviewed": $(state.wasReviewed),
      "reason": $(state.reason) }
  return (worker, json% { "unknownState": $(states) })

private structure MoreRequest where
  importArts : NameMap ImportArtifacts
  origins : Array (String × String)
  deriving FromJson

/-- Adds modules of packages that the first files didn't need. -/
private def more (worker : Worker) (request : MoreRequest) : IO (Worker × Json) := do
  worker.modules.addOrigins (areOwn := false) request.origins
  return ({ worker with modules := worker.modules.withArtifacts request.importArts }, json% {})

private def withId (id : Json) (value : Json) : Json :=
  value.mergeObj (json% { "id": $(id) })

/-- Does what a request asks for, and returns the worker for the next one. -/
private def handle (options : Options) (number : Nat) (request : Json) (command : String) :
    Option Worker → IO (Option Worker) := fun worker? => do
  let id := request.getObjValD "id"
  let run (act : IO (Worker × Json)) : IO (Option Worker) := do
    let (worker, value) ← act
    answer (withId id value)
    return some worker
  try
    match command, worker? with
    | "load", _ => run do load options (← IO.ofExcept (fromJson? request))
    | "check", some worker =>
      let request : CheckRequest ← IO.ofExcept (fromJson? request)
      let endTurns ← match request.threads? with
        | some threads => beginTurns request.setup.name threads
        | none => pure (pure ())
      let (worker, rest) ← try prepareCheck worker request catch problem =>
        endTurns
        throw problem
      discard <| IO.asTask do
        let value ← try rest catch problem => pure (json% { "error": $(toString problem) })
        endTurns
        answer (withId id value)
      return some worker
    | "quick", some worker =>
      runningRequest.set number
      run do quickCheck worker (← IO.ofExcept (fromJson? request))
    | "prepare", some worker => run do prepare worker request
    | "more", some worker => run do more worker (← IO.ofExcept (fromJson? request))
    | "rest", some worker => run do return (← worker.rest, json% {})
    | "limits", some worker =>
      -- Nobody waits for an answer.
      return some (← worker.limit (← IO.ofExcept (request.getObjValAs? Nat "keptStates"))
        (← IO.ofExcept (request.getObjValAs? Nat "openFiles")))
    | "return memory", some worker => run do
      returnMemory
      return (worker, json% {})
    | "axioms", some worker => run do axioms worker request
    | "axiomsOfPackages", some worker => run do axiomsOfPackages worker request
    | "state", some worker => run do listState worker request
    | "facts", some worker => run do facts worker (← IO.ofExcept (fromJson? request))
    | "test numbers", _ =>
      answer (withId id (json% { "numbers": $(← numbersOfModules 2000 8) }))
      return worker?
    | command, _ => throw <| IO.userError s!"can't do '{command}' now"
  catch problem =>
    -- The state can be broken now. The driver starts a new worker.
    answer (withId id (json% { "error": $(toString problem) }))
    throw problem

/--
Reads requests until the input ends. Files of a build are checked side by side: each check is a task in Lean's pool of
threads, in which their proofs also run, so the size of the pool limits everything together. This thread isn't in the
pool, so it leaves the work to it.

This thread must never wait for a task. All threads of the pool can be waiting for a place, and then only the next "busy"
line, which is read here, lets them go on. So each request is a task that begins when the one before it has ended.
`number` counts the requests.
-/
private partial def serve (options : Options) (number : Nat) (worker : Task (Except IO.Error (Option Worker))) :
    IO Unit := do
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then
    endWaiting
    -- Lean's own end of a program waits for running tasks, and some of these would wait for others that don't start anymore.
    -- Whoever closed the input wants no more answers.
    IO.Process.exit 0
  let request ← IO.ofExcept (Json.parse line)
  match ← IO.ofExcept (request.getObjValAs? String "command") with
  | "stop" =>
    lastStoppedRequest.set number
    serve options number worker
  | "busy" =>
    setBusy (← IO.ofExcept (request.getObjValAs? Nat "busy")) (← IO.ofExcept (request.getObjValAs? Nat "limit"))
    serve options number worker
  | command =>
    -- A quick check mostly waits for its commands, so it has a thread of its own.
    let prio := if command == "quick" then .dedicated else .max
    let next ← IO.mapTask (t := worker) (prio := prio) fun
      | .ok worker? => handle options (number + 1) request command worker?
      | .error _ => IO.Process.exit 1
    serve options (number + 1) next

public def main (arguments : List String) : IO UInt32 := do
  openAnswers
  answer (json% { "event": "ready" })
  initSearchPath (← findSysroot)
  serve (← arguments.foldlM addOption {}) 0 (.pure (.ok none))
  return 0
