module

public import Init.System.IO
public import Init.System.Promise
public import Lean.Data.NameMap.Basic

/-!
# Waiting for a place

Lean's pool has as many threads as Loial may use cores. When a thread in it waits for a task, Lean lets another one run, and
when the wait ends, both go on. So for the length of a proof, there can be more busy threads than cores. The driver counts
them, and tells how many are too many. That many threads wait here, before they begin with the next piece of a proof.

When the others wait for one of these, they aren't busy, and the driver sees that there is a place again. For that, its lines
have to be read while every thread of the pool waits. The thread that reads them never waits for a task (see `serve`). If
nothing comes from the driver nevertheless, the threads go on after `longestWait`. Too many busy threads are only a
nuisance, but a check that never ends is a fault.

# Files take turns

Lean makes a task of each proof as soon as it has read the statement, and the pool takes the oldest task first. So a file with
a hundred long proofs would fill the queue, and a short file that many others import would wait for all of them. That is
why a file reads its next declaration only when few of its proofs are unfinished. The thread that waits for this waits for a
task, so Lean gives its place to another one.
-/

namespace Loial
open Lean

/-- How many threads should wait here, and how many do. -/
private initialize waiting : IO.Ref (Nat × Nat) ← IO.mkRef (0, 0)

/-- When the driver has last said something. -/
private initialize lastLine : IO.Ref Nat ← IO.mkRef 0

/-- Takes what the driver has counted. Threads that wait here aren't busy. -/
public def setBusy (busy limit : Nat) : BaseIO Unit := do
  lastLine.set (← IO.monoMsNow)
  waiting.modify fun (_, now) => (now + busy - limit, now)

/-- Lets all threads go on. -/
public def endWaiting : BaseIO Unit :=
  waiting.modify fun (_, now) => (0, now)

/-- In milliseconds. -/
private def longestWait : Nat := 20000

private partial def waitForPlace (start : Nat) : BaseIO Unit := do
  IO.sleep 2
  if (← IO.monoMsNow) ≥ max start (← lastLine.get) + longestWait then
    waiting.modify fun (_, now) => (0, now)
  let hasPlace ← waiting.modifyGet fun (wanted, now) =>
    if wanted < now then (true, (wanted, now - 1)) else (false, (wanted, now))
  unless hasPlace do
    waitForPlace start

/-- Waits if too many threads are busy. -/
public def takePlace : BaseIO Unit := do
  let hasToWait ← waiting.modifyGet fun (wanted, now) =>
    if now < wanted then (true, (wanted, now + 1)) else (false, (wanted, now))
  if hasToWait then
    waitForPlace (← IO.monoMsNow)

private structure FileInTurn where
  /-- How many the pool has. -/
  threads : Nat
  /-- When the check began, to tell it apart from an earlier one of the same file. -/
  start : Nat
  /-- The proofs that the kernel hasn't checked, in their order, and whether each is ready for that. -/
  proofs : Array (Nat × Bool) := #[]
  /-- The number of the next proof. -/
  next : Nat := 0
  /-- Resolved when the file may look again. -/
  change? : Option (IO.Promise Unit) := none

/-- How many threads the file can use now. The kernel checks its proofs one after the other. -/
private def FileInTurn.tasks (file : FileInTurn) : Nat :=
  file.proofs.countP (!·.2) + if file.proofs[0]?.any (·.2) then 1 else 0

/-- The files that are being checked while others wait. -/
private initialize filesInTurn : IO.Ref (NameMap FileInTurn) ← IO.mkRef {}

private def changeFiles (change : NameMap FileInTurn → NameMap FileInTurn) : BaseIO Unit := do
  let waiting ← filesInTurn.modifyGet fun files =>
    let files := change files
    (files.foldl (fun all _ file => all ++ file.change?.toArray) #[], files.foldl (init := {}) fun files name file =>
      files.insert name { file with change? := none })
  waiting.forM (·.resolve ())

/-- In milliseconds. The next file usually comes sooner, and it would find the threads taken. -/
private def reservedFor : UInt32 := 20

/-- Lets a file take turns with others until the returned action runs. -/
public def beginTurns (file : Name) (threads : Nat) : BaseIO (BaseIO Unit) := do
  let start ← IO.monoNanosNow
  changeFiles (·.insert file { threads, start })
  return discard <| BaseIO.asTask (prio := .dedicated) do
    IO.sleep reservedFor
    changeFiles fun files => if (files.find? file).any (·.start == start) then files.erase file else files

/--
How many tasks one file can have. All files together can use every thread, and each file has at least one. The thread that
reads the statements isn't counted, since it either waits or has work itself.
-/
private def tasksAtOnce (threads files : Nat) : Nat :=
  max 1 (threads + 1 - files)

/-- Waits until the file may begin with another declaration. Files that take no turns never wait. -/
public partial def takeTurn (file : Name) : BaseIO Unit := do
  let change ← IO.Promise.new
  let hasToWait ← filesInTurn.modifyGet fun files =>
    match files.find? file with
    | some state =>
      if state.tasks < tasksAtOnce state.threads files.size then (false, files)
      else (true, files.insert file { state with change? := some change })
    | none => (false, files)
  if hasToWait then
    IO.wait change.result!
    takeTurn file

/-- Notes a proof, and its check by the kernel, until their tasks end. -/
public def noteProof (file : Name) (proof : Task α) (check : Task β) : BaseIO Unit := do
  let change (changed : Array (Nat × Bool) → Array (Nat × Bool)) := changeFiles fun files =>
    (files.find? file).elim files fun state => files.insert file { state with proofs := changed state.proofs }
  let number? ← filesInTurn.modifyGet fun files =>
    match files.find? file with
    | some state => (some state.next, files.insert file { state with
        next := state.next + 1, proofs := state.proofs.push (state.next, false) })
    | none => (none, files)
  let some number := number? | return
  BaseIO.chainTask (sync := true) proof fun _ => change (·.map fun (other, isDone) => (other, isDone || other == number))
  BaseIO.chainTask (sync := true) check fun _ => change (·.filter (·.1 != number))

end Loial
