module

public import Init.System.IO

/-!
# Waiting for a place

Lean's pool has as many threads as Loial may use cores. When a thread in it waits for a task, Lean lets another one run, and
when the wait ends, both go on. So for the length of a proof, there can be more busy threads than cores. The driver counts
them, and tells how many are too many. That many threads wait here, before they begin with the next piece of a proof.

Nothing can wait forever: only busy threads count, so when the others wait for one of these, there is a place again.
-/

namespace Loial

/-- How many threads should wait here, and how many do. -/
private initialize waiting : IO.Ref (Nat × Nat) ← IO.mkRef (0, 0)

/-- Takes what the driver has counted. Threads that wait here aren't busy. -/
public def setBusy (busy limit : Nat) : BaseIO Unit :=
  waiting.modify fun (_, now) => (now + busy - limit, now)

/-- Lets all threads go on. -/
public def endWaiting : BaseIO Unit :=
  waiting.modify fun (_, now) => (0, now)

private partial def waitForPlace : BaseIO Unit := do
  IO.sleep 2
  let hasPlace ← waiting.modifyGet fun (wanted, now) =>
    if wanted < now then (true, (wanted, now - 1)) else (false, (wanted, now))
  unless hasPlace do
    waitForPlace

/-- Waits if too many threads are busy. -/
public def takePlace : BaseIO Unit := do
  let hasToWait ← waiting.modifyGet fun (wanted, now) =>
    if now < wanted then (true, (wanted, now + 1)) else (false, (wanted, now))
  if hasToWait then
    waitForPlace

end Loial
