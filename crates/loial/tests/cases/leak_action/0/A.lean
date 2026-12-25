import Lean
open Lean Elab Term
structure Counter where
  next : Unit → BaseIO Nat
  deriving Nonempty
def newCounter : IO Counter := do
  let count ← IO.mkRef 0
  return { next := fun _ => count.modifyGet fun n => (n, n + 1) }
initialize counter : Counter ← newCounter
elab "next%" : term => do return mkNatLit (← counter.next ())
