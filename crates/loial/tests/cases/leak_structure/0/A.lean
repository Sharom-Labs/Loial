import Lean
open Lean Elab Term
structure Counter where ref : IO.Ref Nat
deriving Nonempty
initialize counter : Counter ← do return ⟨← IO.mkRef 0⟩
elab "next%" : term => do let n ← counter.ref.get; counter.ref.set (n+1); return mkNatLit n
