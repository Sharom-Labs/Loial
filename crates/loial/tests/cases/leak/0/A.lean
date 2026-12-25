import Lean
open Lean Elab Meta
register_option my.opt : Bool := { defValue := false }
initialize registerBuiltinAttribute { name := `my_attr, descr := "d", add := fun _ _ _ => pure () }
class Mark (α : Type) where
  n : Nat
initialize registerDerivingHandler ``Inhabited fun _ => return true
initialize counter : IO.Ref Nat ← IO.mkRef 0
elab "next%" : term => do
  let n ← counter.modifyGet fun n => (n, n+1)
  return mkNatLit n
