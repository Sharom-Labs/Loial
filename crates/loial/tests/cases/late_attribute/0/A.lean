import Lean
open Lean Elab
initialize registerBuiltinAttribute { name := `my_attr, descr := "d", add := fun _ _ _ => pure () }
