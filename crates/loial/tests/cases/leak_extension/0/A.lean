import Lean
open Lean Elab Term
unsafe def rI : IO.Ref Nat := unsafeCast ()
@[implemented_by rI] opaque rJ : IO.Ref Nat
instance : Inhabited (IO.Ref Nat) := ⟨rJ⟩
initialize ext : PersistentEnvExtension Nat Nat (IO.Ref Nat) ← registerPersistentEnvExtension { mkInitial := IO.mkRef 0, addImportedFn := fun _ => IO.mkRef 0, addEntryFn := fun s _ => s, exportEntriesFn := fun _ => #[] }
elab "next%" : term => do let r := ext.getState (← getEnv); let n ← r.get; r.set (n+1); return mkNatLit n
