import Lean
open Lean Elab
initialize registerBuiltinAttribute { name := `my_attr, descr := "d", add := fun _ _ _ => pure () }
initialize ext : PersistentEnvExtension Nat Nat Nat ← registerPersistentEnvExtension {
  mkInitial := pure 0, addImportedFn := fun _ => pure 42, addEntryFn := fun s _ => s, exportEntriesFn := fun _ => #[] }
elab "ext%" : term => return mkNatLit (ext.getState (← getEnv))
