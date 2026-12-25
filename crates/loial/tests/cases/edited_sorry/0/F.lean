module
theorem mysorry.{u} (α : Sort u) (a : α) (_ : Bool) : a = a := rfl
theorem t : 1 = 1 := by exact mysorry Nat 1 false
