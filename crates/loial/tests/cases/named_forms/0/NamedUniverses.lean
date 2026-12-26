theorem foo.{u, v} (α : Type u) (β : Type v) : 1 = 1 := rfl
theorem t : 1 = 1 := by
  exact foo.{0, 1} Nat (Type)
