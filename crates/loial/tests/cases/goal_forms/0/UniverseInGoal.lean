theorem t.{u} (α : Type u) (x : α) : x = x := by
  exact (rfl : @Eq (α : Type u) x x)
