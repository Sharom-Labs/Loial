theorem t.{v} (α : Type v) (x : α) : x = x := by
  exact (rfl : @Eq (α : Type u) x x)
