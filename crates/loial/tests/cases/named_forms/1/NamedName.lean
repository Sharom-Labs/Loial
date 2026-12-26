theorem foo (p : Prop) (g : p) : p := g
theorem t : 1 = 1 := by
  exact foo (1 = 1) (h := rfl)
