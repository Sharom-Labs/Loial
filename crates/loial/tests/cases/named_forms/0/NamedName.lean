theorem foo (p : Prop) (h : p) : p := h
theorem t : 1 = 1 := by
  exact foo (1 = 1) (h := rfl)
