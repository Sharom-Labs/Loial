theorem t (a b : Nat) (h : b = 1) : b = 1 := by
  have : ‹Nat› = 1 := h
  exact h
