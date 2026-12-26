theorem t : ∀ y : Nat, y = y := by
  set_option tactic.hygienic false in intro
  exact (rfl : x = x)
