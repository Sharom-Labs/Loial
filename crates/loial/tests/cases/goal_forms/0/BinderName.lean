theorem t : ∀ x : Nat, x = x := by
  set_option tactic.hygienic false in intro
  exact (rfl : x = x)
