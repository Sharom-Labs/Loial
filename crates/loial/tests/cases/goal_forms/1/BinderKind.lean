opaque P : Nat → Prop
theorem t (h : ∀ (n : Nat), P n) : P 3 := by
  exact h
