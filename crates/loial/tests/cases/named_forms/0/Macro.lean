opaque P : Nat → Prop
macro "hyp%" : term => `(∀ (n : Nat), P n)
theorem t (h : hyp%) : P 3 := by
  exact h 3
