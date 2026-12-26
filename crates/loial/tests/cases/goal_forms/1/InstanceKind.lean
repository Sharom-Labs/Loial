opaque P : Nat → Prop
theorem t (h : ∀ {_ : Inhabited Nat}, P 3) : P 3 := by
  exact h
