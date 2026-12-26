opaque P : Nat → Prop
theorem t (h : P (1 + 1)) : P (no_index (1 + 1)) := by
  guard_target =ₛ P (1 + 1)
  exact h
theorem s (l : ∀ n, P (no_index (n + 0)) ↔ True) (m : Nat) : P (Nat.succ m) := by
  simp only [l]
