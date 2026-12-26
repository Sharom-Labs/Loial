import NamedNoteBase
theorem t (h : ∀ n, P n) : 1 = 1 := by
  exact (by have g := foo h; guard_hyp g :ₛ ∀ n, P (n + 0); rfl)
