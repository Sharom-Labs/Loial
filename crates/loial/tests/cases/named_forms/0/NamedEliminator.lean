@[elab_as_elim] theorem ind {P : Nat → Prop} (n : Nat) (h : ∀ n, P n) : P n := h n
theorem t (f : Nat → Nat) (n : Nat) (h : ∀ m, m + 0 = m) : f n + 0 = f n := by
  exact ind (f n) fun m => h m
