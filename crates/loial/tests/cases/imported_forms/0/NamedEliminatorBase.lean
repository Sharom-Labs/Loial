@[elab_as_elim] theorem ind {P : Nat → Prop} (n : Nat) (h : ∀ n, P n) : P n := h n
