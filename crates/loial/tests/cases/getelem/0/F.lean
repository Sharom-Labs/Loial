variable (a : Array Nat) (n : Nat) (h : n < a.size)
theorem t : a[n]'(by simp [*]) = a[n]'(by simp [*]) := rfl
