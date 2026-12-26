structure Box where n : Nat
theorem Box.foo (b : Box) {n : Nat} : n = n := rfl
theorem t (b : Box) : 1 = 1 := by
  exact b.foo 1
