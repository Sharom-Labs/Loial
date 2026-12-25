structure P : Prop where a : True
theorem P.foo (_ : P) : 1 = 1 := rfl
theorem t (h : P) : 1 = 1 := by exact h.foo
