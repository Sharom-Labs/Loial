theorem t (x : Nat) : 1 = 1 := by
  exact (fun (_ : Nat) => rfl) x
