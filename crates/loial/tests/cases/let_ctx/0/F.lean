theorem t : 1 = 1 := by
  exact (fun (k : Nat) => (rfl : 1 = 1)) 0
theorem s : let k := 1; k = 1 := by intro k; rfl
theorem r : (let k := 1; k) = 1 := by decide
