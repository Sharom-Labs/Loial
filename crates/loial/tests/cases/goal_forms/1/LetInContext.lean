theorem t : 1 = 1 :=
  have k := 5
  have : k < 7 := by
    exact (by decide : 5 < 7)
  rfl
