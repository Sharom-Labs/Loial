theorem t : have k := 5; k < 7 := by
  simp -zetaHave only
  exact (by decide : 5 < 7)
