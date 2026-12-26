def width : Nat := 1 + 1
theorem t : width = 2 := by
  unfold width
  guard_target =ₛ 1 + 1 = 2
  exact (rfl : 2 = 2)
