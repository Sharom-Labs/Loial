theorem t : 1 = 1 :=
  let k := 2 + 3
  have : k < 7 := by
    guard_hyp k :=ₛ 5
    exact (by decide : 5 < 7)
  rfl
