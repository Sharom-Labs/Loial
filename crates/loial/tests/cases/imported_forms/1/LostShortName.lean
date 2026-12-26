import LostShortNameBase
theorem t : 1 = 1 := by
  show (fun (_ : Box) => 1) (.foo 1) = 1
  exact (rfl : 1 = 1)
