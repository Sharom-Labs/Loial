import LostDotBase
theorem t (b : Box) : 1 = 1 := by
  show (fun (_ : 1 = 1) => 1) (b.foo 1) = 1
  exact (rfl : 1 = 1)
