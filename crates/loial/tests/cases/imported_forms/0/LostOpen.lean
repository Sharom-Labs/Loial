import LostOpenBase
theorem t : 1 = 1 := by
  open Box in
  show (fun (_ : 1 = 1) => 1) (foo 1) = 1
  exact (rfl : 1 = 1)
