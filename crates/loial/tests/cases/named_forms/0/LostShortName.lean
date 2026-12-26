inductive Box where | box
def Box.foo (n : Nat) : Box := .box
theorem t : 1 = 1 := by
  show (fun (_ : Box) => 1) (.foo 1) = 1
  exact (rfl : 1 = 1)
