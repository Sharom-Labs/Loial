import LostUniversesBase
theorem t : 1 = 1 := by
  show (fun (_ : 1 = 1) => 1) (foo.{0, 1} Nat (Type)) = 1
  exact (rfl : 1 = 1)
