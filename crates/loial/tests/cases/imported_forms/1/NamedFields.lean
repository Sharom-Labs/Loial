import NamedFieldsBase
theorem t : 1 = 1 := by
  have h : ({ a := 1, b := 2 } : Two) = ⟨1, 2⟩ := rfl
  exact (rfl : 1 = 1)
