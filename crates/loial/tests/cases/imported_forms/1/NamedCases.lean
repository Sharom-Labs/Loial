import NamedCasesBase
theorem t (h : Way) : 1 = 1 := by
  cases h with
  | left => exact (rfl : 1 = 1)
