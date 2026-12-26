import NamedReducibleBase
theorem t : 1 = 1 := by
  have : width = 2 := by with_reducible rfl
  exact (rfl : 1 = 1)
