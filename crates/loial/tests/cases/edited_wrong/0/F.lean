module
theorem good : 1 + 1 = 2 := rfl
theorem evil : 2 + 2 = 4 := rfl
theorem t : 1 + 1 = 2 := by exact good
