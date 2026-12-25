macro "myt" : tactic => `(tactic| exact nothing)
theorem t : 1 = 1 := by myt
