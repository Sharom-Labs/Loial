macro "myt" : tactic => `(tactic| exact rfl)
theorem t : 1 = 1 := by myt
