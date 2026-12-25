def a := 1
theorem foo : a = 1 := by decide
@[simp] theorem a_eq : a = 1 := by first | exact foo | rfl
example : a = 1 := by dsimp only [a_eq]
