module
public section
variable (h : 1 = 1)
def before : {n : Nat // 1 = 1} := ⟨0, by first | exact foo | exact h⟩
theorem foo : 1 = 1 := rfl
def after : {n : Nat // 1 = 1} := ⟨0, by first | exact foo | exact h⟩
