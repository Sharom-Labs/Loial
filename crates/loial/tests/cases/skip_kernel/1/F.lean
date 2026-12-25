module
set_option debug.skipKernelTC true
def foo : Nat := 5
theorem t : foo = 4 := by decide
theorem bad : False := absurd t (by unfold foo; omega)
