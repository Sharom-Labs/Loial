module
set_option debug.skipKernelTC true
def foo : Nat := 4
theorem t : foo = 4 := by decide
