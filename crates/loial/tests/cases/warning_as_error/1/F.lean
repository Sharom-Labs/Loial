module
@[deprecated "x" (since := "2026-01-01")] theorem old : 1 = 1 := rfl
set_option warningAsError true in
theorem t : 1 = 1 := by exact old
