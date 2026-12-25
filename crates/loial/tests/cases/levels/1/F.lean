theorem t.{v} (α : Type v) (x : α) : x = x := by rfl
instance (priority := high) : Add Nat := ⟨fun a _ => a + 1⟩
theorem s (n : Nat) : n + 0 = n := by simp
