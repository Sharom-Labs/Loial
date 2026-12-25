class V where v : Nat
instance i : V := ⟨1⟩
instance j : V := ⟨2⟩
theorem t : V.v = 1 := by decide
section
theorem s (h : V.v = 1) : V.v = 1 := by exact h
end
