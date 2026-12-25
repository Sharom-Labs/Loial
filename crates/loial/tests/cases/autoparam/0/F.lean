opaque g : Nat → Nat
axiom gp (n) : 0 < g n
def hd (n : Nat) (_ : 0 < g n := by simp_all) : Nat := 0
section
variable (n : Nat) (h : 0 < g n)
theorem t : hd n = 0 := rfl
end
