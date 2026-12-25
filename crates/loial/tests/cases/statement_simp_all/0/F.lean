opaque g : Nat → Nat
axiom g_pos (n : Nat) : 0 < g n

def head (n : Nat) (_ : 0 < g n) : Nat := 0
section
variable (n : Nat) (h : 0 < g n)
theorem t : head n (by simp_all) = 0 := rfl
end
