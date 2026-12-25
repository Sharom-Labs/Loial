opaque g : Nat → Nat
axiom g_pos (n : Nat) : 0 < g n
@[simp high, grind .] theorem g_pos2 (n : Nat) : 0 < g n := g_pos n
def head (n : Nat) (_ : 0 < g n) : Nat := 0
section
variable (n : Nat) (h : 0 < g n)
theorem t : head n (by first | (simp; done) | exact h) = 0 := rfl
end
