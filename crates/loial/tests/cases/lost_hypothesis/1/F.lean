opaque g : Nat → Nat
axiom g_pos (n : Nat) : 0 < g n
@[simp high] theorem g_pos2 (n : Nat) : 0 < g n := g_pos n
attribute [-simp] g_pos2
def head (n : Nat) (_ : 0 < g n) : Nat := 0
section
variable (n : Nat) (h : 0 < g n)
theorem t : head n (by simp [*]) = 0 := rfl
end
theorem use : head 5 (g_pos 5) = 0 := t 5
