def f {p : Prop} (_ : p) : Nat := 0
section
variable (n : Nat) (h : n = n + 0)
theorem before : f (p := n = n + 0) (by first | exact foo n | exact h) = 0 := rfl
theorem foo (n : Nat) : n = n + 0 := rfl
theorem after : f (p := n = n + 0) (by first | exact foo n | exact h) = 0 := rfl
end
