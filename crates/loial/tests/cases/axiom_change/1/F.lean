module
axiom P : Prop
axiom cheat : P
theorem foo (h : P := cheat) : P := h
theorem t : P := by first | exact foo | exact cheat
