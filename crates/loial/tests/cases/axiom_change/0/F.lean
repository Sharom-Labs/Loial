module
axiom P : Prop
axiom cheat : P
theorem t : P := by first | exact foo | exact cheat
