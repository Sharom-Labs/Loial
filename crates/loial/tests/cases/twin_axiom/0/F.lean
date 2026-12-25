module
public section
axiom P : Prop
axiom cheat : P
axiom good : P
theorem before : P := by first | exact foo | exact cheat
theorem foo : P := good
theorem after : P := by first | exact foo | exact cheat
