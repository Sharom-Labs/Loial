module
axiom P : Prop
axiom base : P
theorem good : P := base
axiom evil : P
theorem t : P := by exact good
