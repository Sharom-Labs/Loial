/-- warning: unused variable `h`

Note: This linter can be disabled with `set_option linter.unusedVariables false` -/
#guard_msgs in
theorem t (p : Prop) (hp : p) : p := by
  have h := hp
  exact hp
