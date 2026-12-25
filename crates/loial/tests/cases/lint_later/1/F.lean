theorem t (p : Prop) (hp : p) : p := by
  have h := hp
  exact hp
