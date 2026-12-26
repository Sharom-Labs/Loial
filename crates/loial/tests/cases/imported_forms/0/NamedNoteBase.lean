opaque P : Nat → Prop
theorem foo (h : ∀ n, P n) : ∀ n, P (n + 0) := fun _ => h _
