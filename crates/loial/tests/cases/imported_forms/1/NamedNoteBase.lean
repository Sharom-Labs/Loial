opaque P : Nat → Prop
theorem foo (h : ∀ n, P n) : ∀ n, P (no_index (n + 0)) := fun _ => h _
