opaque P : Nat → Prop
macro "hyp%" : term => `(∀ {n : Nat}, P n)
