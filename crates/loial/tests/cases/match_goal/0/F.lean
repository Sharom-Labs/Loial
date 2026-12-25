def f (n : Nat) : Nat := match n with | 0 => 1 | _ => 2
theorem t : f 0 = 1 := by decide
theorem s : (match 0 with | 0 => 1 | _ => 2) = 1 := by rfl
