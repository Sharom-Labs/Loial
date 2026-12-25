def big : Array Nat := #[1,2,3]
variable (n : Nat) (h : n < 1) (h2 : n < 2)
theorem t : big[n]'(by have : big.size = 3 := rfl; omega) = big[n]'(by have : big.size = 3 := rfl; omega) := rfl
