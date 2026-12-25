module
set_option maxHeartbeats 1 in
theorem a (a b c : Nat) (h : a < b) (g : b < c) : a < c := by omega
