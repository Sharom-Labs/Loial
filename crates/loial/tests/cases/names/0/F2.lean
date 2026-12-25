module
import M1
import M2
public section
theorem eq_12 : val% = val% := rfl
@[expose] def match_1 : Nat := val%
opaque _o : Fin (val% + 1) := 0
inductive _T where | a (h : val% = 1)
def usesT (t : _T) : _T := t
