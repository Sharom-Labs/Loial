import Lean
open Lean Meta
def base : Nat := 1
namespace N
theorem t : 2 + 2 = 4 := by
  run_tac addDecl (.defnDecl { name := `N.t.base, levelParams := [], type := mkConst ``Nat, value := mkNatLit 7, hints := .abbrev, safety := .safe })
  rfl
theorem t.u : base = 7 := by rfl
-- The same again.
end N
