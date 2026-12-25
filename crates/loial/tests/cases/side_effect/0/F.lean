module
public meta import Lean
public import Lean
@[expose] public section
class Val where
  v : Nat
@[instance_reducible] def one : Val := ⟨1⟩
@[instance_reducible] def two : Val := ⟨2⟩
attribute [instance] two
def c : {n : Nat // n = 0} := ⟨0, by
  run_tac Lean.Meta.addInstance ``one .global 2000
  rfl⟩
def x : Nat := Val.v
