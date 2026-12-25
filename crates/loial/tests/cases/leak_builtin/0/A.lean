module
public meta import Lean
public import Lean
public meta section
open Lean Elab
def three : Term.TermElab := fun _ _ => return mkNatLit 3
initialize Term.termElabAttribute.addBuiltin `num `three three
