module

public import Lean.Environment
public import Lean.Language.Lean
import all Lean.Environment
public meta import Lean.Elab.Term

/-!
# What differs between the versions of Lean

The worker is compiled with the version of Lean that the project uses. All differences in Lean's own functions are here, so
that the other files needn't know of them.
-/

-- Each version uses only some of the arguments.
set_option linter.unusedVariables false

namespace Loial
open Lean

/-- `from_lean 36 then a else b` is `a` from Lean 4.36 on, and `b` before. The other one is only parsed. -/
syntax (name := fromVersion) "from_lean " num " then " term " else " term : term

@[term_elab fromVersion]
public meta def elabFromVersion : Elab.Term.TermElab := fun stx type? => do
  let isNew := version.minor ≥ stx[1].toNat
  Elab.Term.elabTerm (if isNew then stx[3] else stx[5]) type?

/-- Sets the whole state of an extension when a file starts, where no change has to be noted. -/
public def startExtension {σ : Type} (extension : EnvExtension σ) (env : Environment) (state : σ) : Environment :=
  from_lean 36 then extension.setState (asyncMode := .sync) (log := .unlogged) env state
  else extension.setState (asyncMode := .sync) env state

/-- Makes place for what Lean counts for each extension, for those that were registered since `base` was made. -/
public def withCounters (base new : Kernel.Environment) : IO Kernel.Environment :=
  from_lean 36 then do
    let extGens ← EnvExtension.ensureGensArraySize base.extGens
    return { new with extGens }
  else return new

/-- Entries that linters add to the compiled file once all commands are done. `final` is the state after the last one. -/
public def lateLintEntries (snapshot : Language.Lean.InitialSnapshot) (final : Elab.Command.State) :=
  from_lean 36 then
    Language.Lean.foldCmdSnaps? snapshot #[] (· ++ ·.elabSnap.resultSnap.get.codeQualityEntryTasks) |>.getD #[]
  else final.codeQualityEntryTasks

end Loial
