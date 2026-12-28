module

public import LoialWorker.Imports
import all LoialWorker.Imports
import all LoialWorker.Versions
import all Lean.Environment
import all Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# `#print axioms` for files that hide their proofs

Files with `module` don't show the proofs of what they import. From Lean 4.38 on, `#print axioms` therefore starts another
process, which imports the same with all proofs, and keeps the answers for the rest of its own process, by the names of the
imports. A worker stays while imports change, and it has read all of these files, so it looks itself.
-/

namespace Loial
open Lean Elab Command

/-- What the files that were started last import from. -/
private initialize modulesOfFiles : IO.Ref (NameMap ReadModules) ← IO.mkRef {}

public def noteModules (file : Name) (modules : ReadModules) : BaseIO Unit :=
  modulesOfFiles.modify (·.insert file modules)

/-- The constants of a file's imports, with everything in them. -/
private def importWithProofs (env : Environment) : IO Environment := do
  let some modules := (← modulesOfFiles.get).find? env.mainModule | throw <| IO.userError "the modules aren't known"
  let resolved ← resolveImports modules .private env.header.imports
  importConstants (isPermanent := false) .private resolved env.header.imports {} 0

/-- Prints the same as Lean. -/
private def elabPrintAxioms : CommandElab :=
  from_lean 38 then fun stx => do
    let `(#print%$tk axioms $id) := stx | throwUnsupportedSyntax
    withRef tk do
      for name in ← liftCoreM <| realizeGlobalConstWithInfos id do
        let { axioms, unresolved } ← collectAxiomsCore name
        let mut all := axioms.foldl (init := ({} : NameSet)) (·.insert ·)
        unless unresolved.isEmpty do
          let whole ← importWithProofs (← getEnv)
          let others := CollectAxioms.runM whole do unresolved.mapM CollectAxioms.collectAndGet
          all := others.foldl (init := all) fun all other => other.axioms.foldl (init := all) (·.insert ·)
        if all.isEmpty then
          logInfo m!"'{name}' does not depend on any axioms"
        else
          logInfo m!"'{name}' depends on axioms: {all.toArray.qsort Name.lt |>.map MessageData.ofConstName |>.toList}"
  else fun _ => throwUnsupportedSyntax

initialize
  from_lean 38 then commandElabAttribute.addBuiltin ``Parser.Command.printAxioms `Loial.elabPrintAxioms elabPrintAxioms
  else pure ()

end Loial
