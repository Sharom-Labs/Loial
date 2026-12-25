module

public import Lean.Elab.Command
public import LoialWorker.Fingerprint
import all Lean.DeclarationRange
import Lean.Elab.Declaration
import Lean.Elab.DeclarationRange
import Lean.Elab.Term

/-!
# Reusing the proofs of theorems that haven't changed

An earlier version of a file already contains its finished proofs. If a theorem's text is the same, and its statement
still means the same, its proof is taken from there and only checked by the kernel, instead of searching again.

This happens only if nothing that the proof names has changed. The proof is then the one that this text gave when it
was elaborated before. Whether the search would still succeed today isn't tested, so the answer says which proofs
were reused.
-/

namespace Loial
open Lean Elab

/-- An earlier version of the current file, with the text that it was made from. -/
public structure Earlier where
  private constants : Std.HashMap Name ConstantInfo
  /-- The text of each declaration, from its name to its end. -/
  private texts : Std.HashMap Name String
  private allTexts : Std.HashSet String
  /-- Declarations of other files that say something else than at that time. -/
  private changed : NameSet

private def Earlier.new (text : String) (constants : Std.HashMap Name ConstantInfo)
    (ranges : Array (Name × DeclarationRanges)) (changed : NameSet) : Earlier := Id.run do
  let fileMap := text.toFileMap
  let mut texts := {}
  for (declaration, range) in ranges do
    let first := fileMap.ofPosition range.selectionRange.pos
    let last := fileMap.ofPosition range.range.endPos
    texts := texts.insert declaration (String.Pos.Raw.extract text first last)
  let allTexts := texts.fold (init := {}) fun all _ text => all.insert text
  return { constants, texts, allTexts, changed }

public def Earlier.ofCompiled (text : String) (data : ModuleData) (changed : NameSet) : Earlier :=
  let constants := data.constants.foldl (init := {}) fun map info => map.insert info.name info
  let ranges := data.entries.flatMap fun (name, entries) =>
    if name == ``declRangeExt then unsafe unsafeCast entries else #[]
  .new text constants ranges changed

/-- From a check that is finished. Proofs with errors contain `sorry`, and those aren't reused. -/
public def Earlier.ofEnvironment (text : String) (env : Environment) : Earlier :=
  let env := env.setExporting false
  let constants := env.checked.get.constants.foldStage2 (fun map name info => map.insert name info) {}
  let ranges := (declRangeExt.getState (asyncMode := .sync) env).toList.toArray
  .new text constants ranges {}

/-- Versions of the current file, with the best one first. -/
public initialize earlierVersions : IO.Ref (Array Earlier) ← IO.mkRef #[]

/-- Theorems whose proofs were reused in the current check. -/
public initialize reusedProofs : IO.Ref (Array Name) ← IO.mkRef #[]

private def replayKind : Name := `Loial.reusableProof

/-- Replaces what Lean had added on the way (`foo._proof_1`) by its content, since it isn't there now. -/
private partial def Earlier.expand (earlier : Earlier) (proof : Expr) : Expr :=
  let isMadeUp name := hasMadeUpName name && earlier.constants.contains name
  if !proof.getUsedConstants.any isMadeUp then
    proof
  else
    let expanded := proof.replace fun
      | .const name levels => do
        guard (isMadeUp name)
        let info ← earlier.constants[name]?
        return (← info.value? (allowOpaque := true)).instantiateLevelParams info.levelParams levels
      | _ => none
    if expanded == proof then proof else earlier.expand expanded

/-- Whether everything that the proof names still says the same. -/
private def Earlier.stillHolds (earlier : Earlier) (env : Environment) (proof : Expr) : Bool :=
  !proof.hasSorry && proof.getUsedConstants.all fun name =>
    !earlier.changed.contains name && match env.findAsync? name, earlier.constants[name]? with
      | none, _ => false
      -- From another file.
      | some _, none => true
      | some now, some before =>
        now.sig.get.type == before.type && match before with
          | .defnInfo before => now.toConstantInfo.value? == some before.value
          | .thmInfo _ | .axiomInfo _ => true
          | _ => now.toConstantInfo.numLevelParams == before.numLevelParams

private def proofIn (earlier : Earlier) (text : String) (expected : Expr) : TermElabM (Option Expr) := do
  let some name ← Term.getDeclName? | return none
  let some (.thmInfo info) := earlier.constants[name]? | return none
  if earlier.texts[name]? != some text then
    return none
  let mut locals := #[]
  for declaration in ← getLCtx do
    if !declaration.isAuxDecl then
      if declaration.isLet then
        return none
      locals := locals.push declaration.toExpr
  let statement ← instantiateMVars (← Meta.mkForallFVars locals (← instantiateMVars expected))
  if statement.hasMVar || statement != info.type then
    return none
  let proof := earlier.expand info.value
  if !earlier.stillHolds (← getEnv) proof then
    return none
  reusedProofs.modify (·.push name)
  return some (proof.beta locals)

private def elabReusable : Term.TermElab := fun stx expected? => do
  if let some expected := expected? then
    for earlier in ← earlierVersions.get do
      if let some proof ← proofIn earlier stx[0].getAtomVal expected then
        return proof
  Term.elabTerm stx[1] expected?

/-- Marks the proof of a plain theorem, so that `elabReusable` sees it with its goal. -/
private def elabTheorem : Command.CommandElab := fun stx => do
  let earlier ← earlierVersions.get
  let decl := stx[1]
  unless decl.isOfKind ``Parser.Command.theorem && decl[3].isOfKind ``Parser.Command.declValSimple do
    throwUnsupportedSyntax
  let value := decl[3]
  -- `termination_by`, `decreasing_by`, or `where`.
  unless value[2].getArgs.all (·.isNone) && value[3].isNone do
    throwUnsupportedSyntax
  let some first := decl[1].getPos? | throwUnsupportedSyntax
  let some last := stx.getTailPos? | throwUnsupportedSyntax
  let text := String.Pos.Raw.extract (← getFileMap).source first last
  -- Without the same text there is nothing to reuse, and Lean's own way can continue a changed proof in its middle.
  unless earlier.any (·.allTexts.contains text) do
    throwUnsupportedSyntax
  let marked := mkNode replayKind #[mkAtom text, value[1]]
  Command.elabDeclaration (stx.setArg 1 (decl.setArg 3 (value.setArg 1 marked)))

initialize
  Term.termElabAttribute.addBuiltin replayKind `Loial.elabReusable elabReusable
  Command.commandElabAttribute.addBuiltin ``Parser.Command.declaration `Loial.elabTheorem elabTheorem

end Loial
