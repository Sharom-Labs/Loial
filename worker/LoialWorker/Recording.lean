module

public import Lean.Elab.Tactic.Basic
public import LoialWorker.Fingerprint
import LoialWorker.ProofText
import Lean.ExtraModUses
import all Lean.ExtraModUses
import Lean.Elab.Tactic.BuiltinTactic

/-!
# Recording and replaying `by` blocks

A block that proves its goal completely is recorded as its finished proof. This works for every tactic, also for those
that can't say what they found. The recording is tied to the statement (with everything in the context) and to the
block's text, not to its place in the file.

A replayed proof is an ordinary proof: the kernel checks it with the rest of the theorem.

Not recorded: goals that aren't propositions, goals with metavariables or `let` variables, blocks that leave
something open, and proofs that need a definition that was added inside the block.
-/

namespace Loial
open Lean Meta Elab Tactic

public structure Recording where
  public declaration : String
  public goal : String
  public tactic : String
  public text : String
  public microseconds : Nat
  deriving ToJson, FromJson

/-- One block of the current file: the number of the replayed recording, or a new one. -/
public structure Block where
  public position : String.Pos.Raw
  public content : Nat ⊕ Recording

public structure Session where
  /-- The recordings from the request, by goal and tactic, with their numbers. -/
  private known : Std.HashMap (String × String) (List (Nat × Recording))
  public blocks : Array Block := #[]
  public failedReplays : Nat := 0

public def Session.new (recordings : Array Recording) : Session :=
  let known := (recordings.mapIdx fun number recording => (number, recording)).foldr (init := {})
    fun (number, recording) known => known.alter (recording.goal, recording.tactic) fun others =>
      some ((number, recording) :: others.getD [])
  { known }

/-- `none` while nothing is recorded. The proofs of one file run in parallel, so changes must be single steps. -/
public initialize session : IO.Ref (Option Session) ← IO.mkRef none

/-- Set while the outermost block runs, because its proof contains those of the blocks inside. -/
private def insideBlock : Name := `loial.insideBlock

/-- The recorded form of a module use, in the first line of a recording's text. -/
private structure ModuleUse where
  module : Name
  isExported : Bool
  isMeta : Bool
  deriving ToJson, FromJson

private def usedModules (env : Environment) : PHashSet ExtraModUse :=
  extraModUses.getState (asyncMode := .local) env

/-- The goal as a closed statement, with the variables that it binds. -/
private def closedStatement (goal : MVarId) : MetaM (Option (Expr × Array Expr)) := do
  let target ← instantiateMVars (← goal.getType)
  if target.hasExprMVar || !(← isProp target) then
    return none
  let mut locals := #[]
  for declaration in ← getLCtx do
    -- The theorem's own name, for recursive proofs. If the proof needs it, it can't be closed below.
    if declaration.isAuxDecl then
      continue
    if declaration.isLet then
      return none
    locals := locals.push declaration.toExpr
  let statement ← instantiateMVars (← mkForallFVars locals target)
  if statement.hasMVar || statement.hasFVar then
    return none
  return some (statement, locals)

/-- Replaces theorems that were added inside the block by their proofs. Fails if anything else was added. -/
private partial def withoutNewConstants (before : Environment) (proof : Expr) : MetaM (Option Expr) := do
  let isNew name := !before.contains name
  if !(proof.getUsedConstants.any isNew) then
    return some proof
  let after ← getEnv
  if proof.getUsedConstants.any fun name => isNew name && !(after.find? name matches some (.thmInfo _)) then
    return none
  let expanded := proof.replace fun
    | .const name levels =>
      match (if isNew name then after.find? name else none) with
      | some (.thmInfo info) => some (info.value.instantiateLevelParams info.levelParams levels)
      | _ => none
    | _ => none
  withoutNewConstants before expanded

private def replay (goal : MVarId) (locals : Array Expr) (recording : Recording) : TacticM Bool := do
  let [uses, proof] := recording.text.splitOn "\n" | return false
  let .ok uses := Json.parse uses >>= fromJson? (α := Array ModuleUse) | return false
  let .ok proof := proofOfText proof | return false
  let env ← getEnv
  if !(proof.getUsedConstants.all (env.contains ·)) || uses.any (env.getModuleIdx? ·.module |>.isNone) then
    return false
  goal.assign (mkAppN proof locals).headBeta
  for use in uses do
    modifyEnv (extraModUses.addEntry · { use with })
  return true

/-- The text of a recording, or why there is none. -/
private def record (goal : MVarId) (locals : Array Expr) (before : Environment) : TacticM (Except String String) := do
  let proof ← instantiateMVars (.mvar goal)
  if proof.hasExprMVar || proof.hasSyntheticSorry || proof.hasSorry then
    return .error "the proof isn't complete"
  let some proof ← withoutNewConstants before proof | return .error "the block adds definitions"
  let proof ← instantiateMVars (← mkLambdaFVars locals proof)
  if proof.hasFVar then
    return .error "the proof isn't closed"
  let old := usedModules before
  let uses := (usedModules (← getEnv)).toList.toArray.filter (!old.contains ·)
  let uses := uses.map fun use => { use with : ModuleUse }
  return (← proofToText proof |> pure).map ((toJson uses).compress ++ "\n" ++ ·)

private def addBlock (stx : Syntax) (content : Nat ⊕ Recording) : BaseIO Unit :=
  session.modify (·.map fun s => { s with blocks := s.blocks.push { position := stx.getPos?.getD 0, content } })

/-- Runs in place of Lean's elaborator for a sequence of tactics. -/
private def runBlock : Tactic := fun stx => do
  let some current ← session.get | throwUnsupportedSyntax
  if (← getOptions).getBool insideBlock then
    throwUnsupportedSyntax
  let [goal] ← getGoals | throwUnsupportedSyntax
  let some (statement, locals) ← goal.withContext (closedStatement goal) | throwUnsupportedSyntax
  let before ← getEnv
  let goalText := toString (fingerprintExpr before statement)
  let tacticText := toString (fingerprintSyntax stx)
  for (number, recording) in current.known[(goalText, tacticText)]?.getD [] do
    if ← goal.withContext (replay goal locals recording) then
      addBlock stx (.inl number)
      setGoals []
      return
    session.modify (·.map fun s => { s with failedReplays := s.failedReplays + 1 })
  let start ← IO.monoNanosNow
  withOptions (·.setBool insideBlock true) (evalTacticSeq stx)
  let microseconds := ((← IO.monoNanosNow) - start) / 1000
  unless (← getUnsolvedGoals).isEmpty do
    return
  if let .ok text ← goal.withContext (record goal locals before) then
    let declaration := ((← Term.getDeclName?).getD .anonymous).toString
    addBlock stx (.inr { declaration, goal := goalText, tactic := tacticText, text, microseconds })

/--
Lean asks the elaborators of a kind from the newest to the oldest, and `throwUnsupportedSyntax` passes the block on to
Lean's own one. Entries that are built in aren't written to compiled files.
-/
initialize
  tacticElabAttribute.addBuiltin ``Lean.Parser.Tactic.tacticSeq `Loial.runBlock runBlock

end Loial
