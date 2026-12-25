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
something open, and proofs that need a new inductive type or axiom.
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
  /-- Why blocks were searched although recordings were at hand, and why some can't be recorded, with numbers. -/
  public reasons : Std.HashMap String Nat := {}
  /-- What all replays took together, without the kernel's check. -/
  public replayMicroseconds : Nat := 0

public def Session.new (recordings : Array Recording) : Session :=
  let known := (recordings.mapIdx fun number recording => (number, recording)).foldr (init := {})
    fun (number, recording) known => known.alter (recording.goal, recording.tactic) fun others =>
      some ((number, recording) :: others.getD [])
  { known }

/-- One for each file that is being checked. Its proofs run in parallel, so changes must be single steps. -/
private initialize sessions : IO.Ref (NameMap Session) ← IO.mkRef {}

public def startSession (file : Name) (recordings : Array Recording) : BaseIO Unit :=
  sessions.modify (·.insert file (Session.new recordings))

public def endSession (file : Name) : BaseIO Session :=
  sessions.modifyGet fun all => ((all.find? file).getD (Session.new #[]), all.erase file)

private def changeSession (change : Session → Session) : TacticM Unit := do
  let file := (← getEnv).mainModule
  sessions.modify fun all => match all.find? file with
    | some session => all.insert file (change session)
    | none => all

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
private def closedStatement (goal : MVarId) : MetaM (Except String (Expr × Array Expr)) := do
  let target ← instantiateMVars (← goal.getType)
  if target.hasExprMVar then
    return .error "not recordable: the goal isn't known completely"
  if !(← isProp target) then
    return .error "not recordable: the goal isn't a proposition"
  let mut locals := #[]
  for declaration in ← getLCtx do
    -- The theorem's own name, for recursive proofs. If the proof needs it, it can't be closed below.
    if declaration.isAuxDecl then
      continue
    if declaration.isLet then
      return .error "not recordable: a `let` variable in the context"
    locals := locals.push declaration.toExpr
  let statement ← instantiateMVars (← mkForallFVars locals target)
  if statement.hasMVar || statement.hasFVar then
    return .error "not recordable: the context isn't known completely"
  return .ok (statement, locals)

/-- Replaces theorems and definitions that were added inside the block by their content, such as `match_1`. -/
private partial def withoutNewConstants (before : Environment) (proof : Expr) : MetaM (Option Expr) := do
  let isNew name := !before.contains name
  if !(proof.getUsedConstants.any isNew) then
    return some proof
  let after ← getEnv
  if proof.getUsedConstants.any fun name => isNew name && !(after.find? name matches some (.thmInfo _) | some (.defnInfo _)) then
    return none
  let expanded := proof.replace fun
    | .const name levels =>
      match (if isNew name then after.find? name else none) with
      | some (.thmInfo info) => some (info.value.instantiateLevelParams info.levelParams levels)
      | some (.defnInfo info) => some (info.value.instantiateLevelParams info.levelParams levels)
      | _ => none
    | _ => none
  withoutNewConstants before expanded

private def replay (goal : MVarId) (locals : Array Expr) (recording : Recording) : TacticM (Except String Unit) := do
  let [uses, proof] := recording.text.splitOn "\n" | return .error "not replayed: the recording is broken"
  let .ok uses := Json.parse uses >>= fromJson? (α := Array ModuleUse)
    | return .error "not replayed: the recording is broken"
  let .ok proof := proofOfText proof | return .error "not replayed: the recording is broken"
  let env ← getEnv
  if !proof.getUsedConstants.all (env.contains ·) then
    return .error "not replayed: something that the proof uses is gone"
  if uses.any (env.getModuleIdx? ·.module |>.isNone) then
    return .error "not replayed: a module that the proof uses isn't imported"
  goal.assign (mkAppN proof locals).headBeta
  for use in uses do
    modifyEnv (extraModUses.addEntry · { use with })
  return .ok ()

/-- The text of a recording, or why there is none. -/
private def record (goal : MVarId) (locals : Array Expr) (before : Environment) : TacticM (Except String String) := do
  let proof ← instantiateMVars (.mvar goal)
  if proof.hasExprMVar || proof.hasSyntheticSorry || proof.hasSorry then
    return .error "not recorded: the proof isn't complete"
  let some proof ← withoutNewConstants before proof | return .error "not recorded: the block adds more than theorems and definitions"
  let proof ← instantiateMVars (← mkLambdaFVars locals proof)
  if proof.hasFVar then
    return .error "not recorded: the proof isn't closed"
  let old := usedModules before
  let uses := (usedModules (← getEnv)).toList.toArray.filter (!old.contains ·)
  let uses := uses.map fun use => { use with : ModuleUse }
  return (← proofToText proof |> pure).map ((toJson uses).compress ++ "\n" ++ ·)

private def addBlock (stx : Syntax) (content : Nat ⊕ Recording) : TacticM Unit :=
  changeSession fun s => { s with blocks := s.blocks.push { position := stx.getPos?.getD 0, content } }

private def countReason (reason : String) : TacticM Unit :=
  changeSession fun s => { s with reasons := s.reasons.alter reason (some <| ·.getD 0 + 1) }

/-- Runs in place of Lean's elaborator for a sequence of tactics. -/
private def runBlock : Tactic := fun stx => do
  let some current := (← sessions.get).find? (← getEnv).mainModule | throwUnsupportedSyntax
  if (← getOptions).getBool insideBlock then
    throwUnsupportedSyntax
  let [goal] ← getGoals | throwUnsupportedSyntax
  let (statement, locals) ← match ← goal.withContext (closedStatement goal) with
    | .ok closed => pure closed
    | .error reason => countReason reason; throwUnsupportedSyntax
  let start ← IO.monoNanosNow
  let before ← getEnv
  let goalText := toString (fingerprintExpr before statement)
  let tacticText := toString (fingerprintSyntax stx)
  let candidates := current.known[(goalText, tacticText)]?.getD []
  if candidates.isEmpty then
    countReason "searched: no recording for this goal and text"
  for (number, recording) in candidates do
    match ← goal.withContext (replay goal locals recording) with
    | .ok () =>
      addBlock stx (.inl number)
      setGoals []
      let microseconds := ((← IO.monoNanosNow) - start) / 1000
      changeSession fun s => { s with replayMicroseconds := s.replayMicroseconds + microseconds }
      return
    | .error reason => countReason reason
  let start ← IO.monoNanosNow
  withOptions (·.setBool insideBlock true) (evalTacticSeq stx)
  let microseconds := ((← IO.monoNanosNow) - start) / 1000
  unless (← getUnsolvedGoals).isEmpty do
    countReason "not recorded: goals are left"
    return
  match ← goal.withContext (record goal locals before) with
  | .ok text =>
    let declaration := ((← Term.getDeclName?).getD .anonymous).toString
    addBlock stx (.inr { declaration, goal := goalText, tactic := tacticText, text, microseconds })
  | .error reason => countReason reason

/--
Lean asks the elaborators of a kind from the newest to the oldest, and `throwUnsupportedSyntax` passes the block on to
Lean's own one. Entries that are built in aren't written to compiled files.
-/
initialize
  tacticElabAttribute.addBuiltin ``Lean.Parser.Tactic.tacticSeq `Loial.runBlock runBlock

end Loial
