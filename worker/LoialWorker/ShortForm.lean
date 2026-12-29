module

public import LoialWorker.Recording
import all LoialWorker.Recording
import all LoialWorker.Places
import all Lean.Elab.Tactic.Simp
import Lean.Elab.Tactic.Simpa
import Lean.Meta.Tactic.TryThis
import Lean.KeyedDeclsAttribute
import Lean.Parser.Extension

/-!
# Recording and replaying single searches

A tactic that searches is recorded by what replaces it: another tactic that needs no search, such as `simp only [a, b]`
for `simp`. Lean runs the replacement like any other tactic, so nothing about it has to be believed. It counts only
if it leaves the same goals as the search did. Where there is no such tactic, or where it takes about as long as the
search, the finished proof is recorded if it is a costly one.

Searches are hooked by an entry in the table of tactics that only the current file's state has. Such an entry isn't
written to compiled files.
-/

namespace Loial
open Lean Meta Elab Tactic

/-- Set while a hooked tactic runs, because what it does belongs to it. -/
private def insideSearch : Name := `loial.insideSearch

/-- Faster searches aren't recorded: a replacement would hardly gain anything. -/
private def leastMicroseconds : Nat := 20000

/-- A finished proof is much larger than a replacement, so the search must be worth it. -/
private def leastMicrosecondsForProof : Nat := 100000

/-- Tactics that search or compute, by the last part of their syntax's name. -/
private def searches : List String :=
  ["simp", "simpAll", "simpa", "simpaUsingBang", "grind", "decide", "omega", "lia", "pushCast", "linarith", "nlinarith",
    "normNum", "normNum1", "fieldSimp", "ring1", "ring1NF", "ringNF", "positivity", "aesopTactic", "gcongr",
    "linearCombination"]

/-- `evalTactic` was already called for this text, and it must not be one step closer to the limit for recursion. -/
private def runAsLeanDoes (stx : Syntax) : TacticM Unit :=
  withTheReader Core.Context (fun context => { context with currRecDepth := context.currRecDepth - 1 }) <|
    Term.withoutTacticIncrementality true <| withOptions (·.setBool insideSearch true) (evalTactic stx)

/-- Runs `simp` or `simp_all` as Lean does, and returns what it has used. -/
private def runSimp (stx : Syntax) (isAll : Bool) : TacticM Simp.UsedSimps := do
  let used ← IO.mkRef {}
  withMainContext <| withSimpDiagnostics do
    let kind : SimpKind := if isAll then .simpAll else .simp
    let r ← mkSimpContext stx (eraseLocal := isAll) (kind := kind) (ignoreStarArg := isAll)
    if r.ctx.config.suggestions then
      throwUnsupportedSyntax
    let stats ← if isAll then
        let (result?, stats) ← withLoopChecking r do simpAll (← getMainGoal) r.ctx (simprocs := r.simprocs)
        replaceMainGoal result?.toList
        pure stats
      else
        r.dischargeWrapper.with fun discharge? => withLoopChecking r do
          simpLocation r.ctx r.simprocs discharge? (expandOptLocation stx[5])
    if Linter.getLinterValue linter.unusedSimpArgs (← Linter.getLinterOptions) then
      withRef stx <| warnUnusedSimpArgs r.simpArgs stats.usedTheorems
    used.set stats.usedTheorems
    return stats.diag
  used.get

/-- What a tactic suggests while it runs. -/
private def suggestionOf (act : TacticM Unit) : TacticM (Option String) := do
  let _ ← getResetInfoTrees
  act
  return (← getInfoTrees).foldl (init := none) fun found tree =>
    tree.foldInfo (init := found) fun _ info found => match info with
      | .ofCustomInfo { value, .. } => match value.get? Meta.Tactic.TryThis.TryThisInfo with
        | some suggestion => some suggestion.edit.newText
        | none => found
      | _ => found

private def textOf (stx : Syntax) : TacticM String :=
  return (← PrettyPrinter.ppTactic ⟨stx⟩).pretty

/--
Runs the tactic, and returns how to find one that does the same without a search, if there is one. That is for `beside`: its
messages and proofs are thrown away. What counts is always what the tactic itself did.

`grind` has none: of 30 costly ones, no `grind only` was faster, and looking for it takes as long as the proof. (`grind?` also ends with
`sorry` where `grind` fails, so it can't stand in for it.)
-/
private def runAndShorten (stx : Syntax) : TacticM (TacticM (Option String)) := do
  let kind := stx.getKind
  let goal ← getMainGoal
  if (kind == ``Parser.Tactic.simp || kind == ``Parser.Tactic.simpAll) && stx[3].isNone then
    let used ← runSimp stx (isAll := kind == ``Parser.Tactic.simpAll)
    return goal.withContext do return some (← textOf (← mkSimpOnly stx.unsetTrailing used))
  else if kind == ``Parser.Tactic.simpa || kind == ``Parser.Tactic.simpaUsingBang then
    let before ← thisMoment
    runAsLeanDoes stx
    return do
      before.restore
      suggestionOf <| withOptions (tactic.simp.trace.set · true) (runAsLeanDoes stx)
  else
    runAsLeanDoes stx
    return pure none

/-- The goals that a tactic has made, without those that were there before. -/
private def newGoals (others : List MVarId) : TacticM (List MVarId) :=
  return (← getUnsolvedGoals).filter (!others.contains ·)

private def fingerprintGoals (goals : List MVarId) : TacticM (Option String) := do
  if goals.isEmpty then
    return some nothingLeft
  let mut print := fingerprintText "goals"
  for goal in goals do
    match ← goal.withContext (closedStatement goal) with
    | .ok (statement, _, names) => print := print.mix (← fingerprintKnownGoal statement names)
    | .error _ => return none
  return some (toString print)

/-- All parts of the parsed text get the place of the original tactic. -/
private partial def placeAt (info : SourceInfo) : Syntax → Syntax
  | .missing => .missing
  | .atom _ value => .atom info value
  | .ident _ raw name resolved => .ident info raw name resolved
  | .node _ kind arguments => .node info kind (arguments.map (placeAt info))

/-- The first line of a short form says what the original tactic does besides, as in a recorded proof. -/
private def withEffects (before : Environment) (goal : MVarId) (uses : Array ExtraModUse) (names : Array Json)
    (text : String) : TacticM String := do
  let helpers ← usesOfHelpers before (← instantiateMVars (.mvar goal))
  let effects : Effects := { uses := (uses ++ helpers).map ({ · with }), messages := #[], derived := #[], named := #[], names }
  return (toJson effects).compress ++ "\n" ++ text

/-- Only within `beside`, which goes back if this doesn't work out. -/
private def runReplacement (stx : Syntax) (goal : MVarId) (others : List MVarId) (text remaining : String) :
    TacticM (Except String Unit) := do
  let (effects?, text) : Option Effects × String := match text.splitOn "\n" with
    | first :: rest => match Json.parse first >>= fromJson? with
      | .ok effects => (some effects, "\n".intercalate rest)
      -- Recorded by an earlier version.
      | .error _ => (none, text)
    | [] => (none, text)
  let .ok parsed := Parser.runParserCategory (← getEnv) `tactic text
    | return .error "not replayed: the short form can't be read"
  let before ← getEnv
  let messages := (← Core.getMessageLog).toArray.size
  try
    withOptions (linter.unusedSimpArgs.set · false) <| Term.withoutErrToSorry <| withoutRecover <|
      runAsLeanDoes (placeAt (SourceInfo.fromRef stx) parsed)
  catch _ =>
    return .error "not replayed: the short form fails"
  if (← Core.getMessageLog).toArray.size != messages then
    return .error "not replayed: the short form has messages"
  if (← fingerprintGoals (← newGoals others)) != some remaining then
    return .error "not replayed: the short form leaves other goals"
  -- An earlier version of Loial recorded what `grind?` found for goals that `grind` can't prove. The `sorry` is in a helper theorem.
  let proof? ← withoutNewConstants before (← instantiateMVars (.mvar goal))
  if proof?.all (·.hasSorry) then
    return .error "not replayed: the short form leaves `sorry`"
  if let some { uses, names, .. } := effects? then
    addUses uses
    noteNames stx (names.getD #[])
  return .ok ()

private def changeCosts (stx : Syntax) (change : Costs → Costs) : TacticM Unit :=
  changeSession fun s =>
    { s with tactics := s.tactics.alter (stx.getKind.getString!) (some <| change <| ·.getD {}) }

private def microsecondsSince (start : Nat) : BaseIO Nat :=
  return ((← IO.monoNanosNow) - start) / 1000

/--
Part of the fingerprint of every single tactic, and changes when earlier recordings of them don't count anymore. Until ce88282, warnings
of `simpa` and errors of `grind` were lost when they were recorded. What is recorded of whole blocks isn't affected.
-/
private def wayOfRecording : Fingerprint := fingerprintText "messages are those of the tactic itself"

/-- Runs before the elaborators that a tactic has. -/
private def runSearch : Tactic := fun stx => do
  takePlace
  let options ← getOptions
  if options.getBool insideSearch || options.getBool insideBlock || !isInProof stx options || debug.skipKernelTC.get options
      || tactic.simp.trace.get options then
    throwUnsupportedSyntax
  let some current := (← sessions.get).find? (← getEnv).mainModule | throwUnsupportedSyntax
  if current.replaysOnly?.isSome then
    throwUnsupportedSyntax
  let goal :: others ← getUnsolvedGoals | throwUnsupportedSyntax
  let begin_ ← IO.monoNanosNow
  let before ← getEnv
  let (goalText, tacticText, locals) ← match ← beside (keeps := true) (describe stx goal) with
    | .ok (goalText, tactic, locals) => pure (goalText, toString (tactic.mix wayOfRecording), locals)
    | .error reason => countReason reason; throwUnsupportedSyntax
  let declaration := ((← Term.getDeclName?).getD .anonymous).toString
  let candidates := current.known[(goalText, tacticText)]?.getD []
  let (sameTheorem, elsewhere) := candidates.partition (·.2.declaration == declaration)
  for (number, recording) in sameTheorem ++ elsewhere do
    let result ← beside (keeps := true) <| match recording.kind with
      | .replacement => runReplacement stx goal others recording.text recording.remaining
      | .proof => goal.withContext (replay stx goal locals recording)
    match result with
    | .ok () =>
      if recording.kind == .proof then
        setGoals others
      addBlock stx (.inl number)
      let microseconds ← microsecondsSince begin_
      changeSession fun s => { s with replayMicroseconds := s.replayMicroseconds + microseconds }
      changeCosts stx fun c =>
        { c with replayed := c.replayed + 1, replayedMicroseconds := c.replayedMicroseconds + microseconds }
      return
    | .error reason => countReason reason
  let initial ← thisMoment
  let heartbeats ← IO.getNumHeartbeats
  let start ← IO.monoNanosNow
  let countMessages : TacticM Nat := return (← Core.getMessageLog).toArray.size + (← getTraceState).traces.size
  let messages ← countMessages
  let notes := (← getInfoTrees).size
  let (shorten, uses) ← try collectUses (runAndShorten stx) catch problem =>
    let microseconds ← microsecondsSince start
    changeCosts stx fun c =>
      { c with failed := c.failed + 1, failedMicroseconds := c.failedMicroseconds + microseconds }
    -- Now Lean runs the tactic in its own way, from the start.
    IO.setNumHeartbeats heartbeats
    throw problem
  let microseconds ← microsecondsSince start
  changeCosts stx fun c => { c with calls := c.calls + 1, microseconds := c.microseconds + microseconds }
  if microseconds < leastMicroseconds then
    return
  if (← countMessages) != messages then
    countReason "not recorded: the tactic has messages"
    return
  let looked ← beside (keeps := false) do
    let .ok names ← namesOf stx notes
      | return .error "not recorded: Lean hasn't noted all of what the text names"
    let some remaining ← fingerprintGoals (← newGoals others)
      | return .error "not recorded: the remaining goals aren't known completely"
    return .ok (names, remaining)
  let (names, remaining) ← match looked with
    | .ok found => pure found
    | .error reason => countReason reason; return
  let recording := { declaration, goal := goalText, tactic := tacticText, remaining, microseconds, text := ""
                     kind := .replacement : Recording }
  if let .ok (some text) ← beside (keeps := false) (return .ok (← shorten)) then
    let tried ← beside (keeps := false) do
      let text ← goal.withContext (withEffects before goal uses names text)
      initial.restore
      let start ← IO.monoNanosNow
      match ← runReplacement stx goal others text remaining with
      | .ok () => return .ok (text, ← microsecondsSince start)
      | .error reason => return .error reason
    match tried with
    | .ok (text, needed) =>
      if needed * 10 < microseconds * 8 || microseconds < leastMicrosecondsForProof || remaining != nothingLeft then
        addBlock stx (.inr { recording with text })
        return
      countReason "the short form takes about as long as the search"
    | .error reason => countReason ("when recording, " ++ reason)
  if microseconds < leastMicrosecondsForProof then
    return
  if remaining != nothingLeft then
    countReason "not recorded: no short form, and goals are left"
    return
  match ← beside (keeps := false) (goal.withContext (record stx goal locals before #[] uses names notes)) with
  | .ok text => addBlock stx (.inr { recording with text, kind := .proof })
  | .error reason => countReason reason

/-- Puts `runSearch` before the elaborators of all searches in the state of one file. -/
public def installSearches (env : Environment) : Environment :=
  tacticElabAttribute.ext.modifyState env fun state =>
    let table := state.table.fold (init := state.table) fun table key entries => match key with
      | .str parent last =>
        if searches.contains last && (parent == `Lean.Parser.Tactic || Name.isPrefixOf `Mathlib.Tactic parent || last == "aesopTactic") then
          let entry := { key, declName := `Loial.runSearch, isBuiltin := true, value := runSearch }
          table.insert key (entry :: entries)
        else table
      | _ => table
    { state with table }

end Loial
