module

public import Lean.Elab.Command
public import LoialWorker.Fingerprint
import LoialWorker.Passed
import LoialWorker.Places
import LoialWorker.Recording
import all Lean.DeclarationRange
import Lean.Elab.Declaration
import Lean.Elab.DeclarationRange
import Lean.Elab.Term

/-!
# Reusing the proofs of theorems that haven't changed

An earlier version of a file already contains its finished proofs. If a theorem's text is the same, and its statement
still means the same, its proof is taken from there and only checked by the kernel, instead of searching again.

The proof has to be the one that this text gives today, apart from what a search finds. So nothing may have changed that
the text could notice:

- everything in the file before the theorem is the same, except for the text of other `theorem` commands, from their
  name on,
- every declaration whose name occurs in the text says the same, and no such name is new or gone, and
- everything that the proof uses says the same.

Whether a search would still succeed isn't tested, so the answer says which proofs were reused. The kernel checks them
again, unless it has accepted them before and would see nothing new (`Passed.lean`).
-/

namespace Loial
open Lean Elab

/-- Where the declarations of a version of the file are. -/
private abbrev Ranges := NameMap DeclarationRanges

/-- The words of a text. Every name in it that isn't put together by a macro is among them. -/
private def wordsOf (text : String) : Std.HashSet String :=
  .ofList <| (text.splitToList fun c => !(isIdRest c))

/-- An earlier version of the current file, with the text that it was made from. -/
public structure Earlier where
  private constants : Std.HashMap Name ConstantInfo
  private text : String
  private ranges : Ranges
  /-- The text of each declaration, from its name to its end. -/
  private texts : NameMap String
  private allTexts : Std.HashSet String
  /-- The last parts of names in other files that are new or gone, or say something else than at that time. -/
  private changed : Std.HashSet String
  /-- Proofs that aren't reused because their commands had messages, which would be lost. -/
  private withMessages : NameSet
  /-- Theorems whose proofs aren't reused because they don't fit anymore. -/
  private distrusted : Array String := #[]

public def Earlier.without (earlier : Earlier) (theorems : Array String) : Earlier :=
  { earlier with distrusted := theorems }

private def interval (fileMap : FileMap) (range : DeclarationRanges) : String.Pos.Raw × String.Pos.Raw :=
  (fileMap.ofPosition range.selectionRange.pos, fileMap.ofPosition range.range.endPos)

/-- The text up to a position, without the texts of theorems that end before it. -/
private def surroundings (text : String) (ranges : Ranges) (isTheorem : Name → Bool) (before : String.Pos.Raw) :
    String := Id.run do
  let fileMap := text.toFileMap
  let mut intervals := #[]
  for (name, range) in ranges do
    if isTheorem name && isTheoremCommand text fileMap range then
      intervals := intervals.push (interval fileMap range)
  return "".intercalate (textWithout text intervals before).toList

private def Earlier.new (text : String) (constants : Std.HashMap Name ConstantInfo) (ranges : Ranges)
    (changed : Std.HashSet String) (withMessages : NameSet) : Earlier := Id.run do
  let fileMap := text.toFileMap
  let mut texts := {}
  for (declaration, range) in ranges do
    let (first, last) := interval fileMap range
    texts := texts.insert declaration (String.Pos.Raw.extract text first last)
  let allTexts := texts.foldl (init := {}) fun all _ text => all.insert text
  return { constants, text, ranges, texts, allTexts, changed, withMessages }

public def Earlier.ofCompiled (text : String) (data : ModuleData) (changed : NameSet) : Earlier :=
  let constants := data.constants.foldl (init := {}) fun map info => map.insert info.name info
  let ranges : Array (Name × DeclarationRanges) := data.entries.flatMap fun (name, entries) =>
    if name == ``declRangeExt then unsafe unsafeCast entries else #[]
  let ranges := ranges.foldl (init := ({} : Ranges)) fun ranges (name, range) => ranges.insert name range
  let changed := changed.foldl (init := {}) fun changed name => changed.insert (lastPart name)
  .new text constants ranges changed {}

/-- From a check that is finished. Proofs with errors contain `sorry`, and those aren't reused. -/
public def Earlier.ofEnvironment (text : String) (env : Environment) (withMessages : NameSet) : Earlier :=
  let env := env.setExporting false
  let constants := env.checked.get.constants.foldStage2 (fun map name info => map.insert name info) {}
  .new text constants (declRangeExt.getState (asyncMode := .sync) env) {} withMessages

/-- Versions of the current file, with the best one first. -/
public initialize earlierVersions : IO.Ref (Array Earlier) ← IO.mkRef #[]

/-- Theorems of the current check whose text Loial has wrapped, so that it can reuse the proof. -/
public initialize wrappedTheorems : IO.Ref (Array Name) ← IO.mkRef #[]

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

private def saysTheSame (env : Environment) (now : AsyncConstantInfo) (before : ConstantInfo) : Bool :=
  isSameTerm env now.sig.get.type before.type && now.sig.get.levelParams == before.levelParams && match before with
    | .defnInfo before => now.toConstantInfo.value?.any (isSameTerm env · before.value)
    | _ => true

/-- Whether everything that the proof names still says the same. -/
private def Earlier.stillHolds (earlier : Earlier) (env : Environment) (proof : Expr) : Bool :=
  !proof.hasSorry && proof.getUsedConstants.all fun name =>
    !earlier.changed.contains (lastPart name) && match env.findAsync? name, earlier.constants[name]? with
      | none, _ => false
      -- From another file.
      | some _, none => true
      | some now, some before => saysTheSame env now before

/-- Whether the theorem's text means today what it meant in the earlier version. -/
private def Earlier.meansTheSame (earlier : Earlier) (name : Name) (text : String) (now : String) (env : Environment)
    (position : String.Pos.Raw) : Bool := Id.run do
  let env := env.setExporting false
  let ranges : Ranges := declRangeExt.getState (asyncMode := .local) env
  let some before := earlier.ranges.find? name | return false
  let isTheorem (name : Name) := (env.findAsync? name).any (·.kind matches .thm)
  let wasTheorem (name : Name) := earlier.constants[name]? matches some (.thmInfo _)
  let there := surroundings now ranges isTheorem position
  if there != surroundings earlier.text earlier.ranges wasTheorem (interval earlier.text.toFileMap before).1 then
    return false
  -- It compares messages, and those of a reused proof are gone.
  if (there.splitOn "#guard_msgs").length > 1 then
    return false
  let words := wordsOf text
  if words.any earlier.changed.contains then
    return false
  -- What comes after the theorem in the earlier version can't have been meant.
  let start := before.selectionRange.pos
  for (other, range) in earlier.ranges do
    if other != name && range.selectionRange.pos.lt start && words.contains (lastPart other) then
      let some before := earlier.constants[other]? | return false
      unless (env.findAsync? other).any (saysTheSame env · before) do
        return false
  for (other, _) in ranges do
    if other != name && words.contains (lastPart other) then
      unless (earlier.ranges.find? other).any (·.selectionRange.pos.lt start) do
        return false
  return true

/-- `position` is that of the theorem's name in the current text. `canHold` says whether the proof can be in a theorem of its
own while the command runs. -/
private def proofIn (earlier : Earlier) (text : String) (position : String.Pos.Raw) (expected : Expr)
    (canHold : Bool) : TermElabM (Option Expr) := do
  let some name ← Term.getDeclName? | return none
  let some (.thmInfo info) := earlier.constants[name]? | return none
  if earlier.texts.find? name != some text || earlier.withMessages.contains name ||
      earlier.distrusted.any (·.toName.isSuffixOf (privateToUserName name)) then
    return none
  let mut locals := #[]
  for declaration in ← getLCtx do
    if !declaration.isAuxDecl then
      if declaration.isLet then
        return none
      locals := locals.push declaration.toExpr
  let statement ← instantiateMVars (← Meta.mkForallFVars locals (← instantiateMVars expected))
  if statement.hasMVar || !isSameTerm (← getEnv) statement info.type then
    return none
  if !earlier.meansTheSame name text (← getFileMap).source (← getEnv) position then
    return none
  let proof := earlier.expand info.value
  -- The text needn't name what is in the statement: `variable` can bring it in.
  if !(earlier.stillHolds (← getEnv) proof && earlier.stillHolds (← getEnv) statement) then
    return none
  let holder? ← if canHold then addReusedProof info.levelParams name statement proof else pure none
  -- Last, because nothing is reused if something above fails.
  reusedProofs.modify (·.push name)
  return some <| match holder? with
    | some holder => mkAppN holder locals
    | none => proof.beta locals

private def elabReusable : Term.TermElab := fun stx expected? => do
  -- The mark for Lean isn't part of the statement.
  let expected? := expected?.map fun expected => (annotation? `noImplicitLambda expected).getD expected
  if let some expected := (if debug.skipKernelTC.get (← getOptions) then none else expected?) then
    -- The search for an earlier proof must not use up the limits for the text, nor fail because of them.
    let heartbeats ← IO.getNumHeartbeats
    let before ← Term.saveState
    for earlier in ← earlierVersions.get do
      let find := proofIn earlier stx[0].getAtomVal (stx[0].getPos?.getD 0) expected !stx[2].isMissing
      let proof? ← withCurrHeartbeats <| tryCatchRuntimeEx find fun _ => do
        before.restore
        return none
      IO.setNumHeartbeats heartbeats
      if let some proof := proof? then
        return proof
  Term.elabTerm stx[1] expected?

/--
Passes a declaration on to Lean. In a build, this can't be `throwUnsupportedSyntax`: Lean would then go back to the state
before it tried macros, and number the next names in the same command differently (`deriving DecidableEq, Repr`). While
someone edits the file, Lean has to know that its own elaborator runs, so that it can go on in the middle of a proof.
-/
private def passOn : Command.CommandElab := fun stx => do
  if ← isRecording (← getEnv).mainModule then
    Command.elabDeclaration stx
  else
    throwUnsupportedSyntax

/-- Marks the proof of a plain theorem, so that `elabReusable` sees it with its goal. -/
private def elabTheorem : Command.CommandElab := fun stx => do
  takePlace
  noteDeclaration (← getEnv).mainModule stx
  let earlier ← earlierVersions.get
  let decl := stx[1]
  -- An example leaves nothing behind except for this warning, so it can't be switched off.
  if decl.isOfKind ``Parser.Command.example && !warn.sorry.get (← getOptions) then
    return ← Command.withScope (fun scope => { scope with opts := warn.sorry.set scope.opts true }) do
      Command.elabDeclaration stx
  unless decl.isOfKind ``Parser.Command.theorem && decl[3].isOfKind ``Parser.Command.declValSimple do
    return ← passOn stx
  let value := decl[3]
  let some proofStart := value.getPos? | passOn stx
  let some start := stx.getPos? | passOn stx
  -- Only these are sure to go to the kernel as a whole, with a type that the proof has no influence on.
  let elabMarked (stx : Syntax) : Command.CommandElabM Unit :=
    let mark (options : Options) := options.set insideTheorem proofStart.byteIdx |>.set commandStart start.byteIdx
    Command.withScope (fun scope => { scope with opts := mark scope.opts }) do
      Command.elabDeclaration stx
  -- `termination_by`, `decreasing_by`, or `where`.
  unless value[2].getArgs.all (·.isNone) && value[3].isNone do
    return ← passOn stx
  if ← isRecording (← getEnv).mainModule then
    return ← elabMarked stx
  if ← canReplay (← getEnv).mainModule decl[1][0].getId then
    return ← elabMarked stx
  let some first := decl[1].getPos? | throwUnsupportedSyntax
  let some last := stx.getTailPos? | throwUnsupportedSyntax
  let text := String.Pos.Raw.extract (← getFileMap).source first last
  -- Without the same text there is nothing to reuse, and Lean's own way can continue a changed proof in its middle.
  unless earlier.any (·.allTexts.contains text) do
    throwUnsupportedSyntax
  -- Lean marks theorems with exactly this proof for `dsimp`, and wouldn't recognize it in the wrapping.
  if value[1].isIdent && value[1].getId.eraseMacroScopes == `rfl then
    throwUnsupportedSyntax
  let name := decl[1][0].getId
  -- Its earlier proof didn't fit, or its text had errors. Now it runs in Lean's own way.
  if earlier.any (·.distrusted.any (·.toName == name)) then
    throwUnsupportedSyntax
  wrappedTheorems.modify (·.push name)
  -- Attributes and new kinds of comments can run code of the user that looks at the proof before the command ends.
  let canHold := stx[0][1].isNone && !doc.verso.get (← getOptions)
  let marked := mkNode replayKind #[.atom (.synthetic first last) text, value[1], if canHold then mkNullNode else .missing]
  -- Lean introduces implicit variables before it elaborates a term, but not for `by` and others, and a macro can become one of
  -- those. It can't see through the mark, so it has to leave them alone until it gets the text itself.
  let marked := mkNode ``Parser.Term.noImplicitLambda #[.atom .none "no_implicit_lambda%", marked]
  let before ← getEnv
  elabMarked (stx.setArg 1 (decl.setArg 3 (value.setArg 1 marked)))
  modifyEnv (withoutHolders before)

/-- Lean adds the task of a proof first, and then that of its check by the kernel. -/
private def elabInTurn : Command.CommandElab := fun stx => do
  let file := (← getEnv).mainModule
  takeTurn file
  let before := (← get).snapshotTasks.size
  elabTheorem stx
  let tasks := (← get).snapshotTasks
  if let (some proof, some check) := (tasks[before]?, tasks[before + 1]?) then
    noteProof file proof.task check.task

initialize
  Term.termElabAttribute.addBuiltin replayKind `Loial.elabReusable elabReusable
  Command.commandElabAttribute.addBuiltin ``Parser.Command.declaration `Loial.elabInTurn elabInTurn

end Loial
