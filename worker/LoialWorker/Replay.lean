module

public import Lean.Elab.Command
public import LoialWorker.Fingerprint
import LoialWorker.Passed
import LoialWorker.Places
import LoialWorker.Recording
import LoialWorker.Versions
import all Lean.DeclarationRange
import all Lean.Environment
import Lean.Elab.Declaration
import Lean.Elab.DeclarationRange
import Lean.Elab.Term

/-!
# Reusing the proofs of theorems that haven't changed

An earlier version of a file already contains its finished proofs. If a theorem's text is the same, and its statement
still means the same, its proof is taken from there and only checked by the kernel, instead of searching again.

The proof has to be one that this text gives today. So nothing may have changed that the text could notice:

- The imports, the options, and the version of Lean are the same. An import may only have other proofs of the same theorems
  (`otherProofs?`). The driver finds out what the last build was made from.
- Everything in the file before the theorem is the same, except for the text of other `theorem` commands, from their
  name on.
- If one of those says something else, is new, or is gone, it has no attribute, and its name occurs neither in the text nor in what is
  left of the file above. What sees all theorems, such as `exact?`, always runs.
- Everything that the proof uses says the same, and no definition that it can compute with contains a theorem with another proof.
- The text doesn't include another file.

The answer says which proofs were reused. The kernel checks them again, unless it has accepted them before and would see nothing
new (`Passed.lean`).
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
  /-- Theorems in other files with another proof than at that time. -/
  private otherProofs : NameSet
  /-- Proofs that aren't reused because their commands had messages, which would be lost. -/
  private withMessages : NameSet
  /-- Theorems whose text can have added something else. Here, declarations whose names begin with theirs count, too. -/
  private addingMore : NameSet
  /-- Theorems whose proofs aren't reused because they don't fit anymore. -/
  private distrusted : Array String := #[]

public def Earlier.without (earlier : Earlier) (theorems : Array String) : Earlier :=
  { earlier with distrusted := theorems }

private def interval (fileMap : FileMap) (range : DeclarationRanges) : String.Pos.Raw × String.Pos.Raw :=
  (fileMap.ofPosition range.selectionRange.pos, fileMap.ofPosition range.range.endPos)

/-- Where a text has words that can add more to the file than the theorem in which they are. `rec` is for `let rec`, but not in
`Nat.rec`. -/
private def addingWords (text : String) : Array String.Pos.Raw := Id.run do
  let mut found := #[]
  let mut start : String.Pos.Raw := 0
  let mut position : String.Pos.Raw := 0
  let mut before := ' '
  while true do
    let isOver := position.atEnd text
    let char := position.get text
    if isOver || !isIdRest char then
      let word := String.Pos.Raw.extract text start position
      if word ∈ ["where", "termination_by", "decreasing_by", "run_tac", "run_cmd"] || word == "rec" && before != '.' then
        found := found.push start
      if isOver then
        break
      before := char
      start := position.next text
    position := position.next text
  return found

/--
Whether a word is in a comment, for a declaration that starts at `start`. Words of other commands or tokens must never seem to be in one, so
this knows only comments that are certain: the doc comment with which the declaration begins, without another comment in it, and the
rest of a line after `--`, if that follows a space, nothing before it can begin a string, and nothing after it ends a comment.
-/
private def isInComment (text : ByteArray) (start word : Nat) : Bool := Id.run do
  let isAt (position : Nat) (first second : Char) : Bool :=
    text[position]? == some first.toUInt8 && text[position + 1]? == some second.toUInt8
  let mut position := start
  if isAt start '/' '-' && isAt (start + 1) '-' '-' then
    position := start + 3
    while position < word && !isAt position '-' '/' do
      if isAt position '/' '-' then
        return false
      position := position + 1
    if position ≥ word then
      return true
    position := position + 2
  while position < word do
    if text[position]? == some '"'.toUInt8 then
      return false
    if isAt position '-' '-' && [' ', '\n'].any (text[position - 1]? == some ·.toUInt8) then
      while position < text.size && text[position]? != some '\n'.toUInt8 do
        if isAt position '-' '/' then
          return false
        position := position + 1
      if position > word then
        return true
    else
      position := position + 1
  return false

/--
Theorems whose text can add something else to the file, so that it is never left out and never replaced by a finished proof: there is a
declaration in it that isn't a theorem, as after `where`, or one of the words at `adding`.
-/
private def theoremsAddingMore (text : String) (ranges : Ranges) (adding : Array String.Pos.Raw)
    (isTheorem : Name → Bool) : NameSet := Id.run do
  let fileMap := text.toFileMap
  let bytes := text.toUTF8
  let mut places := #[]
  for (name, range) in ranges do
    places := places.push (fileMap.ofPosition range.range.pos, fileMap.ofPosition range.range.endPos, name)
  places := places.qsort (·.1 < ·.1)
  let isOther (start : String.Pos.Raw) : String.Pos.Raw × String.Pos.Raw × Name → Bool := fun (first, _, name) =>
    first == start && !isTheorem name
  let mut found := {}
  for index in [0:places.size] do
    let some (start, stop, name) := places[index]? | break
    if isTheorem name then
      let mut addsMore := adding.any (fun word => start ≤ word && word < stop && !isInComment bytes start.byteIdx word.byteIdx) ||
        index > 0 && places[index - 1]?.any (isOther start)
      -- Whatever begins in it comes next.
      let mut next := index + 1
      while !addsMore do
        let some (first, _, other) := places[next]? | break
        unless first < stop do
          break
        addsMore := !isTheorem other
        next := next + 1
      if addsMore then
        found := found.insert name
  return found

/--
The text up to a position, without what follows the names of theorems that end before it, unless one of these `addsMore`. The second text
has no names of theorems, either.
-/
private def surroundings (text : String) (ranges : Ranges) (isTheorem addsMore : Name → Bool) (before : String.Pos.Raw) :
    String × String := Id.run do
  let fileMap := text.toFileMap
  let mut (withNames, withoutNames) := (#[], #[])
  for (name, range) in ranges do
    if isTheorem name && isTheoremCommand text fileMap range && !addsMore name then
      let stop := fileMap.ofPosition range.range.endPos
      withNames := withNames.push (fileMap.ofPosition range.selectionRange.endPos, stop)
      withoutNames := withoutNames.push (fileMap.ofPosition range.selectionRange.pos, stop)
  let left (parts : Array (String.Pos.Raw × String.Pos.Raw)) := "".intercalate (textWithout text parts before).toList
  return (left withNames, left withoutNames)

private def Earlier.new (text : String) (constants : Std.HashMap Name ConstantInfo) (ranges : Ranges)
    (otherProofs : NameSet) (withMessages : NameSet) : Earlier := Id.run do
  let fileMap := text.toFileMap
  let mut texts := {}
  for (declaration, range) in ranges do
    let (first, last) := interval fileMap range
    texts := texts.insert declaration (String.Pos.Raw.extract text first last)
  let allTexts := texts.foldl (init := {}) fun all _ text => all.insert text
  let isTheorem (name : Name) := constants[name]? matches some (.thmInfo _)
  let addingMore := constants.fold (init := theoremsAddingMore text ranges (addingWords text) isTheorem) fun found name _ =>
    if name.isInternalDetail && !isPrivateName name then found else
      let rec add (found : NameSet) : Name → NameSet
        | .str above _ | .num above _ =>
          add (if isTheorem above then found.insert above else found) above
        | .anonymous => found
      add found name
  return { constants, text, ranges, texts, allTexts, otherProofs, withMessages, addingMore }

public def Earlier.ofCompiled (text : String) (data : ModuleData) (otherProofs : NameSet) : Earlier :=
  let constants := data.constants.foldl (init := {}) fun map info => map.insert info.name info
  let ranges : Array (Name × DeclarationRanges) := data.entries.flatMap fun (name, entries) =>
    if name == ``declRangeExt then unsafe unsafeCast entries else #[]
  let ranges := ranges.foldl (init := ({} : Ranges)) fun ranges (name, range) => ranges.insert name range
  .new text constants ranges otherProofs {}

/-- From a check that is finished. Proofs with errors contain `sorry`, and those aren't reused. -/
public def Earlier.ofEnvironment (text : String) (env : Environment) (withMessages : NameSet) : Earlier :=
  let env := env.setExporting false
  let constants := env.checked.get.constants.foldStage2 (fun map name info => map.insert name info) {}
  .new text constants (declRangeExt.getState (asyncMode := .sync) env) {} withMessages

/-- Versions of the current file, with the best one first. -/
private initialize earlierVersions : IO.Ref (Array Earlier) ← IO.mkRef #[]

/-- What can have another proof now than in one of these versions, and which modules can use it. -/
private structure Unsure where
  theorems : NameSet := {}
  ownModules : NameSet := {}
deriving Inhabited

private initialize unsure : IO.Ref Unsure ← IO.mkRef {}

/-- The result of `addingWords` for the text of the next check. -/
private initialize addingNow : IO.Ref (Array String.Pos.Raw) ← IO.mkRef #[]

/-- Declarations that can be computed without a look at one of `unsure`. -/
private initialize knownSure : IO.Ref NameSet ← IO.mkRef {}

/-- The theorems whose text can be another one in `now`: all that aren't in the part before the first change or after the last one. -/
private def Earlier.edited (earlier : Earlier) (now : String) : NameSet := Id.run do
  let (old, new) := (earlier.text.toUTF8, now.toUTF8)
  let least := min old.size new.size
  let mut first := 0
  while first < least && old[first]! == new[first]! do
    first := first + 1
  let mut last := 0
  while last < least && old[old.size - 1 - last]! == new[new.size - 1 - last]! do
    last := last + 1
  let fileMap := earlier.text.toFileMap
  let mut names := {}
  for (name, range) in earlier.ranges do
    let (start, stop) := interval fileMap range
    if stop.byteIdx > first && start.byteIdx < old.size - last then
      names := names.insert name
  return names

/-- Sets the versions whose proofs the next check can use, for the text `now`. -/
public def offerProofs (versions : Array Earlier) (now : String) (ownModules : NameSet) : BaseIO Unit := do
  let theorems := versions.foldl (init := {}) fun names earlier =>
    (earlier.edited now).foldl (·.insert ·) (earlier.otherProofs.foldl (·.insert ·) names)
  earlierVersions.set versions
  addingNow.set (if versions.isEmpty then #[] else addingWords now)
  unsure.set { theorems, ownModules }
  knownSure.set {}

/-- What the kernel can see of a constant. A theorem is unfolded, too, if data comes from it. This can wait for the end of a proof. -/
private def seenByKernel (info : ConstantInfo) : Array Name :=
  let inProof := match info with
    | .thmInfo { value, .. } | .opaqueInfo { value, .. } => value.getUsedConstants
    | _ => #[]
  info.getUsedConstantsAsSet.toArray ++ inProof

/--
Whether a term could be computed in another way because a theorem has another proof now. Lean and the kernel look into a proof where
data comes from it, as in a definition by recursion on `Acc`, and from there into the proofs that it names. A theorem that `proof`
itself names is only used for what it says. If that isn't so, the kernel notices, because it is asked again after such a
change. Packages can't use anything of the project.
-/
private partial def Unsure.concerns (unsure : Unsure) (env : Environment) (statement proof : Expr) : BaseIO Bool := do
  if unsure.theorems.isEmpty then
    return false
  let inProof := proof.getUsedConstants.flatMap fun name => match env.findAsync? name with
    | some info => if info.kind matches .thm then info.sig.get.type.getUsedConstants else #[name]
    | none => #[name]
  let (found, seen) ← go (statement.getUsedConstants ++ inProof).toList (← knownSure.get)
  unless found do
    knownSure.set seen
  return found
where
  go : List Name → NameSet → BaseIO (Bool × NameSet)
    | [], seen => return (false, seen)
    | name :: rest, seen => do
      if unsure.theorems.contains name then
        return (true, seen)
      if seen.contains name || (env.getModuleIdxFor? name).any fun number =>
          !(env.header.moduleNames[number]?.any unsure.ownModules.contains) then
        return ← go rest seen
      let some info := env.findAsync? name | return ← go rest (seen.insert name)
      go ((seenByKernel info.toConstantInfo).toList ++ rest) (seen.insert name)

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
    match env.findAsync? name, earlier.constants[name]? with
      | none, _ => false
      -- From another file.
      | some _, none => true
      | some now, some before => saysTheSame env now before

/-- Tactics that go through all theorems, so that each one that is new or gone can matter. Most of them have messages, too. -/
private def seeingAll : List String :=
  ["exact?", "apply?", "rw?", "rw??", "rw_mod?", "hint", "try?", "have?", "observe?", "suggestions", "library_search", "show_suggestions"]

/-- Whether a text names something with this last part. In `«a b»`, a name isn't a word. -/
private def names (text : String) (words : Std.HashSet String) (last : String) : Bool :=
  words.contains last || last.any (!isIdRest ·) && (text.splitOn last).length > 1

private def hasAttribute (text : String) (fileMap : FileMap) (range : DeclarationRanges) : Bool :=
  (String.Pos.Raw.extract text (fileMap.ofPosition range.range.pos) (fileMap.ofPosition range.selectionRange.pos)).any (· == '@')

/--
Whether another body of a theorem above can matter for a text for which it did not matter before, although the theorem says the same. It
can add something else to the file, for example with `let rec` in a macro, and `declRangeExt` doesn't show that.

- Usually, Lean elaborates the body in the background. Then nothing but declarations gets out of it, and Lean rejects those whose names
  don't begin with the theorem's (`AsyncContext.mayContain`). So the text can find them only if it, or something above it, names the
  theorem. In that case, this waits for the body, as Lean does when it looks for such a name. A body with an error always matters.
- Otherwise, as in `mutual` or without `Elab.async`, the body can do anything, such as add declarations with other names or attributes.
-/
private def bodyMatters (env : Environment) (theoremName : Name) (isNamed : Bool) : Bool := Id.run do
  let some found := env.asyncConsts.find? theoremName | return true
  if found.exts?.isNone then
    return true
  unless isNamed do
    return false
  -- Lean's list for the body begins with the theorem itself and everything above it. Without these, it has what the body has added.
  let above := env.asyncConsts.revList.dropWhile (·.constInfo.name != theoremName)
  let above := above.foldl (init := ({} : NameSet)) (·.insert ·.constInfo.name)
  let isKnown (added : AsyncConst) :=
    above.contains added.constInfo.name || (privateToUserName added.constInfo.name).isInternalDetail
  return !found.aconsts.get.revList.all isKnown ||
    (found.constInfo.toConstantInfo.value? (allowOpaque := true)).all (·.hasSorry)

/-- Whether the theorem's text means today what it meant in the earlier version. -/
private def Earlier.meansTheSame (earlier : Earlier) (name : Name) (text : String) (now : String) (env : Environment)
    (position : String.Pos.Raw) : BaseIO Bool := do
  let env := env.setExporting false
  let ranges : Ranges := declRangeExt.getState (asyncMode := .local) env
  let some before := earlier.ranges.find? name | return false
  let isTheorem (name : Name) := (env.findAsync? name).any (·.kind matches .thm)
  let wasTheorem (name : Name) := earlier.constants[name]? matches some (.thmInfo _)
  -- What the body of an earlier theorem adds isn't in `ranges` if Lean elaborates it in the background. The words show most of that, and
  -- `bodyMatters` below the rest.
  let addingMore := theoremsAddingMore now ranges (← addingNow.get) isTheorem
  let addsMore (name : Name) := earlier.addingMore.contains name || addingMore.contains name
  let (there, thereWithoutNames) := surroundings now ranges isTheorem addsMore position
  if there != (surroundings earlier.text earlier.ranges wasTheorem addsMore (interval earlier.text.toFileMap before).1).1 then
    return false
  -- It compares messages, and those of a reused proof are gone.
  if (there.splitOn "#guard_msgs").length > 1 then
    return false
  -- Without the names, or each theorem would be named by itself.
  let (words, wordsAbove) := (wordsOf text, wordsOf thereWithoutNames)
  if seeingAll.any words.contains || words.contains "include_str" || wordsAbove.contains "include_str" then
    return false
  -- Everything above that isn't a theorem has the same text, and so says the same, unless one of the theorems matters for it.
  let isNamed (other : Name) (isTheorem : Bool) :=
    names text words (lastPart other) || isTheorem && names thereWithoutNames wordsAbove (lastPart other)
  -- What comes after the theorem in the earlier version can't have been meant.
  let start := before.selectionRange.pos
  let earlierMap := earlier.text.toFileMap
  for (other, range) in earlier.ranges do
    if other != name && range.selectionRange.pos.lt start &&
        (isNamed other (wasTheorem other) || wasTheorem other && hasAttribute earlier.text earlierMap range) then
      let some before := earlier.constants[other]? | return false
      unless (env.findAsync? other).any (saysTheSame env · before) do
        return false
  let fileMap := now.toFileMap
  for (other, range) in ranges do
    if other != name then
      let isNamed := isNamed other (isTheorem other)
      if isNamed && !(earlier.ranges.find? other).any (·.selectionRange.pos.lt start) then
        return false
      if isTheorem other then
        let (first, last) := interval fileMap range
        if earlier.texts.find? other != some (String.Pos.Raw.extract now first last) && bodyMatters env other isNamed then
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
  -- Without its text, everything else that this adds would be missing.
  if earlier.addingMore.contains name then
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
  if !(← earlier.meansTheSame name text (← getFileMap).source (← getEnv) position) then
    return none
  let proof := earlier.expand info.value
  -- The text needn't name what is in the statement: `variable` can bring it in.
  if !(earlier.stillHolds (← getEnv) proof && earlier.stillHolds (← getEnv) statement) then
    return none
  if ← (← unsure.get).concerns (← getEnv) statement proof then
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

/--
Counts steps for the recursion limit as `lean` does. `set_option ... in` and `open ... in` are macros that give a list of commands. Lean
goes through such a list in a step of its own, but not if it keeps the results of single commands, as it does for an editor and for
Loial. Then a command could need one step more than the limit allows for each such list around it.

If each of the macros was one step, as then, the missing ones are added. Otherwise, there is nothing to add: either Lean has
counted them, or a command further out has added them. They are added one by one, because Lean only notices a limit that is met exactly.
-/
private def countingLists (elab_ : Command.CommandElab) : Command.CommandElab := fun stx => do
  let { currRecDepth, macroStack, .. } ← read
  let missing := if currRecDepth == macroStack.length + 1 then macroStack.countP (·.after.isOfKind nullKind) else 0
  missing.fold (init := elab_ stx) fun _ _ act => withIncRecDepth act

initialize
  Term.termElabAttribute.addBuiltin replayKind `Loial.elabReusable elabReusable
  Command.commandElabAttribute.addBuiltin ``Parser.Command.declaration `Loial.elabInTurn elabInTurn
  changeBuiltins Command.commandElabAttribute countingLists

end Loial
