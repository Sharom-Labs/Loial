module

public import Lean.Elab.Tactic.Basic
public import LoialWorker.Fingerprint
public import LoialWorker.Above
import LoialWorker.Initializers
import LoialWorker.Places
import LoialWorker.ProofText
import LoialWorker.Versions
import Lean.ExtraModUses
import Lean.ReservedNameAction
import all Lean.ScopedEnvExtension
import all Lean.ExtraModUses
import all Lean.Environment
import all Lean.Namespace
import all Lean.ReducibilityAttrs
import all Lean.Meta.Eqns
import Lean.Elab.App
import Lean.Elab.Tactic.BuiltinTactic
import all Lean.DeclarationRange

/-!
# Recording and replaying `by` blocks

A block that proves its goal completely is recorded as its finished proof. This works for every tactic, also for those
that can't say what they found. The recording is tied to the statement (with everything in the context) and to the
block's text, not to its place in the file.

A replayed proof is an ordinary proof: the kernel checks it with the rest of the theorem. For that reason, blocks are
replayed only in the proofs of plain theorems that go to the kernel. In a definition or a statement, the proof could also
change what is said, because it decides which section variables become arguments.

Not recorded: goals that aren't propositions, goals with metavariables, blocks that leave something open, proofs that need a new inductive type or rest on an additional axiom, and blocks that do more than to
prove something: changes that later declarations could notice. Warnings are recorded with the proof and printed again.
-/

namespace Loial
open Lean Meta Elab Tactic

/-- How a search is replaced when it is replayed. -/
public inductive Kind where
  /-- By a tactic that does the same without a search, such as `simp only [a, b]`. -/
  | replacement
  /-- By the finished proof. -/
  | proof
  deriving BEq

public instance : ToJson Kind := ⟨fun | .replacement => "replacement" | .proof => "proof"⟩

public instance : FromJson Kind := ⟨fun
  | "replacement" => .ok .replacement
  | "proof" => .ok .proof
  | other => .error s!"unknown kind of recording: {other}"⟩

public structure Recording where
  public declaration : String
  public goal : String
  public tactic : String
  /-- What was left to prove. -/
  public remaining : String
  public kind : Kind
  public text : String
  public microseconds : Nat
  deriving ToJson, FromJson

/-- One block of the current file: the number of the replayed recording, or a new one. -/
public structure Block where
  public position : String.Pos.Raw
  public stop : String.Pos.Raw
  public content : Nat ⊕ Recording
  /-- For a block of a command that didn't run again: its recording. `content` then only says how it was proved. -/
  public kept : Option Recording := none

/--
Whether a linter says that a tactic never ran, or did nothing. That says nothing about a proof that was replayed, because
none of its tactics ran.
-/
public def isAboutTacticsThatRan (message : Message) : Bool :=
  [`linter.unusedTactic, `linter.unreachableTactic].contains message.kind

/-- What the calls of one tactic took in a file. -/
public structure Costs where
  public calls : Nat := 0
  public microseconds : Nat := 0
  public failed : Nat := 0
  public failedMicroseconds : Nat := 0
  public replayed : Nat := 0
  public replayedMicroseconds : Nat := 0
  deriving ToJson

/-- The part of a name after the last dot. Names in texts and those in a namespace have this in common. -/
public def lastPart (name : Name) : String :=
  match privateToUserName name with
  | .str _ last => last
  | _ => ""

public structure Session where
  /-- The recordings from the request, by goal and tactic, with their numbers. -/
  private known : Std.HashMap (String × String) (List (Nat × Recording))
  public blocks : Array Block := #[]
  /-- What definitions and inductive types consist of. -/
  private contents : NameMap Fingerprint := {}
  /-- Why blocks were searched although recordings were at hand, and why some can't be recorded, with numbers. -/
  public reasons : Std.HashMap String Nat := {}
  public tactics : Std.HashMap String Costs := {}
  /-- What all replays took together, without the kernel's check. -/
  public replayMicroseconds : Nat := 0
  private text : String
  private importedSyntax : ImportedSyntax
  /-- The declarations of the file so far, by their starts. -/
  public declared : Std.HashMap Nat Declared := {}
  /-- What is above a command, by its start. -/
  private above : Std.HashMap Nat Above := {}
  /-- For a check that only replays: the last parts of the names of theorems that have recordings. Nothing is recorded. -/
  private replaysOnly? : Option (Std.HashSet String) := none

public def Session.new (text : String) (importedSyntax : ImportedSyntax) (recordings : Array Recording) : Session :=
  let known := (recordings.mapIdx fun number recording => (number, recording)).foldr (init := {})
    fun (number, recording) known => known.alter (recording.goal, recording.tactic) fun others =>
      some ((number, recording) :: others.getD [])
  { known, text, importedSyntax }

/-- One for each file that is being checked. Its proofs run in parallel, so changes must be single steps. -/
private initialize sessions : IO.Ref (NameMap Session) ← IO.mkRef {}

/-- `declared` are the declarations in commands that needn't run again. -/
public def startSession (file : Name) (text : String) (importedSyntax : ImportedSyntax) (recordings : Array Recording)
    (declared : Std.HashMap Nat Declared) : BaseIO Unit :=
  sessions.modify (·.insert file { Session.new text importedSyntax recordings with declared })

/-- Notes where a declaration of a file is, before it is elaborated. -/
public def noteDeclaration (file : Name) (stx : Syntax) : BaseIO Unit :=
  sessions.modify fun all => match all.find? file with
    | some session => match declaredBy? session.text stx with
      | some one => all.insert file { session with declared := session.declared.insert one.start.byteIdx one }
      | none => all
    | none => all

/-- For a file that somebody edits: blocks with a recording are replayed, and Lean runs all others as if Loial wasn't there. -/
public def startReplays (file : Name) (text : String) (importedSyntax : ImportedSyntax) (recordings : Array Recording) :
    BaseIO Unit :=
  let names := recordings.foldl (init := {}) fun names recording => names.insert (lastPart recording.declaration.toName)
  sessions.modify (·.insert file { Session.new text importedSyntax recordings with replaysOnly? := some names })

/-- Whether a theorem can have blocks to replay in a check that only does that. -/
public def canReplay (file name : Name) : BaseIO Bool :=
  return ((← sessions.get).find? file >>= (·.replaysOnly?)).any (·.contains (lastPart name))

public def endSession (file : Name) : BaseIO Session :=
  sessions.modifyGet fun all => ((all.find? file).getD (Session.new "" {} #[]), all.erase file)

public def Session.withBlocks (session : Session) (blocks : Array Block) : Session :=
  { session with blocks }

/-- The recording that a block was replayed from, or that it has given. -/
public def Session.recordingOf? (session : Session) (block : Block) : Option Recording :=
  block.kept <|> match block.content with
    | .inr recording => some recording
    | .inl number => session.known.fold (init := none) fun found _ all => found <|> all.lookup number

/-- Whether blocks of this file are recorded and replayed. -/
public def isRecording (file : Name) : BaseIO Bool :=
  return ((← sessions.get).find? file).any (·.replaysOnly?.isNone)

/-- Theorems of which at least a part of the proof was reused in the current check of a file that somebody edits. -/
public initialize reusedProofs : IO.Ref (Array Name) ← IO.mkRef #[]

private def changeSession (change : Session → Session) : TacticM Unit := do
  let file := (← getEnv).mainModule
  sessions.modify fun all => match all.find? file with
    | some session => all.insert file (change session)
    | none => all

/-- Where the proof starts, in plain theorems. `elabTheorem` sets it. -/
public def insideTheorem : Name := `loial.insideTheorem

/-- Where the command starts that this theorem comes from. -/
public def commandStart : Name := `loial.commandStart

/--
Whether some syntax is in the proof of a plain theorem, and not in its statement. There, a block can decide which section
variables become arguments.
-/
private def isInProof (stx : Syntax) (options : Options) : Bool :=
  match options.get? insideTheorem, stx.getPos? with
  | some (start : Nat), some position => start ≤ position.byteIdx
  | _, _ => false

/-- Whether the text of a declaration is that of a `theorem` command. Other commands can make theorems, and more. -/
public def isTheoremCommand (text : String) (fileMap : FileMap) (range : DeclarationRanges) : Bool :=
  let before := String.Pos.Raw.extract text (fileMap.ofPosition range.range.pos) (fileMap.ofPosition range.selectionRange.pos)
  ((before.splitToList Char.isWhitespace).filter (!·.isEmpty)).getLast?.any (· ∈ ["theorem", "lemma"])

/-- The text up to a position, without some parts that end before it. -/
public def textWithout (text : String) (parts : Array (String.Pos.Raw × String.Pos.Raw)) (before : String.Pos.Raw) :
    Array String := Id.run do
  let mut left := #[]
  let mut last : String.Pos.Raw := 0
  for (first, next) in parts.qsort (·.1 < ·.1) do
    if last ≤ first && next ≤ before then
      left := left.push (String.Pos.Raw.extract text last first)
      last := next
  return left.push (String.Pos.Raw.extract text last before)

private partial def addKindsAndSymbols (found : NameSet × Std.HashSet String) : Syntax → NameSet × Std.HashSet String
  | .atom _ symbol => (found.1, found.2.insert symbol)
  | .node _ kind parts => parts.foldl addKindsAndSymbols (found.1.insert kind, found.2)
  | _ => found

/--
What can make the words of a block mean something else: the open scopes, the macros and elaborators for its syntax, and what
is above it in the file. New notation can only read the words in another way, and then the syntax is another one.
-/
private def fingerprintSurroundings (stx : Syntax) : TacticM Fingerprint := do
  let env ← getEnv
  let some session := (← sessions.get).find? env.mainModule | return default
  let imported := session.importedSyntax
  let (kinds, symbols) := addKindsAndSymbols ({}, {}) stx
  let mut print := (fingerprintText Lean.versionString).mix imported.everywhere
  -- All extensions with scopes have the same ones open.
  let scopes := match (Parser.parserExtension.ext.getState (asyncMode := .local) env).stateStack with
    | top :: _ => top.activeScopes
    | [] => {}
  for scope in (scopes.toArray.map (·.toString)).qsort (· < ·) do
    print := print.mix (fingerprintText s!"in {scope}")
  let mut entries := #[]
  for kind in kinds do
    if let some own := imported.ofKinds[kind]? then
      entries := entries.push (kind.toString, own)
    let names := (Elab.macroAttribute.getEntries env kind).map (·.declName) ++
      (Elab.Term.termElabAttribute.getEntries env kind).map (·.declName) ++ (tacticElabAttribute.getEntries env kind).map (·.declName)
    for name in names do
      let some number := env.getModuleIdxFor? name
        -- Those of this file count with its text, and those in the program with Lean's version.
        | continue
      let some module := env.header.moduleNames[number]? | continue
      if isLeanModule module || imported.isOwn module then
        continue
      entries := entries.push (s!"{kind} {name}", fingerprintText (← imported.originOf module))
  for (text, entry) in entries.qsort (·.1 < ·.1) do
    print := print.mix (fingerprintText text) |>.mix entry
  let some (start : Nat) := (← getOptions).get? commandStart | return print
  let above ← match session.above[start]? with
    | some above => pure above
    | none =>
      let above := Above.new session.text (session.declared.toArray.map (·.2)) ⟨start⟩
      changeSession fun session => { session with above := session.above.insert start above }
      pure above
  return (above.mattersFor symbols).foldl (init := print) fun print text => print.mix (fingerprintText text)

/-- Set while the outermost block runs, because its proof contains those of the blocks inside. -/
private def insideBlock : Name := `loial.insideBlock

/-- The recorded form of a module use, in the first line of a recording's text. -/
private structure ModuleUse where
  module : Name
  isExported : Bool
  isMeta : Bool
  deriving ToJson, FromJson

/-- A message that a block has printed. Its place counts from the start of the block, in bytes. -/
private structure BlockMessage where
  start : Nat
  stop : Option Nat
  severity : MessageSeverity
  kind : Name
  text : String
  deriving ToJson, FromJson

/-- What a block does besides proving: the first line of a recording's text. -/
private structure Effects where
  uses : Array ModuleUse
  messages : Array BlockMessage
  /--
  Theorems such as `f.eq_1` that Lean has derived because a tactic asked for them. Importers see them, also if the proof
  doesn't need them, so a replay has to derive them, too. Also those that were in an import then.
  -/
  derived : Array Json
  /--
  What the text names without its full name, as in `h.foo` or `.foo`, with the fingerprint of how it can be used.
  -/
  named : Array (Json × String)
  /--
  The constants that the text names, each with its places, as `noteNames` reads them. Without this, the recording is of a version
  that also left out some of `uses`.
  -/
  names : Option (Array Json) := none
  deriving ToJson, FromJson

/-- The parts of a name. As one text, names with numbers couldn't be read again. -/
private def nameToJson : Name → Json
  | .anonymous => .arr #[]
  | .str parent text => (nameToJson parent).getArr?.toOption.elim .null fun parts => .arr (parts.push text)
  | .num parent number => (nameToJson parent).getArr?.toOption.elim .null fun parts => .arr (parts.push number)

private def nameOfJson (parts : Json) : Except String Name := do
  (← parts.getArr?).foldlM (init := .anonymous) fun name part =>
    match part with
    | .str text => return .str name text
    | part => return .num name (← part.getNat?)

/-- The messages from a number on, or `none` if one can't be printed again: errors, and those of other files. -/
private def newMessages (stx : Syntax) (first : Nat) : CoreM (Option (Array BlockMessage)) := do
  let some start := stx.getPos? | return none
  let fileMap ← getFileMap
  let mut found := #[]
  for message in (← Core.getMessageLog).toArray.toSubarray first do
    let position := fileMap.ofPosition message.pos
    if message.severity matches .error || message.fileName != (← getFileName) || position < start then
      return none
    if message.data.hasTag (· == `hasSorry) || message.isSilent || !message.caption.isEmpty then
      return none
    found := found.push {
      start := position.byteIdx - start.byteIdx
      stop := message.endPos.map fun stop => (fileMap.ofPosition stop).byteIdx - start.byteIdx
      severity := message.severity, kind := message.kind, text := ← message.data.toString }
  return some found

private def printAgain (stx : Syntax) (messages : Array BlockMessage) : CoreM Unit := do
  let fileMap ← getFileMap
  let start := (stx.getPos?.getD 0).byteIdx
  let place (offset : Nat) := fileMap.toPosition ⟨start + offset⟩
  for message in messages do
    logMessage {
      fileName := ← getFileName, pos := place message.start, endPos := message.stop.map place
      severity := message.severity, data := .tagged message.kind (.ofFormat (.text message.text)) }

/-- Everything about an elaboration that goes forwards and backwards. `Tactic.saveState` leaves out caches, traces, and numbers. -/
private structure Moment where
  core : Core.State
  meta_ : Meta.State
  term : Term.State
  tactic : Tactic.State

private def thisMoment : TacticM Moment :=
  return { core := ← getThe Core.State, meta_ := ← getThe Meta.State, term := ← getThe Term.State, tactic := ← get }

private def Moment.restore (moment : Moment) : TacticM Unit := do
  set moment.core
  set moment.meta_
  set moment.term
  set moment.tactic

/--
Runs what Lean wouldn't do here, so that Lean goes on as if nobody had done it. It has heartbeats of its own, and what it uses
never counts for the text. If it doesn't work out, everything is as before. Lean's `try` lets a timeout and the limit for recursion
through, which would then be errors of a file that Lean accepts. Only an interrupt has to go through.
-/
private def beside (keeps : Bool) (act : TacticM (Except String α)) : TacticM (Except String α) := do
  let heartbeats ← IO.getNumHeartbeats
  let before ← thisMoment
  let result ← withCurrHeartbeats <| tryCatchRuntimeEx act fun _ => return .error "given up: a limit was reached, or something failed"
  unless keeps && result matches .ok _ do
    before.restore
  IO.setNumHeartbeats heartbeats
  return result

/--
Runs something, and returns all modules whose use Lean notes meanwhile. Lean notes each only once in a branch of the file, so for
this time, the branch forgets what it had. Afterwards, everything is as without this function.
-/
private def collectUses (act : TacticM α) : TacticM (α × Array ExtraModUse) := do
  let stateOf (env : Environment) : List ExtraModUse × PHashSet ExtraModUse :=
    PersistentEnvExtension.getState (asyncMode := .local) extraModUses env
  let (oldEntries, old) := stateOf (← getEnv)
  modifyEnv (PersistentEnvExtension.modifyState (asyncMode := .local) extraModUses · fun _ => ([], {}))
  let restore : TacticM (Array ExtraModUse) := modifyGetEnv fun env =>
    let uses := (stateOf env).1.reverse
    let (again, new) := uses.partition old.contains
    -- What the file gets in the end is in a second state, which didn't forget anything and has these twice now.
    let env := PersistentEnvExtension.modifyState extraModUses env fun (entries, state) => (again.foldl List.erase entries, state)
    let state := new.foldl (fun (entries, state) use => (use :: entries, state.insert use)) (oldEntries, old)
    (uses.toArray, PersistentEnvExtension.modifyState (asyncMode := .local) extraModUses env fun _ => state)
  try
    let result ← act
    return (result, ← restore)
  catch problem =>
    discard restore
    throw problem
where
  modifyGetEnv (change : Environment → Array ExtraModUse × Environment) : TacticM (Array ExtraModUse) := do
    let (uses, env) := change (← getEnv)
    setEnv env
    return uses

/--
The goal as a closed statement, with the variables that it binds and their names in the text. Variables from `let` keep
their values in it, because a proof can use them.
-/
private def closedStatement (goal : MVarId) : MetaM (Except String (Expr × Array Expr × Array String)) := do
  let target ← instantiateMVars (← goal.getType)
  if target.hasExprMVar then
    return .error "not recordable: the goal isn't known completely"
  if !(← isProp target) then
    return .error "not recordable: the goal isn't a proposition"
  let mut locals := #[]
  let mut names := #[]
  for declaration in ← getLCtx do
    -- The theorem's own name, for recursive proofs. If the proof needs it, it can't be closed below.
    if declaration.isAuxDecl then
      continue
    locals := locals.push declaration.toExpr
    names := names.push (if declaration.userName.hasMacroScopes then "_" else declaration.userName.toString)
  let statement ← instantiateMVars (← mkForallFVars locals target (usedLetOnly := false))
  if statement.hasMVar || statement.hasFVar then
    return .error "not recordable: the context isn't known completely"
  return .ok (statement, locals, names)

/--
Replaces theorems and definitions that were added inside the block by their content, such as `match_1`. The same for
theorems that Lean has made for other blocks of the file, because they have other numbers next time.
-/
private partial def withoutNewConstants (before : Environment) (proof : Expr) : MetaM (Option Expr) := do
  let isOfOthers name := hasMadeUpName name && (before.getModuleIdxFor? name).isNone &&
    (before.findAsync? name).any (·.kind matches .thm) && !isReservedName before name
  let isNew name := !before.contains name || isOfOthers name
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

/--
Whether the proof itself names an axiom beyond those of Lean's library. `sorry` is one. Theorems of other files look
like axioms, too, where only their statement is visible.
-/
private def hasAdditionalAxiom (env : Environment) (proof : Expr) : Bool :=
  proof.getUsedConstants.any fun name => name ∉ [``propext, ``Classical.choice, ``Quot.sound] && isAxiom env name

/--
Extensions that change when Lean makes a definition for a `match` in a proof: how it is compiled, what it matches, and its
name as a namespace. Its content is in the recorded proof, and later declarations then get such definitions of their own.
-/
private def extensionsOfMatches : List Name :=
  [namespacesExt.name, Compiler.inlineAttrs.ext.name, Match.Extension.extension.name]

/-- Whether Lean made up this name, so that no text means it. -/
private def isDetail (env : Environment) (name : Name) : Bool :=
  (privateToUserName name).isInternalDetail || isReservedName env name

/-- The declarations that a block has added, from the first to the last. -/
private def addedNames (before after : Environment) : List Name :=
  let (old, new) := (before.asyncConstsMap.private, after.asyncConstsMap.private)
  (new.revList.take (new.size - old.size)).reverse.map (·.constInfo.name)

/-- Whether everything that a block has added is a detail. Later declarations could mean the others. -/
private def addsOnlyDetails (before after : Environment) : Bool :=
  (addedNames before after).all (isDetail after ·)

/-- The same for what a block says about unfolding definitions. -/
private def unfoldsOnlyDetails (before after : Environment) : Bool :=
  let stateOf (env : Environment) : NameMap ReducibilityStatus := reducibilityCoreExt.getState (asyncMode := .local) env
  let old := stateOf before
  (stateOf after).all fun name status => isDetail after name || old.find? name == some status

/--
The same for theorems that hold by definition. Lean notes that about equation theorems such as `f.eq_1` when it makes them,
also when a replay lets it make them again.
-/
private def tagsOnlyDetails (tag : TagAttribute) (before after : Environment) : Bool :=
  let stateOf (env : Environment) : NameSet := tag.ext.getState (asyncMode := .local) env
  let old := stateOf before
  (stateOf after).all fun name => isDetail after name || old.contains name

/--
Whether the state of a scoped extension is as before. `classical`, for example, opens a scope, adds an instance, and
closes the scope, which leaves the same parts in a new object.
-/
private unsafe def isSameScoped (before after : EnvExtensionState) : Bool :=
  let stackOf (state : EnvExtensionState) : ScopedEnvExtension.StateStack NonScalar NonScalar NonScalar :=
    (unsafeCast state : PersistentEnvExtensionState NonScalar (ScopedEnvExtension.StateStack NonScalar NonScalar NonScalar)).state
  let (before, after) := (stackOf before, stackOf after)
  let isSame (before after : ScopedEnvExtension.State NonScalar) :=
    ptrEq before after || ptrEq before.state after.state && before.activeScopes.toList == after.activeScopes.toList
  before.stateStack.length == after.stateStack.length
    && (before.stateStack.zip after.stateStack).all (fun (before, after) => isSame before after)
    && ptrEq before.scopedEntries.map after.scopedEntries.map
    && ptrEq before.newEntries after.newEntries

/-- The extensions of which a block has changed the state, except for the use of modules, which is recorded. -/
private def changedExtensions (before after : Environment) : IO (Array Name) := do
  let mut changed := #[]
  let states (env : Environment) := env.base.private.extensions
  let scopedExtensions ← scopedEnvExtensionsRef.get
  for extension in ← persistentEnvExtensionsRef.get do
    let index := extension.toEnvExtension.idx
    if let (some old, some new) := ((states before)[index]?, (states after)[index]?) then
      if extension.name != extraModUses.name && !extensionsOfMatches.contains extension.name then
        let isScoped := scopedExtensions.any (·.ext.name == extension.name)
        if unsafe !ptrEq old new && !(isScoped && isSameScoped old new) then
          let areDetails :=
            if extension.name == reducibilityCoreExt.name then unfoldsOnlyDetails before after
            else [defeqAttr, backwardDefeqAttr].any fun tag =>
              tag.ext.name == extension.name && tagsOnlyDetails tag before after
          if !areDetails then
            changed := changed.push extension.name
  return changed

/-- Whether the text can name something that only its elaboration finds. -/
private def hasShortNames (stx : Syntax) : TacticM Bool := do
  let isShort (part : Syntax) : Bool :=
    part.isOfKind ``Parser.Term.dotIdent || part.isOfKind ``Parser.Term.open || part.isOfKind ``Parser.Tactic.open ||
      -- Not `h.1`.
      (part.isOfKind ``Parser.Term.proj || part.isOfKind ``Parser.Term.pipeProj) && part[2].isIdent
  if (stx.find? isShort).isSome then
    return true
  (namesIn stx).anyM fun name => do
    return !name.isAtomic && ((← resolveGlobalName name).all fun (_, fields) => !fields.isEmpty)

/--
What the parts of a definition or an inductive type are: its value, or its constructors with the names of their arguments.
A file can need the same one for many blocks.
-/
private def fingerprintContent (name : Name) (info : AsyncConstantInfo) : TacticM Fingerprint := do
  let env ← getEnv
  if let some known := (← sessions.get).find? env.mainModule >>= (·.contents.find? name) then
    return known
  let print := match info.toConstantInfo with
    | .defnInfo { value, .. } => fingerprintExpr env value env.mainModule
    | .inductInfo { ctors, .. } => ctors.foldl (init := fingerprintText "constructors") fun print constructor =>
      let print := print.mix (fingerprintText (nameWithoutFile env.mainModule constructor).toString)
      (env.findAsync? constructor).elim print fun info => print.mix (fingerprintExpr env info.sig.get.type env.mainModule)
    | _ => fingerprintText "nothing"
  changeSession fun session => { session with contents := session.contents.insert name print }
  return print

/-- What a tactic can do with a constant that is only in the goal: how far it is unfolded, and its constructors. -/
private def fingerprintShape? (name : Name) (info : AsyncConstantInfo) : TacticM (Option Fingerprint) := do
  match info.kind with
  | .induct => return some (← fingerprintContent name info)
  | .defn =>
    let status := getReducibilityStatusCore (← getEnv) name
    return if status == .semireducible then none else some (fingerprintText status.toAttrString)
  | _ => return none

/-- How a constant that the text names can be used there. -/
private def fingerprintUseOf? (name : Name) (withUniverses : Bool) : TacticM (Option Fingerprint) := do
  let env ← getEnv
  let some info := env.findAsync? name | return none
  let mut print := fingerprintUse env (if withUniverses then info.sig.get.levelParams else []) info.sig.get.type
  if let some shape ← fingerprintShape? name info then
    print := print.mix shape
  if info.kind matches .defn then
    print := print.mix (← fingerprintContent name info)
  if Lean.Elab.Term.elabAsElim.hasTag env name then
    print := print.mix (fingerprintText "elab_as_elim")
  return some print

/--
Replaces proofs inside a statement by what they prove. A block beside this one can have left its proof there, which isn't
the same when it was replayed, and two proofs of one proposition are equal for Lean. What a proof proves is taken from
its place, because its own type can be written in several ways. Where it isn't known to be a proposition, everything stays:
for `Sort u`, for example, and for data such as an instance of `Decidable`. Variables stay, too.
-/
private def withoutProofs (statement : Expr) : MetaM Expr := do
  let mark (proposition : Expr) : Expr := mkApp (mkConst ``lcProof) proposition
  let pre (e : Expr) : MetaM TransformStep := do
    match e with
    | .letE name type value body nondep =>
      if value.isFVar || !(← isProp type) then
        return .continue
      return .continue (some (.letE name type (mark type) body nondep))
    | .app .. =>
      let (function, arguments) := (e.getAppFn, e.getAppArgs)
      if function.isConstOf ``lcProof then
        return .continue
      let infos := (← getFunInfoNArgs function arguments.size).paramInfo
      if !infos.any (·.isProp) then
        return .continue
      let mut type ← inferType function
      let mut others := arguments
      for argument in arguments, number in 0...* do
        unless type.isForall do
          type ← whnf type
        let .forallE _ expected rest _ := type | break
        if infos[number]?.any (·.isProp) && !argument.isFVar && (← isProp expected) then
          others := others.set! number (mark expected)
        type := rest.instantiate1 argument
      return .continue (some (mkAppN function others))
    | _ => return .continue
  -- Lean goes on as if nobody had looked. If this fails, the statement stays as it is, and at worst a search is repeated.
  let (coreState, metaState) := (← getThe Core.State, ← getThe Meta.State)
  let result ← withTheReader Core.Context ({ · with maxHeartbeats := 0 }) <|
    tryCatchRuntimeEx (transform statement pre) fun _ => pure statement
  set coreState
  set metaState
  return result

/--
The fingerprint of a goal, and of what the constants in it are for a tactic. The values of definitions aren't part of it:
otherwise, a change of one that is in most goals of a project would make nearly all recordings useless.
-/
public def fingerprintKnownGoal (statement : Expr) (names : Array String) : TacticM Fingerprint := do
  let env ← getEnv
  let statement ← withoutProofs statement
  let mut print := fingerprintGoal env statement names
  for name in statement.getUsedConstants do
    if let some info := env.findAsync? name then
      if let some shape ← fingerprintShape? name info then
        print := print.mix (fingerprintText (nameWithoutFile env.mainModule name).toString) |>.mix shape
  return print

/-- Stands for the current file in the private names of a recording, since the proof can move to another one. -/
private def thisFile : Name := `loial.thisFile

private def privateTo (module name : Name) : Bool :=
  isPrivateName name && mkPrivateNameCore module (privateToUserName name) == name

/-- Changes the names of constants, and those of structures in projections. -/
private partial def renameConstants (rename : Name → Name) (e : Expr) : Expr :=
  e.replace fun
    | .const name levels => some (.const (rename name) levels)
    | .proj type index value =>
      if rename type == type then none else some (.proj (rename type) index (renameConstants rename value))
    | _ => none

private def toRecordedName (env : Environment) (name : Name) : Name :=
  if privateTo env.mainModule name then mkPrivateNameCore thisFile (privateToUserName name) else name

/--
What was private in the file of the recording can have become public when it moved. Not so theorems that Lean derives, such as
`f.eq_1`: whether they are private depends on how this file sees `f`, and Lean makes its own ones even if an import has
the public ones.
-/
private def ofRecordedName (env : Environment) (name : Name) : Name :=
  if !privateTo thisFile name then
    name
  else
    let known := privateToUserName name
    let here := mkPrivateNameCore env.mainModule known
    if !env.contains here && !isReservedName env here && env.contains known then known else here

/-- A closed proof for these variables. A value of `let` in it is that of the variable, since the statements are the same. -/
private def applyClosed? (proof : Expr) (locals : Array Expr) : Option Expr := do
  let mut body := proof
  for _ in locals do
    match body with
    | .lam _ _ inner _ | .letE _ _ _ inner _ => body := inner
    | _ => none
  return body.instantiateRev locals

/--
Modules that only helpers of a block use, such as `foo._simp_1_1` for an argument of `simp` that led to nothing. A replay doesn't
make them, but the text needs these modules.
-/
private def usesOfHelpers (before : Environment) (proof : Expr) : CoreM (Array ExtraModUse) := do
  let env ← getEnv
  let modulesOf (e : Expr) : NameSet := e.getUsedConstants.foldl (init := {}) fun found name =>
    (env.getModuleIdxFor? name >>= (env.header.moduleNames[·]?)).elim found found.insert
  let mut found : NameSet := {}
  for name in addedNames before env do
    unless isReservedName env name do
      if let some info := env.find? name then
        found := modulesOf info.type ++ (info.value? (allowOpaque := true)).elim {} modulesOf ++ found
  let known := modulesOf proof
  return (found.toArray.filter (!known.contains ·)).map ({ module := ·, isExported := false, isMeta := false })

/-- The places of the words in a text, from the first to the last. -/
private partial def wordsIn (found : Array (Nat × Nat)) : Syntax → Array (Nat × Nat)
  | .node _ _ parts => parts.foldl wordsIn found
  | .missing => found
  | word => match word.getPos?, word.getTailPos? with
    | some start, some stop => found.push (start.byteIdx, stop.byteIdx)
    | _, _ => found

/-- The name that Lean's `.ilean` file has for a note about a constant. -/
private def constantOf? : Info → Option Name
  | .ofTermInfo { expr := .const name _, .. } => some name
  | .ofFieldInfo { projName, .. } => some projName
  | .ofOptionInfo { declName, .. } => some declName
  | .ofDocElabInfo { name, .. } => some name
  | _ => none

/--
Notes for the `.ilean` file what a replayed block names. A place is the number of a word, or two numbers and distances from the
starts of these words, for a part of a word or for several.
-/
private def noteNames (stx : Syntax) (names : Array Json) : TacticM Unit := do
  let env ← getEnv
  let words := wordsIn #[] stx
  for entry in names do
    let .ok entry := entry.getArr? | continue
    let some (.ok name) := entry[0]?.map nameOfJson | continue
    let name := ofRecordedName env name
    for place in entry.extract 1 do
      let place? := match place.getNat?, fromJson? (α := Nat × Nat × Nat × Nat) place with
        | .ok number, _ => words[number]?
        | _, .ok (first, before, last, after) => do
          let (start, stop) := (← words[first]?, ← words[last]?)
          return (min (start.1 + before) start.2, min (stop.1 + after) stop.2)
        | _, _ => none
      let some (start, stop) := place? | continue
      let nothing : Substring.Raw := "".toRawSubstring
      let ident := .ident (.original nothing ⟨start⟩ nothing ⟨stop⟩) nothing name []
      -- Of all notes with a name, this one says the least besides, so that no linter takes it for more.
      pushInfoLeaf (.ofOptionInfo { stx := ident, optionName := name, declName := name })

private def addUses (uses : Array ModuleUse) : TacticM Unit := do
  for use in uses do
    let use := { use with }
    if !(extraModUses.getState (asyncMode := .local) (← getEnv)).contains use then
      modifyEnv (extraModUses.addEntry · use)

private def replay (stx : Syntax) (goal : MVarId) (locals : Array Expr) (recording : Recording) : TacticM (Except String Unit) := do
  let [effects, proof] := recording.text.splitOn "\n" | return .error "not replayed: the recording is broken"
  let effects : Except String Effects := Json.parse effects >>= fromJson?
  let .ok { uses, messages, derived, named, names } := effects
    | return .error "not replayed: recorded by an earlier version"
  let .ok derived := derived.mapM nameOfJson | return .error "not replayed: the recording is broken"
  let .ok proof := proofOfText proof | return .error "not replayed: the recording is broken"
  let derived := derived.map (ofRecordedName (← getEnv))
  let proof := renameConstants (ofRecordedName (← getEnv)) proof
  for (name, print) in named do
    let .ok name := nameOfJson name | return .error "not replayed: the recording is broken"
    if (← fingerprintUseOf? (ofRecordedName (← getEnv) name) true).map toString != some print then
      return .error "not replayed: something that the text names is used in another way now"
  for name in derived ++ proof.getUsedConstants do
    if !(← getEnv).contains name && isReservedName (← getEnv) name then
      try executeReservedNameAction name catch _ => pure ()
  let env ← getEnv
  if let some name := (derived ++ proof.getUsedConstants).find? (!env.contains ·) then
    return .error s!"not replayed: the proof uses {name}, which is gone"
  if hasAdditionalAxiom env proof then
    return .error "not replayed: the proof uses an additional axiom"
  if uses.any (env.getModuleIdx? ·.module |>.isNone) then
    return .error "not replayed: a module that the proof uses isn't imported"
  let some proof := applyClosed? proof locals | return .error "not replayed: the recording is broken"
  goal.assign proof
  addUses uses
  noteNames stx (names.getD #[])
  printAgain stx messages
  return .ok ()

/-- Goes through all that Lean has noted for a text. Returns `none` if a part is missing. -/
private partial def foldNotes (assignment : PersistentHashMap MVarId InfoTree) (step : σ → Info → σ) (found : σ) :
    InfoTree → Option σ
  | .context _ tree => foldNotes assignment step found tree
  | .hole id => assignment.find? id >>= foldNotes assignment step found
  | .node info trees => trees.foldlM (foldNotes assignment step) (step found info)

/-- The constants that a text names, as `noteNames` reads them. `first` is the number of notes that Lean had made before. -/
private def namesOf (stx : Syntax) (first : Nat) : TacticM (Except String (Array Json)) := do
  let { enabled, trees, assignment, .. } ← getInfoState
  if !enabled then
    return .error "not recorded: Lean doesn't note what the text names"
  let step (found : Array (Name × Nat × Nat)) (info : Info) : Array (Name × Nat × Nat) :=
    match constantOf? info, info.stx.getHeadInfo, info.stx.getPos?, info.stx.getTailPos? with
    | some name, .original .., some start, some stop => found.push (name, start.byteIdx, stop.byteIdx)
    | _, _, _, _ => found
  let some found := (trees.toArray.extract first).foldlM (foldNotes assignment step) #[]
    | return .error "not recorded: Lean hasn't noted all of what the text names"
  let words := wordsIn #[] stx
  let numbers : Std.HashMap (Nat × Nat) Nat := (words.mapIdx fun number word => (word, number)).foldl (init := {})
    fun numbers (word, number) => numbers.insert word number
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut placesOf : NameMap (Array Json) := {}
  for (name, start, stop) in found do
    let place? : Option Json := match numbers[(start, stop)]? with
      | some number => some number
      | none => do
        let first ← words.findIdx? fun word => word.1 ≤ start && start < word.2
        let last ← words.findIdx? fun word => word.1 < stop && stop ≤ word.2
        return toJson (first, start - words[first]!.1, last, stop - words[last]!.1)
    let some place := place? | continue
    let places := placesOf.find? name
    if places.isNone then
      names := names.push name
    if !(places.getD #[]).contains place then
      placesOf := placesOf.insert name ((places.getD #[]).push place)
  return .ok <| names.map fun name =>
    .arr (#[nameToJson (toRecordedName env name)] ++ (placesOf.find? name).getD #[])

/-- What short names in the text stand for. `first` is the number of notes that Lean had made before. -/
private def shortNamesOf (stx : Syntax) (first : Nat) : TacticM (Except String (Array (Name × String))) := do
  if !(← hasShortNames stx) then
    return .ok #[]
  let { enabled, trees, assignment, .. } ← getInfoState
  let addHead (found : NameSet) (info : Info) : NameSet := match info with
    | .ofTermInfo { expr, .. } => match expr.getAppFn.consumeMData with
      | .const name _ => found.insert name
      | _ => found
    | _ => found
  let some heads := (trees.toArray.extract first).foldlM (foldNotes assignment addHead) ({} : NameSet)
    | return .error "not recorded: Lean hasn't noted all of what the text names"
  if !enabled then
    return .error "not recorded: Lean doesn't note what the text names"
  let words := (namesIn stx).foldl (init := ({} : NameSet)) fun words name =>
    name.components.foldl (init := words) (·.insert ·)
  let isNamed (name : Name) : Bool := match privateToUserName name with
    | .str _ last => words.contains (.mkSimple last)
    | _ => false
  let mut named := #[]
  for name in heads do
    if isNamed name then
      if let some print ← fingerprintUseOf? name true then
        named := named.push (name, toString print)
  return .ok named

/--
The equation theorems that Lean has looked up for the block and found in an import. A later version of the file may not have
that import, and then a search would derive them.
-/
private def equationsFromImports (before after : Environment) : Array Name :=
  let stateOf (env : Environment) : PHashMap Name Name := (Lean.Meta.eqnsExt.getState env).mapInv
  let old := stateOf before
  let found := (stateOf after).foldl (init := #[]) fun found name _ =>
    if !old.contains name && (after.getModuleIdxFor? name).isSome then found.push name else found
  found.qsort Name.quickLt

/-- The text of a recording, or why there is none. -/
private def record (stx : Syntax) (goal : MVarId) (locals : Array Expr) (before : Environment)
    (messages : Array BlockMessage) (uses : Array ExtraModUse) (names : Array Json) (firstNote : Nat) :
    TacticM (Except String String) := do
  let proof ← instantiateMVars (.mvar goal)
  if proof.hasExprMVar then
    return .error "not recorded: the proof isn't complete"
  let some proof ← withoutNewConstants before proof | return .error "not recorded: the block adds more than theorems and definitions"
  -- A replay puts today's variables in, so what their types and values are needn't be recorded.
  let proof := locals.foldl (init := proof.abstract locals) fun body _ => .lam `x (.sort 0) body .default
  if proof.hasFVar then
    return .error "not recorded: the proof isn't closed"
  if hasAdditionalAxiom before proof then
    return .error "not recorded: the proof uses `sorry` or an additional axiom"
  if !addsOnlyDetails before (← getEnv) then
    return .error "not recorded: the block adds a declaration with a name of its own"
  let changed ← changedExtensions before (← getEnv)
  if !changed.isEmpty then
    return .error s!"not recorded: the block changes {changed}"
  let uses := (uses ++ (← usesOfHelpers before proof)).map fun use => { use with : ModuleUse }
  let derived := (addedNames before (← getEnv)).toArray.filter (isReservedName (← getEnv) ·) ++
    equationsFromImports before (← getEnv)
  let named ← match ← shortNamesOf stx firstNote with
    | .ok named => pure named
    | .error reason => return .error reason
  let effects : Effects := {
    uses, messages, names, derived := derived.map (nameToJson <| toRecordedName before ·)
    named := named.map fun (name, print) => (nameToJson (toRecordedName before name), print) }
  return (← proofToText (renameConstants (toRecordedName before) proof) |> pure).map ((toJson effects).compress ++ "\n" ++ ·)

/--
The fingerprint of a block: its text, what gives it its meaning, what the names in it stand for, and the options. If the text would mean something
else today, or if a name is gone, it is another block.
-/
private def fingerprintTactic (stx : Syntax) : TacticM Fingerprint := do
  let mut print := (← fingerprintSurroundings stx).mix (fingerprintSyntax stx)
  let levels ← Term.getLevelNames
  let namesUniverses := (stx.find? (·.isOfKind ``Parser.Term.explicitUniv)).isSome
  for name in namesIn stx do
    if levels.contains name then
      print := print.mix (fingerprintText s!"universe {name}")
    for (constant, fields) in ← resolveGlobalName name do
      print := print.mix (fingerprintText s!"{nameWithoutFile (← getEnv).mainModule constant} {fields}")
      if let some use ← fingerprintUseOf? constant namesUniverses then
        print := print.mix use
  let mut options := #[]
  for (name, value) in ← getOptions do
    if name == internal.cmdlineSnapshots.name then
      -- It only says what Lean keeps in memory, and a process that stays keeps more.
      options := options.push s!"{name}=true"
    else if name ∉ [insideTheorem, commandStart, insideBlock] then
      options := options.push s!"{name}={value}"
  return print.mix (fingerprintText (" ".intercalate (options.qsort (· < ·)).toList))

/-- The fingerprints of a goal and of a text for it, and the variables of the goal. -/
private def describe (stx : Syntax) (goal : MVarId) : TacticM (Except String (String × Fingerprint × Array Expr)) := do
  match ← goal.withContext (closedStatement goal) with
  | .ok (statement, locals, names) =>
    return .ok (toString (← fingerprintKnownGoal statement names), ← fingerprintTactic stx, locals)
  | .error reason => return .error reason

/-- Stands for no goals. -/
public def nothingLeft : String := "".pushn '0' 32

private def addBlock (stx : Syntax) (content : Nat ⊕ Recording) : TacticM Unit :=
  changeSession fun s => { s with blocks := s.blocks.push { position := stx.getPos?.getD 0, stop := stx.getTailPos?.getD 0, content } }

private def countReason (reason : String) : TacticM Unit :=
  changeSession fun s => { s with reasons := s.reasons.alter reason (some <| ·.getD 0 + 1) }

/--
Whether blocks are recorded as a whole, with their finished proofs. Otherwise, and for blocks where that isn't possible,
single searches are recorded, as `ShortForm.lean` says.
-/
public initialize recordsProofs : IO.Ref Bool ← IO.mkRef true

/-- Runs in place of Lean's elaborator for a sequence of tactics. -/
private def runBlock : Tactic := fun stx => do
  takePlace
  unless ← recordsProofs.get do
    throwUnsupportedSyntax
  let some current := (← sessions.get).find? (← getEnv).mainModule | throwUnsupportedSyntax
  if (← getOptions).getBool insideBlock then
    throwUnsupportedSyntax
  -- It can prove something else without a change of its text.
  if (stx.find? (·.isOfKind ``includeStr)).isSome then
    throwUnsupportedSyntax
  let [goal] ← getGoals | throwUnsupportedSyntax
  let options ← getOptions
  let replaysOnly := current.replaysOnly?.isSome
  if replaysOnly && !options.contains insideTheorem then
    throwUnsupportedSyntax
  if !isInProof stx options || debug.skipKernelTC.get options then
    countReason "not recordable: not in the proof of a plain theorem that the kernel checks"
    throwUnsupportedSyntax
  let start ← IO.monoNanosNow
  let before ← getEnv
  let (goalText, tacticText, locals) ← match ← beside (keeps := true) (describe stx goal) with
    | .ok (goalText, tactic, locals) => pure (goalText, toString tactic, locals)
    | .error reason => countReason reason; throwUnsupportedSyntax
  let declaration := ((← Term.getDeclName?).getD .anonymous).toString
  let candidates := current.known[(goalText, tacticText)]?.getD []
  let (sameTheorem, others) := candidates.partition (·.2.declaration == declaration)
  let candidates := sameTheorem ++ others
  if candidates.isEmpty then
    countReason "searched: no recording for this goal and text"
  for (number, recording) in candidates.filter (·.2.kind == .proof) do
    match ← beside (keeps := true) (goal.withContext (replay stx goal locals recording)) with
    | .ok () =>
      addBlock stx (.inl number)
      setGoals []
      let microseconds := ((← IO.monoNanosNow) - start) / 1000
      changeSession fun s => { s with replayMicroseconds := s.replayMicroseconds + microseconds }
      if replaysOnly then
        if let some name ← Term.getDeclName? then
          reusedProofs.modify (·.push name)
      return
    | .error reason => countReason reason
  if replaysOnly then
    throwUnsupportedSyntax
  let start ← IO.monoNanosNow
  let messages := (← Core.getMessageLog).toArray.size
  let traces := (← getTraceState).traces.size
  let notes := (← getInfoTrees).size
  -- With snapshots for an editor, the messages would go there, and couldn't be counted.
  let heartbeats ← IO.getNumHeartbeats
  let ((), uses) ← try collectUses <|
      Term.withoutTacticIncrementality true <| withOptions (·.setBool insideBlock true) (evalTacticSeq stx)
    catch problem =>
      -- Now Lean runs the block in its own way, from the start.
      IO.setNumHeartbeats heartbeats
      throw problem
  let microseconds := ((← IO.monoNanosNow) - start) / 1000
  unless (← getUnsolvedGoals).isEmpty do
    countReason "not recorded: goals are left"
    return
  -- `trace "..."` becomes a message only at the end of the command.
  let hasTraces := (← getTraceState).traces.size != traces
  let recorded ← beside (keeps := false) do
    let some messages ← if hasTraces then pure none else newMessages stx messages
      | return .error "not recorded: the block has messages that can't be kept"
    match ← namesOf stx notes with
    | .ok names => goal.withContext (record stx goal locals before messages uses names notes)
    | .error reason => return .error reason
  match recorded with
  | .ok text =>
    addBlock stx (.inr { declaration, goal := goalText, tactic := tacticText, text, microseconds, kind := .proof, remaining := nothingLeft })
  | .error reason => countReason reason

/--
Lean asks the elaborators of a kind from the newest to the oldest, and `throwUnsupportedSyntax` passes the block on to
Lean's own one. Entries that are built in aren't written to compiled files.
-/
initialize
  tacticElabAttribute.addBuiltin ``Lean.Parser.Tactic.tacticSeq `Loial.runBlock runBlock

end Loial
