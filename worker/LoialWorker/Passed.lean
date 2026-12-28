module

public import Lean.CoreM
import all Lean.Environment
import all Lean.AddDecl
import LoialWorker.Versions
import Lean.PrivateName

/-!
# Proofs that have passed the kernel

`loial check` checks a file again and again while someone edits it, and most of its proofs are reused. The kernel needn't
check such a proof twice, if nothing has changed that it could notice.

Lean gives every theorem to the kernel in a way that can't be changed for a single one. So while the command of `foo` runs, a
reused proof is a theorem of its own, `foo._loialProof`, and `foo` only names it. The kernel checks `foo` as always. The other
theorem is one that Loial adds itself. After the command, `foo` gets the proof itself, and the other theorem is gone, so that
nothing below can see a difference. No code of the user runs in between: a theorem with attributes takes the usual way.

Loial leaves out the check of `foo._loialProof` if

- this process has seen the kernel accept a theorem with the same name, universe parameters, statement, and proof,
- everything that these name in the file says the same, with everything that those name, and so on. This includes the
  proofs of other theorems, because the kernel can unfold them,
- the constants from imported files are the same table in memory, and
- the limits of the kernel are the same.

All of this is compared in full, without hashes. What the kernel accepted is known only to the process that has asked it, so
there is no file that could be damaged, edited, or brought from elsewhere, and another version of Lean or Loial starts with
nothing. A build doesn't come here.
-/

namespace Loial
open Lean

/-- A proof that the kernel has accepted, with the limits that it had. -/
private structure Passed where
  proof : TheoremVal
  maxHeartbeats : Nat
  maxRecDepth : USize

/-- What the kernel has accepted in one version of a file. -/
public structure PassedProofs where
  /-- All constants that the kernel knew at the end of this version. -/
  private constants : ConstMap
  /-- By the names of the theorems that have these proofs. -/
  private proofs : NameMap Passed

/-- One check of a file that someone edits. -/
public structure PassingSession where
  /-- It also tells this check from others. -/
  private text : String
  private earlier : Option PassedProofs
  /-- Proofs that the kernel has accepted in this check, and those that it wasn't asked about. -/
  private accepted : IO.Ref (Array Passed)
  private skipped : IO.Ref (Array Passed)
  /-- Constants of the file that say the same as in the earlier version, with everything that they name. -/
  private same : IO.Ref NameSet

private initialize currentSession : IO.Ref (Option PassingSession) ← IO.mkRef none

public def forgetSession : BaseIO Unit := currentSession.set none

/-- `start` is the environment after the imports. -/
public def startPassing (text : String) (start : Environment) (earlier : Option PassedProofs) : IO PassingSession := do
  -- The kernel knows some constants by their names, such as `Nat.add`. A file without `Init` could define them itself. And an
  -- older Lean could run compiled code, which these comparisons don't see.
  let isUsual := start.header.moduleNames.contains `Init && !start.contains `Lean.reduceBool
  let session : PassingSession := {
    text, earlier := earlier.filter fun _ => isUsual
    accepted := ← IO.mkRef #[], skipped := ← IO.mkRef #[], same := ← IO.mkRef {} }
  currentSession.set (some session)
  return session

private def isSameObject (left right : α) : Bool :=
  unsafe ptrAddrUnsafe left == ptrAddrUnsafe right

/-- What the kernel can look at from a constant. -/
private def namedBy (info : ConstantInfo) : Array Name :=
  let inType := info.type.getUsedConstants
  match info with
  | .defnInfo { value, .. } | .thmInfo { value, .. } | .opaqueInfo { value, .. } => inType ++ value.getUsedConstants
  | .inductInfo { ctors, all, .. } => inType ++ ctors ++ all
  | .ctorInfo { induct, .. } => inType.push induct
  | .recInfo { all, rules, .. } =>
    rules.foldl (init := inType ++ all) fun names rule => names.push rule.ctor ++ rule.rhs.getUsedConstants
  | .axiomInfo _ | .quotInfo _ => inType

/--
Whether constants say the same in two versions of a file, with everything that they name. `known` are some that do, and the
result has more of them. The versions have to see the same imports.
-/
private partial def sayTheSame? (before now : ConstMap) (known : NameSet) (names : Array Name) : Option NameSet := do
  let mut known := known
  let mut left := names
  while !left.isEmpty do
    let some name := left.back? | break
    left := left.pop
    if known.contains name then
      continue
    known := known.insert name
    match before.map₂.find? name, now.map₂.find? name with
    -- Both are the constant from an import.
    | none, none => pure ()
    | some old, some new =>
      -- The kernel makes a new object whenever it adds a constant, and what this names was there before.
      unless isSameObject old new do
        -- This compares all fields. Only names and kinds of bound variables are left out, which the kernel doesn't look at.
        guard (old == new)
        left := left ++ namedBy new
    | _, _ => failure
  return known

private def isSameProof (left right : TheoremVal) : Bool :=
  left.name == right.name && left.levelParams == right.levelParams && left.type == right.type && left.value == right.value

/-- Whether the kernel has accepted this proof before, and would see nothing new. -/
private def PassingSession.knows (session : PassingSession) (now : ConstMap) (asked : Passed) : BaseIO Bool := do
  let some earlier := session.earlier | return false
  let some passed := earlier.proofs.find? asked.proof.name.getPrefix | return false
  unless isSameObject earlier.constants.map₁ now.map₁ && isSameProof passed.proof asked.proof &&
      passed.maxHeartbeats == asked.maxHeartbeats && passed.maxRecDepth == asked.maxRecDepth do
    return false
  let names := asked.proof.type.getUsedConstants ++ asked.proof.value.getUsedConstants
  let some same := sayTheSame? earlier.constants now (← session.same.get) names | return false
  session.same.set same
  return true

/-- The name of the theorem that holds a reused proof while its command runs. -/
private def nameOfReusedProof (name : Name) : Name :=
  .str name "_loialProof"

/--
Adds a reused proof as a theorem of its own, in the way of `Lean.addDecl`. If it can't, for example because the name is taken,
the caller has to give the proof to Lean as it is. The result names the new theorem.
-/
public def addReusedProof (levelParams : List Name) (theoremName : Name) (type value : Expr) : CoreM (Option Expr) := do
  let name := nameOfReusedProof theoremName
  let some session ← currentSession.get | return none
  let options ← getOptions
  -- A check that was stopped can still run for a moment. And the user can have switched the kernel off.
  if !isSameObject session.text (← getFileMap).source || debug.skipKernelTC.get options ||
      (← getEnv).containsOnBranch name then
    return none
  let mut proof : TheoremVal := { name, levelParams, type, value }
  -- The same objects are faster to compare the next time.
  if let some passed := session.earlier.bind (·.proofs.find? theoremName) then
    if isSameProof passed.proof proof then
      proof := passed.proof
  let asked : Passed := {
    proof, maxHeartbeats := Core.getMaxHeartbeats options, maxRecDepth := kernelDepth options }
  let before := (← getEnv).checked
  let async ← (← getEnv).addConstAsync (reportExts := false) name .thm (exportedKind? := none)
  async.commitConst async.asyncEnv (some (.thmInfo proof))
  setEnv async.mainEnv
  let add : CoreM Unit := do
    setEnv async.asyncEnv
    try
      let env ← getEnv
      let isKnown ← session.knows env.checked.get.constants asked
      let result := env.addDeclCore asked.maxHeartbeats.toUSize asked.maxRecDepth (.thmDecl proof)
        (← read).cancelTk? (doCheck := !isKnown)
      setEnv (← ofExceptKernelException result)
      if isKnown then
        session.skipped.modify (·.push asked)
      else
        session.accepted.modify (·.push asked)
    finally
      async.commitCheckEnv (← getEnv)
  if Elab.async.get options then
    let cancelTk ← IO.CancelToken.new
    let act ← Core.wrapAsyncAsSnapshot (cancelTk? := cancelTk) fun _ => add
    let task ← BaseIO.mapTask act before
    Core.logSnapshotTask { stx? := none, reportingRange := .skip, task, cancelTk? := cancelTk }
  else
    try add finally setEnv async.mainEnv
  return some (.const name (levelParams.map .param))

/-- The theorem `plain` with the proof that `held` has, if it only names this. -/
private def withProofOf (plain held : TheoremVal) : Option TheoremVal := do
  let rec strip (e : Expr) (count : Nat) : Expr × Nat := match e with
    | .lam _ _ body _ => strip body (count + 1)
    | _ => (e, count)
  let (body, count) := strip plain.value 0
  let arguments := (Array.range count).map fun index => Expr.bvar (count - 1 - index)
  guard (body == mkAppN (.const held.name (held.levelParams.map .param)) arguments)
  return { plain with value := held.value }

private def constWithoutHolder (const : AsyncConst) : AsyncConst :=
  if !(const.constInfo.kind matches .thm) then
    const
  else
    let nested := const.aconsts
    let changed := const.constInfo.constInfo.bind (sync := true) fun info => nested.map (sync := true) fun nested => do
      let .thmInfo proof := info | none
      let held ← nested.find? (nameOfReusedProof info.name)
      let .thmInfo held := held.constInfo.constInfo.get | none
      withProofOf proof held
    { const with
      constInfo := { const.constInfo with
        constInfo := const.constInfo.constInfo.bind (sync := true) fun info => changed.map (sync := true) fun changed =>
          changed.elim info .thmInfo }
      aconstsImpl := const.aconstsImpl.bind (sync := true) fun nested => changed.map (sync := true) fun changed =>
        if changed.isSome then .mk (α := AsyncConsts) default else nested }

private def constsWithoutHolders (consts : AsyncConsts) (newOnes : Nat) : AsyncConsts :=
  let new := (consts.revList.take newOnes).map constWithoutHolder
  { consts with
    revList := new ++ consts.revList.drop newOnes
    map := new.foldl (init := consts.map) fun map const => map.insert const.constInfo.name const
    normalizedTrie := new.foldl (init := consts.normalizedTrie) fun trie const =>
      trie.insert (privateToUserName const.constInfo.name) const }

/--
After a command, gives its theorem the reused proof itself, for the elaborator and for the kernel. The kernel has accepted that
the theorem follows from `foo._loialProof`, and this one with its proof, now or before.
-/
public def withoutHolders (before after : Environment) : Environment :=
  let new (consts : Environment → AsyncConsts) : Nat := (consts after).size - (consts before).size
  let names := (after.asyncConstsMap.private.revList.take (new (·.asyncConstsMap.private))).map (·.constInfo.name)
  { after with
    asyncConstsMap := {
      «private» := constsWithoutHolders after.asyncConstsMap.private (new (·.asyncConstsMap.private))
      «public» := constsWithoutHolders after.asyncConstsMap.public (new (·.asyncConstsMap.public)) }
    checked := after.checked.map (sync := true) fun kernel => names.foldl (init := kernel) fun kernel name =>
      let known := kernel.constants.map₂
      match known.find? name, known.find? (nameOfReusedProof name) with
      | some (.thmInfo proof), some (.thmInfo held) => match withProofOf proof held with
        | some proof =>
          { kernel with constants := { kernel.constants with
              map₂ := (known.erase held.name).insert name (.thmInfo proof) } }
        | none => kernel
      | _, _ => kernel }

/-- The theorems whose reused proofs the kernel wasn't asked about in this check. -/
public def PassingSession.skippedTheorems (session : PassingSession) : BaseIO (Array Name) :=
  return (← session.skipped.get).map (·.proof.name.getPrefix)

/-- What the kernel has accepted, after all commands are finished. `env` is the last environment. -/
public def PassingSession.finish (session : PassingSession) (env : Environment) : IO PassedProofs := do
  currentSession.set none
  let constants := env.checked.get.constants
  let isThere (name : Name) (passed : Passed) := match constants.map₂.find? name with
    | some (.thmInfo proof) => isSameObject proof.value passed.proof.value
    | _ => false
  let mut proofs : NameMap Passed := {}
  -- Those of commands before the edit, which didn't run again.
  if let some earlier := session.earlier then
    if isSameObject earlier.constants.map₁ constants.map₁ then
      for (name, passed) in earlier.proofs do
        if let (some old, some new) := (earlier.constants.map₂.find? name, constants.map₂.find? name) then
          if isSameObject old new then
            proofs := proofs.insert name passed
  for passed in (← session.accepted.get) ++ (← session.skipped.get) do
    let name := passed.proof.name.getPrefix
    if isThere name passed then
      proofs := proofs.insert name passed
  return { constants, proofs }

end Loial
