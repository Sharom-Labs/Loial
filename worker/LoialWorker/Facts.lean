module

public import LoialWorker.Fingerprint
public import LoialWorker.Imports
import all Lean.Environment
import all Lean.Util.CollectAxioms
import Lean.Data.Json
import Lean.ReservedNameAction
import Lean.PrivateName
import Lean.DeclarationRange
import all Lean.DeclarationRange

/-!
# What a compiled file says

Two builds agree if every declaration has the same statement, definitions have the same values, and nothing rests on
other axioms. Proofs may differ.
-/

namespace Loial
open Lean

private structure AxiomSearch where
  local? : NameMap ConstantInfo
  env : Environment
  known : ExportedAxiomsState

private partial def AxiomSearch.find (search : AxiomSearch) (name : Name) : StateM (NameMap NameSet) NameSet := do
  if let some found := (← get).find? name then
    return found
  modify (·.insert name {})
  let found ← match search.local?.find? name with
    | none =>
      match search.known.find? search.env name with
      | some axioms => pure <| axioms.foldl (·.insert ·) {}
      -- Not exported, so it comes from an `import all`, and its content is there.
      | none => (search.env.find? name).elim (pure {}) ofConstant
    | some info => ofConstant info
  modify (·.insert name found)
  return found
where
  ofConstant (info : ConstantInfo) : StateM (NameMap NameSet) NameSet := do
    let mut found : NameSet := if info matches .axiomInfo _ then ({} : NameSet).insert info.name else {}
    for used in info.getUsedConstantsAsSet do
      found := found ∪ (← search.find used)
    return found

/-- The axioms beyond those of Lean's library on which the declarations of the current file rest. `sorryAx` is one. -/
public def additionalAxioms (env : Environment) : Array (Name × Array Name) := Id.run do
  let env := env.setExporting false
  let locals := env.checked.get.constants.map₂
  let search : AxiomSearch := {
    local? := locals.foldl (init := {}) fun map name info => map.insert name info
    env, known := exportedAxiomsExt.getState (asyncMode := .sync) env }
  let mut axioms : NameMap NameSet := {}
  let mut found := #[]
  for (name, _) in locals.toList do
    let (used, newAxioms) := (search.find name).run axioms
    axioms := newAxioms
    let used := used.toArray.filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    if !used.isEmpty && !hasMadeUpName name then
      found := found.push (name, used.qsort Name.lt)
  return found.qsort fun left right => Name.lt left.1 right.1

/--
The declarations of a compiled file with their fingerprints and axioms, and how many entries each extension has.
Declarations without a place in the source are only counted: Lean has added them, such as `foo.match_1` or, once a
tactic asks for it, `foo.eq_def`. Their content counts where they are used.
-/
public structure Facts where
  /-- For each declaration, its fingerprint and the axioms that it rests on. -/
  public declarations : Std.HashMap Name (String × Array Name) := {}
  public entries : Array (String × Nat) := #[]
  public leftOut : Nat := 0

public def factsOf (env : Environment) (data : ModuleData) : Facts := Id.run do
  let env := env.setExporting false
  let locals := data.constants.foldl (init := ({} : NameMap ConstantInfo)) fun map info => map.insert info.name info
  let find (name : Name) := (locals.find? name).or (env.find? name)
  let search : AxiomSearch :=
    { local? := locals, env, known := exportedAxiomsExt.getState (asyncMode := .mainOnly) env }
  let mut prints : State := {}
  let mut axioms : NameMap NameSet := {}
  let mut facts : Std.HashMap Name (String × Array Name) := {}
  let mut leftOut := 0
  let hasPlace := data.entries.foldl (init := ({} : NameSet)) fun names (name, entries) =>
    if name != ``declRangeExt then names
    else (unsafe unsafeCast entries : Array (Name × DeclarationRanges)).foldl (init := names) (·.insert ·.1)
  for info in data.constants do
    if !hasPlace.contains info.name && (hasMadeUpName info.name || isReservedName env (privateToUserName info.name) || isReservedName env info.name) then
      leftOut := leftOut + 1
      continue
    let (print, newPrints) := (fingerprintConstant info).run prints |>.run find
    prints := newPrints
    let (used, newAxioms) := (search.find info.name).run axioms
    axioms := newAxioms
    facts := facts.insert info.name (toString print, used.toArray.qsort Name.lt)
  let entries := data.entries.filterMap fun (name, entries) =>
    if entries.isEmpty then none else some (name.toString, entries.size)
  return { declarations := facts, entries, leftOut }

/-- The facts of a compiled file. -/
public def factsOfFile (env : Environment) (olean : System.FilePath) : IO Json := do
  let parts := #[olean, olean.addExtension "server", olean.addExtension "private"]
  let read ← readModuleDataParts (← parts.filterM (·.pathExists))
  let some (data, _) := read.back? | throw <| IO.userError s!"{olean} is empty"
  let facts := factsOf env data
  let declarations := facts.declarations.toList.map fun (name, print, axioms) =>
    (name.toString, json% [ $(print), $(axioms.map toString) ])
  let entries := facts.entries.toList.map fun (name, count) => (name, toJson count)
  return json% { "declarations": $(Json.mkObj declarations), "entries": $(Json.mkObj entries), "leftOut": $(facts.leftOut) }

end Loial
