module

public import LoialWorker.Fingerprint
public import LoialWorker.Imports
import all Lean.Environment
import all Lean.Util.CollectAxioms
import Lean.Data.Json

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

/--
The declarations of a compiled file with their fingerprints and axioms, and how many entries each extension has.
Declarations whose names Lean has made up aren't listed: they count by their content where they are used.
-/
public def factsOf (env : Environment) (olean : System.FilePath) : IO Json := do
  let parts := #[olean, olean.addExtension "server", olean.addExtension "private"]
  let parts ← parts.filterM (·.pathExists)
  let read ← readModuleDataParts parts
  let some (data, _) := read.back? | throw <| IO.userError s!"{olean} is empty"
  let env := env.setExporting false
  let locals := data.constants.foldl (init := ({} : NameMap ConstantInfo)) fun map info => map.insert info.name info
  let find (name : Name) := (locals.find? name).or (env.find? name)
  let search : AxiomSearch :=
    { local? := locals, env, known := exportedAxiomsExt.getState (asyncMode := .mainOnly) env }
  let mut prints : State := {}
  let mut axioms : NameMap NameSet := {}
  let mut facts : Array (String × Json) := #[]
  for info in data.constants do
    if hasMadeUpName info.name then
      continue
    let (print, newPrints) := (fingerprintConstant info).run prints |>.run find
    prints := newPrints
    let (used, newAxioms) := (search.find info.name).run axioms
    axioms := newAxioms
    facts := facts.push (info.name.toString, json% [ $(toString print), $(used.toArray.map toString |>.qsort (· < ·)) ])
  let entries := data.entries.filterMap fun (name, entries) =>
    if entries.isEmpty then none else some (name.toString, toJson entries.size)
  return json% { "declarations": $(Json.mkObj facts.toList), "entries": $(Json.mkObj entries.toList) }

end Loial
