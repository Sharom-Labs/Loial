module

public import Lean.Environment
import all Lean.Environment
import all Lean.Compiler.InitAttr
import Lean.Compiler.InitAttr

/-!
# What imports leave behind in the process

Initializers of imported modules run once per process, and they change tables that all files share: options, attributes,
handlers for `deriving`, even elaborators for built-in syntax. In a process of its own, a file sees only what its own
imports have registered. So a worker may check a file only if everything that was initialized here is among the file's
imports.

Initializers also create references that running code can change later. Such a change would reach the next file, so
the worker compares the references with what they were, and refuses files that could notice.
-/

namespace Loial
open Lean

private def hasInitializers (data : ModuleData) : Bool :=
  data.entries.any fun (name, entries) => name == `Lean.regularInitAttr && !entries.isEmpty

/-- Whether the module has any initializers that this kind of import can see. -/
private def hasVisibleInitializers (mod : ImportedModule) : Bool :=
  [mod.mainModule?, mod.irData? false].any (·.any hasInitializers)

/--
How many of a module's initializers Lean runs for an import: none (0), those marked with `meta` (1), or all (2). See
`runInitAttrForMod`.
-/
private def initializerLevel (mod : ImportedModule) : Nat :=
  if !hasVisibleInitializers mod then 0
  else if mod.irPhases != .runtime then 2
  else if mod.publicModule?.any hasInitializers then 1
  else 0

/-- The modules whose initializers have run in this process, with their levels. -/
private initialize initialized : IO.Ref (NameMap Nat) ← IO.mkRef {}

/-- Of modules in the order of their names, the levels that aren't 0. Files with the same list can share a process. -/
private def levelsOf (modules : Array ImportedModule) : NameMap Nat :=
  modules.foldl (init := {}) fun levels mod =>
    let level := initializerLevel mod
    if level == 0 then levels else levels.insert mod.module level

/-- Whether a process with these initializers has nothing that a file with the others wouldn't have. -/
public def isWithin (few many : NameMap Nat) : Bool :=
  few.all fun mod level => (many.find? mod).any (level ≤ ·)

/-- A reference that an initializer has created. -/
private structure Reference where
  module : Name
  name : Name
  ref : IO.Ref NonScalar
  /-- The first value. Because it is kept here, a changed one has another address. -/
  value : NonScalar
  deriving Nonempty

private initialize references : IO.Ref (Array Reference) ← IO.mkRef #[]

/-- References that have changed, with the modules that they come from. -/
private initialize changedReferences : IO.Ref (NameMap Name) ← IO.mkRef {}

/--
References that hold nothing from which a file could learn something about another one, or only for messages and
interactive tools. Everything else counts as dangerous once it has changed.
-/
private def harmless : List Name := []

/-- Whether a type is a reference, seen through definitions such as `IO.Ref`. -/
private partial def isReference (env : Environment) (type : Expr) : Bool :=
  match type.getAppFn with
  | .const ``ST.Ref _ => true
  | .const name _ => match env.find? name with
    | some (.defnInfo info) => isReference env (info.value.beta type.getAppArgs)
    | _ => false
  | _ => false

private unsafe def findReferences (env : Environment) (options : Options) (isNew : Name → Bool) : IO Unit := do
  let env := env.setExporting false
  for mod in env.header.modules, number in 0...* do
    if !isNew mod.module then
      continue
    let entries := regularInitAttr.ext.getModuleEntries env number ++ regularInitAttr.ext.getModuleIREntries env number
    for (name, initializer) in entries do
      if initializer.isAnonymous || (← references.get).any (·.name == name) then
        continue
      let some info := env.find? name | continue
      if isReference env info.type then
        let ref ← IO.ofExcept <| env.evalConst (checkMeta := false) (IO.Ref NonScalar) options name
        references.modify (·.push { module := mod.module, name, ref, value := (← ref.get) })

/-- What will be initialized here after an import of these modules. -/
private def initializedWith (levels : NameMap Nat) : BaseIO (NameMap Nat) :=
  return levels.foldl (init := ← initialized.get) fun all mod level =>
    if (all.find? mod).all (· < level) then all.insert mod level else all

/--
Notes what an import has initialized. `env` has the modules that `levels` names. Initializers can also change references
of earlier modules. That isn't what `findChangedReferences` looks for: such a change belongs to the initializer, and
files that don't run it aren't checked here anyway.
-/
public def noteInitialized (env : Environment) (options : Options) (levels : NameMap Nat) : IO Unit := do
  let before ← initialized.get
  let new := levels.filter fun mod level => (before.find? mod).all (· < level)
  if new.isEmpty then
    return
  initialized.set (← initializedWith levels)
  unsafe findReferences env options new.contains
  let now ← (← references.get).mapM fun reference => return { reference with value := ← reference.ref.get }
  references.set now

/-- Looks which references have changed since they were created. -/
public def findChangedReferences : IO (NameMap Name) := do
  let mut changed ← changedReferences.get
  for reference in ← references.get do
    if !changed.contains reference.name && !harmless.contains reference.name then
      if unsafe !ptrEq (← reference.ref.get) reference.value then
        changed := changed.insert reference.name reference.module
  changedReferences.set changed
  return changed

/-- Why a file can't be checked in this process, given what its imports initialize and which modules it sees. -/
public def whyNotHere? (levels : NameMap Nat) (sees : Name → Bool) : IO (Option String) := do
  for (mod, level) in ← initialized.get do
    if (levels.find? mod).all (· < level) then
      return s!"{mod} was initialized for another file, but this one doesn't import it"
  for (name, mod) in ← findChangedReferences do
    if sees mod then
      return s!"an earlier file has changed {name}"
  return none

end Loial
