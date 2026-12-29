module

public import Lean.Environment
import all Lean.Environment
import all Lean.Compiler.InitAttr
import Lean.Compiler.InitAttr
import all Lean.Meta.Tactic.LibrarySearch
import all Lean.Meta.Tactic.Rewrites
import all Lean.LibrarySuggestions.SymbolFrequency
import all Lean.LibrarySuggestions.SineQuaNon
import Std.Sync.Mutex
import LoialWorker.Fingerprint
import all LoialWorker.Versions
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.Old

/-!
# What imports leave behind in the process

Initializers of imported modules run once per process, and they change tables that all files share: options, attributes,
handlers for `deriving`, even elaborators for built-in syntax. In a process of its own, a file sees only what its own
imports have registered. So a worker may check a file only if everything that was initialized here is among the file's
imports.

Initializers also create state that running code can change later, and such a change would reach the next file. What an
initializer makes is judged by its declaration, not by watching whether it changes: if its type can hold a reference, or if
the initializer creates one, it counts as unknown state, unless it is on a list that was reviewed. A file that sees unknown
state gets a process that no other file uses, before or after it. As a second check of the reviewed ones, the worker
compares references with what they were.
-/

namespace Loial
open Lean

private def hasInitializers (data : ModuleData) : Bool :=
  data.entries.any fun (name, entries) => name == `Lean.regularInitAttr && !entries.isEmpty

/-- Whether the module has any initializers that this kind of import can see. -/
private def hasVisibleInitializers (mod : ImportedModule) : Bool :=
  [mod.mainModule?, codeOf? mod].any (·.any hasInitializers)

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
References that ordinary files change, but that only decide about messages, by module and name. Everything else counts as
dangerous once it has changed. Each is in `reviewed`, too, so it counts as unknown state if its code is different.

In some files, messages decide whether they are accepted; `lintersThatDecide?` finds these.

Files without `module` see private references, and `Mathlib` has these linters on. Without this list, the first file that
fills a cache would block the process for all others.
-/
private def harmless : List (Name × String) := [
  -- What a linter has found out about classes from imports.
  (`Mathlib.Tactic.Linter.OverlappingInstances, "Mathlib.Linter.OverlappingInstances.classProjectionsCache"),
  -- A file with settings of a linter, which is read once.
  (`Mathlib.Tactic.Linter.DirectoryDependency, "Mathlib.Linter.DirectoryDependency.forbiddenImportDirsCache")]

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

/-- Types whose values can be changed, or can hold anything. -/
private def changeable : List Name :=
  [``ST.Ref, ``IO.Promise, ``Std.BaseMutex, ``Std.Condvar, ``NonScalar, ``Dynamic]

/-- Functions that create state. -/
private def creators : List Name :=
  [``IO.mkRef, ``ST.mkRef, ``ST.Prim.mkRef, ``IO.Promise.new, ``Std.Mutex.new, ``Std.BaseMutex.new]

/--
Whether a value of a type can hold state: the type is made from a changeable one, seen through definitions and the fields
of structures. The result says which. A type that isn't visible counts, too. Functions don't count: what they can reach was created by an initializer,
and `creators` finds that.
-/
private partial def findHeldState (find? : Name → Option ConstantInfo) (type : Expr) :
    StateM NameSet (Option String) := do
  let .const name _ := type.getAppFn
    -- A type that is a part of an opaque value, as programs in C need them.
    | return if type.getAppFn.isProj then some "a type that isn't visible" else none
  let within (inner : Expr) : StateM NameSet (Option String) :=
    return (← findHeldState find? inner).map (s!"{name} > {·}")
  if changeable.contains name then
    return toString name
  if lookupCaches.contains name then
    return none
  -- Values in types, such as the order of a map, and proofs don't hold anything.
  if (find? name).any fun info => !info.type.getForallBody.isSort || info.type.getForallBody.isProp then
    return none
  -- Arguments of a definition are looked at where it uses them: `IO α` is a function.
  if let some (.defnInfo info) := find? name then
    return ← within (info.value.beta type.getAppArgs)
  for argument in type.getAppArgs do
    if let some held ← within argument then
      return held
  if (← get).contains name then
    return none
  modify (·.insert name)
  match find? name with
  | some (.inductInfo info) =>
    for constructor in info.ctors do
      let some constructor := find? constructor | return s!"{name}, whose fields aren't visible"
      let mut rest := constructor.type
      while true do
        let .forallE _ field next _ := rest | break
        if let some held ← within field then
          return held
        rest := next
    return none
  | some (.opaqueInfo _) | some (.axiomInfo _) | none => return s!"{name}, which isn't visible"
  | _ => return none

/--
State that was looked at, and that can't make a file accept another statement or proof because of an earlier file. It is
one of these:
- a table that only initializers write, so it is the same for all files that may share the process
- the state of an extension that imports nothing, so `withFreshStates` gives every file a new one
- a cache for messages: linters, statistics, suggestions, and commands that show something
- no state at all, but a function that looks like it, for example because it has a reference while it runs

Each has its module, its name as a user sees it, and `printOf` when it was reviewed. With another print, it counts as
unknown until somebody has looked at it again. An entry can be here several times, for
several versions of its package. Code in a file can still write to it directly, and so can other modules
of a new version of the package. `findChangedReferences` is there for these.
-/
private def reviewed : List (Name × String × String) := [
  (`ImportGraph.WorkspaceModel.Build,
    "ImportGraph.WorkspaceModel.cacheRef", "4f46551f0034a8c2c2b8d8a1eb4e5763"),
  (`ImportGraph.WorkspaceModel.Build,
    "ImportGraph.WorkspaceModel.cacheRef", "b7956bb624f5cc3fda760d91d68e686b"),
  (`Aesop.Frontend.Attribute,
    "Aesop.Frontend.initFn._@.Aesop.Frontend.Attribute.2269118540._hygCtx._hyg.2", "5019fa326f9b9f21f9dc61dfdb1a2a29"),
  (`Aesop.Frontend.Extension.Init,
    "Aesop.declaredRuleSetsRef", "9a900d5259e7be9071e41d24f8d943f3"),
  (`Batteries.Linter.UnreachableTactic,
    "Batteries.Linter.UnreachableTactic.ignoreTacticKindsRef", "b0394564037d4f58a1fada960450e81c"),
  (`Batteries.Linter.UnreachableTactic,
    "Batteries.Linter.UnreachableTactic.ignoreTacticKindsRef", "28dc5eea2f9aa8f658f2e3b0509098a7"),
  (`Batteries.Linter.UnreachableTactic,
    "Batteries.Linter.UnreachableTactic.ignoreTacticKindsRef", "2873688209924600a11226ee93e5298f"),
  (`Batteries.Tactic.DoCommand,
    "Batteries.Tactic.DoCommand.doExtension", "73d28a1e2f70695bce0e05e9dffc29e3"),
  (`Batteries.Tactic.DoCommand,
    "Batteries.Tactic.DoCommand.doExtension", "e978a6a65e7880c508b3aa73d9abdb99"),
  (`Batteries.Tactic.SqueezeScope,
    "Batteries.Tactic.squeezeScopes", "a40e1729d182b246f8a5fad172da8802"),
  (`Batteries.Tactic.SqueezeScope,
    "Batteries.Tactic.squeezeScopes", "28305a37bc95e5055bab926efa1e8232"),
  (`ImportGraph.Tools.MinImports,
    "ImportGraph.Shake.initFn._@.ImportGraph.Tools.MinImports.86945323._hygCtx._hyg.2", "6eaa7af5e32d74f1ba41412144505ba7"),
  (`LeanSearchClient.LoogleSyntax,
    "LeanSearchClient.loogleCache", "cef16b7943df772198ff6f6c62d9e363"),
  (`LeanSearchClient.LoogleSyntax,
    "LeanSearchClient.loogleCache", "61c9b354f05bbedf1ed3fc401bb8e1c7"),
  (`LeanSearchClient.LoogleSyntax,
    "LeanSearchClient.loogleCache", "57f38682444f9abae4ae0df617f6f32e"),
  (`LeanSearchClient.Syntax,
    "LeanSearchClient.leanSearchCache", "9d995de37315484d5e3ae6aae3777339"),
  (`LeanSearchClient.Syntax,
    "LeanSearchClient.leanSearchCache", "2d16817efa69747f8c7fea7946134429"),
  (`LeanSearchClient.Syntax,
    "LeanSearchClient.stateSearchCache", "b8395dca2d043ce2157816d36f463f66"),
  (`LeanSearchClient.Syntax,
    "LeanSearchClient.stateSearchCache", "76a4a94f2b972008edeae14eaa5a02c5"),
  (`LeanSearchClient.Syntax,
    "LeanSearchClient.stateSearchCache", "6071bc2fa49aa0f6497b0d88e1222293"),
  (`Mathlib.Tactic.Bound.Attribute,
    "Mathlib.Tactic.Bound.initFn._@.Mathlib.Tactic.Bound.Attribute.2543913104._hygCtx._hyg.2", "1ed971f7a40b4829af30096a540b198b"),
  (`Mathlib.Tactic.CategoryTheory.Reassoc,
    "Mathlib.Tactic.Reassoc.reassocImplRef", "e2844f7f21f80adf779222fed37a87b7"),
  (`Mathlib.Tactic.CategoryTheory.Reassoc,
    "Mathlib.Tactic.Reassoc.reassocImplRef", "2f11e9611de136e2b95477bf7ea79531"),
  (`Mathlib.Tactic.CategoryTheory.Reassoc,
    "Mathlib.Tactic.Reassoc.reassocImplRef", "246093400f98e336ae3e51bc4582b51c"),
  (`Mathlib.Tactic.ClickSuggestions.FindPremises,
    "Mathlib.Tactic.ClickSuggestions.appAtRef", "57ed2c2a0f302750516964cec4186fd9"),
  (`Mathlib.Tactic.ClickSuggestions.FindPremises,
    "Mathlib.Tactic.ClickSuggestions.appRef", "a9571db46b56ab2537b95f190cfb2167"),
  (`Mathlib.Tactic.ClickSuggestions.FindPremises,
    "Mathlib.Tactic.ClickSuggestions.grwRef", "e7587ec046ad0b2829a6ae45f1caf586"),
  (`Mathlib.Tactic.ClickSuggestions.FindPremises,
    "Mathlib.Tactic.ClickSuggestions.rwRef", "d7321e945e05e062bc723292a4ec0214"),
  (`Mathlib.Tactic.DeriveTraversable,
    "Mathlib.Deriving.Traversable.initFn._@.Mathlib.Tactic.DeriveTraversable.1109317713._hygCtx._hyg.2", "85cbe2a8c1199f9fd2f4bad4a334adb4"),
  (`Mathlib.Tactic.DeriveTraversable,
    "Mathlib.Deriving.Traversable.initFn._@.Mathlib.Tactic.DeriveTraversable.1109317713._hygCtx._hyg.2", "97ea3457b84a259780cd96f880f97b36"),
  (`Mathlib.Tactic.DeriveTraversable,
    "Mathlib.Deriving.Traversable.initFn._@.Mathlib.Tactic.DeriveTraversable.1109317713._hygCtx._hyg.2", "e6e7d6e62214d14029fc52fd1425e852"),
  (`Mathlib.Tactic.DeriveTraversable,
    "Mathlib.Deriving.Traversable.initFn._@.Mathlib.Tactic.DeriveTraversable.1767371756._hygCtx._hyg.2", "f72ce0d49df984903ee40f74716cd92d"),
  (`Mathlib.Tactic.DeriveTraversable,
    "Mathlib.Deriving.Traversable.initFn._@.Mathlib.Tactic.DeriveTraversable.1767371756._hygCtx._hyg.2", "d74887401bbd8d8c7a3c3776387630b3"),
  (`Mathlib.Tactic.DeriveTraversable,
    "Mathlib.Deriving.Traversable.initFn._@.Mathlib.Tactic.DeriveTraversable.1767371756._hygCtx._hyg.2", "6f6ce7bb6a060c9c3ab28dec4429b1d9"),
  (`Mathlib.Tactic.DeriveTraversable,
    "Mathlib.Deriving.Traversable.initFn._@.Mathlib.Tactic.DeriveTraversable.3120008340._hygCtx._hyg.2", "d0f03020ffb393dae3ff35e67e3129d6"),
  (`Mathlib.Tactic.DeriveTraversable,
    "Mathlib.Deriving.Traversable.initFn._@.Mathlib.Tactic.DeriveTraversable.3120008340._hygCtx._hyg.2", "08290a358abc36aad23e5d362c2e8688"),
  (`Mathlib.Tactic.DeriveTraversable,
    "Mathlib.Deriving.Traversable.initFn._@.Mathlib.Tactic.DeriveTraversable.3120008340._hygCtx._hyg.2", "81c64c129ab9ea014088a32a311e7541"),
  (`Mathlib.Tactic.DeriveTraversable,
    "Mathlib.Deriving.Traversable.initFn._@.Mathlib.Tactic.DeriveTraversable.3345636641._hygCtx._hyg.2", "e310816e3ca13b94c7479b414edc50f7"),
  (`Mathlib.Tactic.DeriveTraversable,
    "Mathlib.Deriving.Traversable.initFn._@.Mathlib.Tactic.DeriveTraversable.3345636641._hygCtx._hyg.2", "75f9b405fcb95060eb8268ec3800e3c6"),
  (`Mathlib.Tactic.DeriveTraversable,
    "Mathlib.Deriving.Traversable.initFn._@.Mathlib.Tactic.DeriveTraversable.3345636641._hygCtx._hyg.2", "5511dd33b34f9abb5d4e5985a3741743"),
  (`Mathlib.Tactic.Find,
    "Mathlib.Tactic.Find.findDeclsPerHead", "465eee4145bf742c3019ba4ba065a140"),
  (`Mathlib.Tactic.Find,
    "Mathlib.Tactic.Find.findDeclsPerHead", "1635f8e37623f6d992dd2ec0ed09e7d4"),
  (`Mathlib.Tactic.FunProp.Theorems,
    "Mathlib.Meta.FunProp.morTheoremsExt", "64ad3ede5d835d4fb5ee102a7b6d7a7f"),
  (`Mathlib.Tactic.FunProp.Theorems,
    "Mathlib.Meta.FunProp.transitionTheoremsExt", "24b93fea4669de521fab81f957cadc9c"),
  (`Mathlib.Tactic.Inclusion.Core.Extensions,
    "Inclusion.inclusionFamiliesRef", "679df428380266cbc5b14183bf79d82a"),
  (`Mathlib.Tactic.Inclusion.Core.Extensions,
    "Inclusion.inclusionFamiliesRef", "52df03db2f228e37a0fc9d54e782c3bd"),
  (`Mathlib.Tactic.Linarith.Preprocessing,
    "Mathlib.Tactic.Linarith.nnrealToRealTransform", "d52671bd9b8c8abb03298428c2032ff3"),
  (`Mathlib.Tactic.Linarith.Preprocessing,
    "Mathlib.Tactic.Linarith.nnrealToRealTransform", "87ce58c3d96493e3fd2556b7e7175e42"),
  (`Mathlib.Tactic.Linter.DirectoryDependency,
    "Mathlib.Linter.DirectoryDependency.forbiddenImportDirsCache", "9964f47afd4e294e9151724bb84c3964"),
  (`Mathlib.Tactic.Linter.DirectoryDependency,
    "Mathlib.Linter.DirectoryDependency.forbiddenImportDirsCache", "532a542fb22bc15d4e7db68207d73405"),
  (`Mathlib.Tactic.Linter.DirectoryDependency,
    "Mathlib.Linter.DirectoryDependency.forbiddenImportDirsCache", "96ede24e4a3137f0ccb601d5c3eeb6a5"),
  (`Mathlib.Tactic.Linter.Header,
    "Mathlib.Linter.inLibraryRootMutex", "d63fd91cb4210736f754acd1d19f1a87"),
  (`Mathlib.Tactic.Linter.Header,
    "Mathlib.Linter.inLibraryRootMutex", "9a40f97eae492d8d50b1b92363d43ebe"),
  (`Mathlib.Tactic.Linter.Header,
    "Mathlib.Linter.inLibraryRootMutex", "a0dfded12fc2f01500113b9cfae58524"),
  (`Mathlib.Tactic.Linter.Header,
    "Mathlib.Linter.inLibraryRootMutex", "9141264f5d8322dd1f51eba7c875636c"),
  (`Mathlib.Tactic.Linter.MinImports,
    "Mathlib.Linter.minImportsRef", "db8635be3ab3d63b5dd46110c12f06fb"),
  (`Mathlib.Tactic.Linter.MinImports,
    "Mathlib.Linter.minImportsRef", "aaaf6d2488507eeba0ad6d31f14252ca"),
  (`Mathlib.Tactic.Linter.MinImports,
    "Mathlib.Linter.minImportsRef", "9ff19a7bf2e9d1a3e45fae1da9ca1bc8"),
  (`Mathlib.Tactic.Linter.OverlappingInstances,
    "Mathlib.Linter.OverlappingInstances.classProjectionsCache", "796850195ca1461703b2df46bf6d952b"),
  (`Mathlib.Tactic.Linter.OverlappingInstances,
    "Mathlib.Linter.OverlappingInstances.classProjectionsCache", "148f7770e1374d45b7b6d7a19b413579"),
  (`Mathlib.Tactic.Linter.UnusedTactic,
    "Mathlib.Linter.UnusedTactic.ignoreTacticKindsRef", "7a5e1894aff4c105e2f40e78fc9faf59"),
  (`Mathlib.Tactic.Linter.UnusedTactic,
    "Mathlib.Linter.UnusedTactic.ignoreTacticKindsRef", "7c7bc4118acbf24459dc06ff94b67651"),
  (`Mathlib.Tactic.Linter.UnusedTactic,
    "Mathlib.Linter.UnusedTactic.ignoreTacticKindsRef", "eaa1f1da5bfdc29eaff942bea334428e"),
  (`Mathlib.Tactic.Linter.UnusedTactic,
    "Mathlib.Linter.UnusedTactic.ignoreTacticKindsRef", "bb685ec55d1aab499ecdf2fb9718b37a"),
  (`Mathlib.Tactic.Linter.UnusedTacticExtension,
    "Mathlib.Linter.UnusedTactic.allowedRef", "1e4dc47de990fb4e8d4d14246bc819f0"),
  (`Mathlib.Tactic.Ring.Basic,
    "Mathlib.Tactic.Ring.ringCleanupRef", "d83cb245df90f213bb0be79d2a50d1b3"),
  (`Mathlib.Tactic.Translate.Attributes,
    "Mathlib.Tactic.generatingAttrs", "74165201f56b2c8dfe9aa635dbad21cc"),
  (`Mathlib.Tactic.Widget.LibraryRewrite,
    "Mathlib.Tactic.LibraryRewrite.ExtState.default", "6b18b4e608806fd197f4e4811e86e942"),
  (`Mathlib.Tactic.Widget.LibraryRewrite,
    "Mathlib.Tactic.LibraryRewrite.importedRewriteLemmasExt", "cae270c7b4f2d372b1b5fea87cc7455b"),
  (`Mathlib.Tactic.Widget.LibraryRewrite,
    "Mathlib.Tactic.LibraryRewrite.importedRewriteLemmasExt", "2993c40c0dbf3b8fb1a2c0d57e34b2cf"),
  (`ProofWidgets.Cancellable,
    "ProofWidgets.runningRequests", "bc91eea7a0f45e120427ed359a399a21"),
  (`ProofWidgets.Cancellable,
    "ProofWidgets.runningRequests", "e3791a43cb05149498b0fe5767fa52c0")]

/-- A declaration with unknown state. -/
public structure UnknownState where
  name : Name
  print : String
  /-- Whether an earlier version of it was reviewed. -/
  wasReviewed : Bool
  reason : String

public instance : ToString UnknownState where
  toString state := if state.wasReviewed then s!"{state.name}, which is different since it was reviewed," else s!"{state.name}"

/-- What was found in the modules whose initializers have run here. -/
public initialize unknownState : IO.Ref (NameMap (Array UnknownState)) ← IO.mkRef {}

/--
The functions of packages and the project that a function runs, and why it can create state, if so: it, or one of them, calls
one of `creators`. A function whose text isn't visible counts, too.
-/
public partial def findCalled (env : Environment) (find? : Name → IO (Option ConstantInfo)) (isOfLean : Name → IO Bool)
    (function : Name) : StateT (NameSet × Option String) IO Unit := do
  if creators.contains function then
    modify fun (seen, _) => (seen, some s!"calls {function}")
  if (← get).1.contains function || (← isOfLean function) then
    return
  modify fun (seen, creates) => (seen.insert function, creates)
  let some info ← find? function | modify fun (seen, _) => (seen, some s!"uses {function}, whose text isn't visible")
  if info matches .axiomInfo _ then
    modify fun (seen, _) => (seen, some s!"uses {function}, whose text isn't visible")
  if let some value := info.value? (allowOpaque := true) then
    value.getUsedConstants.forM (findCalled env find? isOfLean)
  -- For these, the compiled program is another one than the value.
  if let some other := Compiler.getImplementedBy? env function then
    findCalled env find? isOfLean other
  let recursive := Compiler.mkUnsafeRecName function
  if (← find? recursive).isSome then
    findCalled env find? isOfLean recursive

/-- Finds declarations with everything in them, also what importers don't see. -/
public structure Texts where
  public env : Environment
  private imported : NameSet
  private read : IO.Ref (NameMap (NameMap ConstantInfo))
  /-- All of a module, if it can be read. -/
  private ownData : Name → IO (Option ModuleData)
  /-- Modules of names that `env` doesn't know, by the module that uses them. -/
  private found : IO.Ref (Std.HashMap (Name × Name) (Option Name))

public def Texts.new (env : Environment) (ownData : Name → IO (Option ModuleData)) : IO Texts :=
  return {
    env := env.setExporting false
    imported := env.header.modules.foldl (init := {}) fun all mod => all.insert mod.module
    read := ← IO.mkRef {}, found := ← IO.mkRef {}, ownData }

private partial def Texts.visibleModuleOf? (texts : Texts) (name : Name) : Option Name :=
  if let some number := texts.env.getModuleIdxFor? name then
    some texts.env.header.modules[number]!.module
  else match name with
    | .anonymous => none
    -- Names that Lean makes, such as `f.match_1`, are in the module of `f`.
    | .str parent _ => texts.visibleModuleOf? parent
    -- Importers don't see private names, but these contain their module: `_private.Module.0.f`.
    | .num parent _ =>
      let mod := parent.replacePrefix privateHeader .anonymous
      if texts.imported.contains mod then some mod else texts.visibleModuleOf? parent

public def Texts.constantsOf (texts : Texts) (mod : Name) : IO (NameMap ConstantInfo) := do
  if let some constants := (← texts.read.get).find? mod then
    return constants
  let constants := match ← texts.ownData mod with
    | some data => data.constants.foldl (init := {}) fun all info => all.insert info.name info
    | none => {}
  texts.read.modify (·.insert mod constants)
  return constants

/--
The module of a name that `mod` uses. If a module was imported only for its compiled code, `env` doesn't know its names that
aren't compiled, such as projections, and whether it was depends on the other imports of a file. So such names are looked up
in what `mod` itself imports.
-/
public partial def Texts.moduleOf? (texts : Texts) (mod name : Name) : IO (Option Name) := do
  if let some known := texts.visibleModuleOf? name then
    return some known
  if let some known := (← texts.found.get)[(mod, name)]? then
    return known
  let known ← search #[mod] 0 {}
  texts.found.modify (·.insert (mod, name) known)
  return known
where
  /-- Nearest imports first. -/
  search (queue : Array Name) (next : Nat) (seen : NameSet) : IO (Option Name) := do
    let some current := queue[next]? | return none
    if seen.contains current then
      return ← search queue (next + 1) seen
    let some data ← texts.ownData current | search queue (next + 1) (seen.insert current)
    if data.constNames.contains name then
      return some current
    search (queue ++ data.imports.map (·.module)) (next + 1) (seen.insert current)

/-- The declaration that `mod` means by this name. -/
public def Texts.find? (texts : Texts) (mod name : Name) : IO (Option ConstantInfo) := do
  if let some info := (← texts.constantsOf mod).find? name then
    return some info
  match ← texts.moduleOf? mod name with
  | some other => return ((← texts.constantsOf other).find? name).or (texts.env.find? name)
  | none => return texts.env.find? name

/--
What a fingerprint of these declarations needs to know of others: those with names that Lean has made up, such as
`f.match_1`, because their content counts instead of the name, and what these need in turn.
-/
private partial def Texts.madeUp (texts : Texts) (mod : Name) (infos : List ConstantInfo) :
    IO (NameMap ConstantInfo) := do
  let rec visit (info : ConstantInfo) : StateT (NameMap ConstantInfo) IO Unit := do
    let constructors := if let .inductInfo { ctors, .. } := info then ctors.toArray else #[]
    let value := (info.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
    for name in info.type.getUsedConstants ++ value ++ constructors do
      if hasMadeUpName name && !(← get).contains name then
        if let some used ← texts.find? mod name then
          modify (·.insert name used)
          visit used
  return (← (infos.forM visit).run {}).2

/--
A fingerprint of the code that decides whether state is harmless: the declaration, the functions that its initializer runs,
and what its own module does with it.

It must be the same whatever file is checked. So nothing here may come from what that file sees: an importer without `module`
sees private helpers of all modules, and others don't.
-/
private def printOf (texts : Texts) (mod name : Name) (called : List ConstantInfo) : IO String := do
  let own ← texts.constantsOf mod
  let users := own.toList.filterMap fun (_, info) =>
    if ((info.value? (allowOpaque := true)).any (·.getUsedConstants.contains name)) then some info else none
  let infos := (own.find? name).toList ++ called ++ users
  -- The order of names can depend on the version of Lean, but the order of their texts doesn't.
  let infos := infos.toArray.qsort fun a b => a.name.toString < b.name.toString
  let prints : FingerprintM Fingerprint := infos.foldlM (init := default) fun print info =>
    return print.mix (fingerprintText info.name.toString) |>.mix (← fingerprintConstant info)
  return (prints.run' { isCode := true } |>.run (← texts.madeUp mod infos.toList).find?).text

public def isLeanModule (mod : Name) : Bool :=
  [`Init, `Std, `Lean, `Lake].contains mod.getRoot

/-- `ownData` has everything in a module, also what importers don't see. -/
private def findUnknownState (env : Environment) (isNew : Name → Bool) (ownData : Name → IO (Option ModuleData)) :
    IO Unit := do
  let texts ← Texts.new env ownData
  let env := texts.env
  for mod in env.header.modules, number in 0...* do
    if !isNew mod.module || isLeanModule mod.module then
      continue
    let entries := regularInitAttr.ext.getModuleEntries env number ++ regularInitAttr.ext.getModuleIREntries env number
    if entries.isEmpty then
      continue
    let own ← texts.constantsOf mod.module
    let find? (name : Name) := (own.find? name).or (env.find? name)
    let findText? := texts.find? mod.module
    let isOfLean (name : Name) : IO Bool :=
      if own.contains name then return false else return (← texts.moduleOf? mod.module name).any isLeanModule
    for (name, initializer) in entries do
      -- `initialize do ...` has only an action, and no value.
      let action := if initializer.isAnonymous then name else initializer
      let (_, called, creates) ← (findCalled env findText? isOfLean action).run ({}, none)
      let holds : Option String := if initializer.isAnonymous then none else match find? name with
        | some info => (findHeldState find? info.type).run' {}
        | none => some "a type that isn't visible"
      if creates.isNone && holds.isNone then
        continue
      let print ← printOf texts mod.module name (← called.toList.filterMapM findText?)
      let shown := privateToUserName name
      let earlier := reviewed.filterMap fun (otherModule, other, print) =>
        if otherModule == mod.module && other == shown.toString then some print else none
      if !earlier.contains print then
        let reason := creates.getD s!"holds {holds.getD ""}"
        let state := { name := shown, print, wasReviewed := !earlier.isEmpty, reason }
        unknownState.modify fun all =>
          let before := ((all.find? mod.module).getD #[]).filter (·.name != shown)
          all.insert mod.module (before.push state)

/--
Lean's own caches for one process, with facts about all imports: they are filled by the first search and never emptied,
because `lean` checks only one file. Each has a test for being empty, and an action that empties it.
-/
private def cachesOfImports : List (BaseIO Bool × BaseIO Unit) := [
  cache Meta.LibrarySearch.ext, cache Meta.LibrarySearch.starLemmasExt, cache Meta.Rewrites.ext,
  cache LibrarySuggestions.importedRelevantConstantsRef, cache LibrarySuggestions.symbolFrequencyMapRef,
  cache LibrarySuggestions.SineQuaNon.sineQuaNonTriggersRef]
where
  cache {α : Type} (ref : IO.Ref (Option α)) : BaseIO Bool × BaseIO Unit :=
    (return (← ref.get).isNone, ref.set none)

/-- The keys of the modules that the caches are about. -/
private initialize cachedModules : IO.Ref (Array String) ← IO.mkRef #[]

/-- Empties the caches, unless they are about the same modules. No other file may be running. -/
public def renewCaches (keys : Array String) : BaseIO Unit := do
  if (← cachedModules.get) != keys then
    cachesOfImports.forM (·.2)
    cachedModules.set keys

/-- Whether any search has filled a cache. -/
public def areCachesFilled : BaseIO Bool :=
  cachesOfImports.anyM fun (isEmpty, _) => return !(← isEmpty)

/-- Unknown state that a file sees, and the module that creates it. -/
public def unknownStateFor? (sees : Name → Bool) : BaseIO (Option (Name × String)) :=
  return (← unknownState.get).foldl (init := none) fun found mod states =>
    if sees mod then found.or (states[0]?.map fun state => (mod, toString state)) else found

/-- Files that were started in this process, and the unknown state that the last one could see. -/
private initialize filesHere : IO.Ref (Nat × Option String) ← IO.mkRef (0, none)

/--
Linters keep what they have found out, some of it about names and instances that another file can have changed. That decides
only about warnings, but in some files, a warning decides whether they are accepted. Such a file doesn't share a process.
The names are searched in the text, because code that isn't elaborated yet can't be asked. A macro of the project that
hides `#guard_msgs` isn't noticed.
-/
public def lintersThatDecide? (options : Options) (source : String) (sees : Name → Bool) : Option String :=
  let has (word : String) := (source.splitOn word).length > 1
  if warningAsError.get options || has "warningAsError" || has "guard_msgs" then
    if linters.any sees then some "what linters of Mathlib keep, and warnings decide about this file" else none
  else none
where
  linters : List Name := [
    `Mathlib.Tactic.Linter.DirectoryDependency, `Mathlib.Tactic.Linter.Header, `Mathlib.Tactic.Linter.MinImports,
    `Mathlib.Tactic.Linter.OverlappingInstances, `Mathlib.Tactic.Linter.UnusedTactic]

/--
Takes the process for a file. Files with unknown state don't share one, and `linters` is from `lintersThatDecide?`. The
result says why it isn't possible.
-/
public def takeProcess? (sees : Name → Bool) (linters : Option String) : BaseIO (Option String) := do
  let unknown := ((← unknownStateFor? sees).map (·.2)).or linters
  filesHere.modifyGet fun (count, before) =>
    match before, unknown with
    | some state, _ => (some s!"an earlier file could change {state}", (count, before))
    | none, some state =>
      if count > 0 then (some s!"earlier files could have changed {state}, so it needs a process of its own", (count, none))
      else (none, (1, some state))
    | none, none => (none, (count + 1, none))

/-- What will be initialized here after an import of these modules. -/
private def initializedWith (levels : NameMap Nat) : BaseIO (NameMap Nat) :=
  return levels.foldl (init := ← initialized.get) fun all mod level =>
    if (all.find? mod).all (· < level) then all.insert mod level else all

/-- What an import would initialize here that hasn't been yet. -/
public def newlyInitialized (levels : NameMap Nat) : BaseIO (NameMap Nat) := do
  let before ← initialized.get
  return levels.filter fun mod level => (before.find? mod).all (· < level)

/--
Notes what an import has initialized; `new` is what `newlyInitialized` said before it. `findUnknownState` has to look at the
same modules. `env` has the modules that `levels` names. Initializers can also change references
of earlier modules. That isn't what `findChangedReferences` looks for: such a change belongs to the initializer, and
files that don't run it aren't checked here anyway.
-/
public def noteInitialized (env : Environment) (options : Options) (levels new : NameMap Nat) : IO Unit := do
  if new.isEmpty then
    return
  initialized.set (← initializedWith levels)
  unsafe findReferences env options new.contains
  let now ← (← references.get).mapM fun reference => return { reference with value := ← reference.ref.get }
  references.set now

private def isHarmless (reference : Reference) : Bool :=
  harmless.contains (reference.module, (privateToUserName reference.name).toString)

/-- Looks which references have changed since they were created. -/
public def findChangedReferences : IO (NameMap Name) := do
  let mut changed ← changedReferences.get
  for reference in ← references.get do
    if !changed.contains reference.name && !isHarmless reference then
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
