import Lean

/-!
What compiled files say about the modules that they need, as one line of JSON for each: `lean --run uses.lean FILE...`. FILE is
without its ending, and its imports have to be on Lean's path.

- `noted`: what Lean has noted while tactics and macros ran (`extraModUses`).
- `used`: the modules of the constants in all declarations. `lake shake` reads these and `noted`.
- `named`: the constants that the text names, with their places, from the `.ilean` file.
- `linted`: the linters whose messages are in the file.
-/

open Lean

unsafe def usesOf (base : System.FilePath) : IO Json := do
  let olean := base.addExtension "olean"
  let parts ← #[olean, olean.addExtension "server", olean.addExtension "private"].filterM (·.pathExists)
  let read ← readModuleDataParts parts
  let some (data, _) := read.back? | throw <| .userError s!"{olean} is empty"
  let entries := ((data.entries.find? (privateToUserName ·.1 == `Lean.extraModUses)).map (·.2)).getD #[]
  let linted := ((data.entries.find? (·.1 == ``Linter.lintLogExt)).map (·.2)).getD #[]
  let linted := (unsafeCast linted : Array Linter.LintEntry).map (·.linter.toString)
  let noted := (unsafeCast entries : Array ExtraModUse).map fun use => s!"{use.module} {use.isExported} {use.isMeta}"
  let env ← importModules (data.imports.map ({ · with importAll := true })) {} (loadExts := false)
  let constants := data.constants.foldl (init := NameSet.empty) fun found info =>
    let values := (info.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
    (info.type.getUsedConstants ++ values).foldl (·.insert ·) found
  let used := constants.toList.filterMap fun name => (env.getModuleIdxFor? name).map fun index => env.header.moduleNames[index]!.toString
  let references := (← Server.Ilean.load (base.addExtension "ilean")).references
  let named := references.toList.filterMap fun (constant, places) => match constant with
    | .const _ name => some <| Json.arr #[name, toJson places]
    | .fvar .. => none
  return json% {
    "noted": $(noted.qsort fun a b => a < b),
    "used": $((used.toArray.qsort fun a b => a < b).toList.eraseReps),
    "named": $(named),
    "linted": $(linted)
  }

unsafe def main (files : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for file in files do
    IO.println (← usesOf file).compress
