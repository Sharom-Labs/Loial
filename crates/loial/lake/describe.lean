import Lake
import Lake.Load.Workspace
/-!
Prints what Lake knows about a project, as JSON: packages, libraries with their files and options, the programs of the
project itself, default targets, and the hashes that Lake makes of the Lean version and of package names. `loial build` runs this in the project's folder
and keeps the answer until the project's configuration changes.
-/
open Lean Lake

def names (names : Array Name) : Json := toJson (names.map toString)

def describeLibrary (package : Package) (library : LeanLib) (main? : Option Name := none) : Json := Json.mkObj [
  ("isProgram", main?.isSome),
  ("name", toString library.name),
  ("source", toString library.srcDir),
  ("roots", names (main?.elim library.roots (#[·]))),
  ("globs", main?.elim (toJson (library.config.globs.map toString)) (names #[·])),
  -- In Lake's order, which counts for the hash.
  ("options", toJson (library.leanOptions.values.foldl (init := #[]) fun all name value =>
    all.push (Json.arr #[toString name, toJson value, value.asCliFlagValue]))),
  ("arguments", toJson library.leanArgs),
  ("weakArguments", toJson library.weakLeanArgs),
  ("platformIndependent", toJson library.platformIndependent),
  -- These need targets that only Lake can build.
  ("isPrecompiled", library.shouldPrecompile),
  ("hasTargets", !(library.extraDepTargets.isEmpty && library.config.needs.isEmpty && package.extraDepTargets.isEmpty
    && library.dynlibs.isEmpty && library.plugins.isEmpty))]

/-- For Lake, the main file `main?` of a program is a library with one module, which has no list of modules itself. Nothing can import it, so that of another package is
never needed. A library comes later in the list, because it wins if both have the module. -/
def describePackage (isRoot : Bool) (package : Package) : Json :=
  let programs := if isRoot then package.leanExes.map fun program => describeLibrary package program.toLeanLib program.root.name else #[]
  Json.mkObj [
  ("name", toString package.baseName),
  ("id", toJson package.id?),
  ("idText", s!"{package.id?}"),
  ("idHash", (pureHash package.id?).hex),
  ("folder", toString package.dir),
  ("configFile", toString package.configFile),
  ("compiled", toString package.leanLibDir),
  ("code", toString package.irDir),
  ("defaultTargets", names package.defaultTargets),
  ("libraries", toJson (programs ++ package.leanLibs.map (describeLibrary package ·)))]

def main : IO UInt32 := do
  let (elan?, lean?, lake?) ← findInstall?
  let some lean := lean? | throw <| IO.userError "Lean's folder wasn't found"
  let some lake := lake? | throw <| IO.userError "Lake's folder wasn't found"
  let environment ← (Env.compute lake lean elan?).toIO fun problem => IO.userError problem
  let settings : LoadConfig := { lakeEnv := environment, wsDir := ← IO.currentDir }
  let some workspace ← (loadWorkspace settings).toBaseIO | return 1
  IO.println <| Json.compress <| Json.mkObj [
    ("leanVersion", toString Lean.versionString),
    ("leanHash", (pureHash workspace.lakeEnv.leanGithash).hex),
    ("leanText", s!"Lean {Lean.versionStringCore}, commit {workspace.lakeEnv.leanGithash}"),
    ("sysroot", toString lean.sysroot),
    ("leanPath", toString workspace.augmentedLeanPath),
    ("artifacts", toString workspace.lakeCache.artifactDir),
    ("packages", toJson (workspace.packages.mapIdx fun number => describePackage (number == 0)))]
  return 0
