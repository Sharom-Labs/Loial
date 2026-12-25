//! `loial build` in a small project, from the command line. Lake has to agree each time.
//!
//! This needs a built worker, and `lean` and `lake` on the path: `cargo test --test build -- --ignored`.

use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BASE: &str = "module

public section

def two : Nat := 2

@[expose] def three : Nat := 3
";

const MIDDLE: &str = "module

public import Small.Base

public section

theorem three_eq : three = 3 := by rfl
";

const LEAF: &str = "module

import Small.Middle

theorem uses : three + 0 = 3 := by
  rw [Nat.add_zero]
  exact three_eq
";

/// Names of bound variables have numbers here, and these depend on everything before them in the same command.
const DERIVED: &str = "module

public section

inductive Color where
  | red
  | green
  deriving DecidableEq, Repr, Inhabited, Hashable

structure Point where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr, BEq

macro \"several\" : command => `(
  example : True := trivial
  theorem $(Lean.mkIdent `one) (a b : Nat) (h : a < b) : a ≤ b := by omega
  def $(Lean.mkIdent `length) : List Nat → Nat
    | [] => 0
    | _ :: rest => $(Lean.mkIdent `length) rest + 1
  termination_by list => list.length
  deriving instance Ord for $(Lean.mkIdent `Color))
several
";

/// Without the module system.
const OLD: &str = "import Small.Base

/-- Unused, so that there is a warning. -/
theorem old (a b : Nat) (h : a < b) (unused : a = a) : a ≤ b := by omega
";

struct Project {
    folder: PathBuf,
}

impl Project {
    fn new(name: &str) -> Project {
        let folder = std::env::temp_dir().join(format!("loial-build-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(folder.join("Small")).unwrap();
        let project = Project { folder: folder.canonicalize().unwrap() };
        let worker_folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../worker").canonicalize().unwrap();
        let toolchain = std::fs::read_to_string(worker_folder.join("lean-toolchain")).unwrap();
        project.write("lean-toolchain", &toolchain);
        let library =
            "[[lean_lib]]\nname = \"Small\"\nglobs = [\"Small.+\"]\nweakLeanArgs = [\"-DmaxHeartbeats=300000\"]\n";
        let options = "[leanOptions]\nautoImplicit = false\nweak.linter.unusedVariables = true\n";
        let head = "name = \"small\"\nversion = \"0.2.0\"\ndefaultTargets = [\"Small\"]\n";
        project.write("lakefile.toml", &format!("{head}{options}{library}"));
        project.write(".gitignore", ".lake\n");
        let settings = format!("{{\"worker\": {:?}}}", worker_folder.join(".lake/build/bin/loial-worker"));
        std::fs::write(project.settings(), settings).unwrap();
        for (file, text) in [("Base", BASE), ("Middle", MIDDLE), ("Leaf", LEAF), ("Old", OLD)] {
            project.write_module(file, text);
        }
        project
    }

    fn settings(&self) -> PathBuf {
        self.folder.with_extension("settings.json")
    }

    fn write(&self, name: &str, text: &str) {
        std::fs::write(self.folder.join(name), text).unwrap();
    }

    fn write_module(&self, name: &str, text: &str) {
        self.write(&format!("Small/{name}.lean"), text);
    }

    fn run(&self, program: &str, arguments: &[&str]) -> Output {
        let mut command = Command::new(program);
        // Another cache could answer for Lake.
        command.env("LAKE_CACHE_DIR", self.folder.join(".lake/artifacts")).env_remove("LAKE_ARTIFACT_CACHE");
        command.env("LOIAL_SETTINGS", self.settings()).args(arguments).current_dir(&self.folder).output().unwrap()
    }

    fn loial(&self, arguments: &[&str]) -> (i32, Value) {
        let output = self.run(env!("CARGO_BIN_EXE_loial"), &[&["build", "-j", "2", "--json"], arguments].concat());
        let text = String::from_utf8_lossy(&output.stdout);
        let answer = serde_json::from_str(&text).unwrap_or_default();
        eprintln!("{text}{}", String::from_utf8_lossy(&output.stderr));
        (output.status.code().unwrap(), answer)
    }

    /// Whether Lake finds nothing to do.
    fn lake_agrees(&self) -> bool {
        let output = self.run("lake", &["build", "--no-build"]);
        eprintln!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
        output.status.success()
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            let _ = std::fs::remove_dir_all(&self.folder);
            let _ = std::fs::remove_file(self.settings());
        }
    }
}

fn names(list: &Value) -> Vec<&str> {
    let name = |entry: &'_ Value| entry.as_str().or(entry["module"].as_str()).map(String::from);
    let mut names: Vec<String> = list.as_array().unwrap().iter().filter_map(name).collect();
    names.sort_unstable();
    names.into_iter().map(|name| &*name.leak()).collect()
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn lake_accepts_the_result() {
    let project = Project::new("lake");
    let (code, answer) = project.loial(&[]);
    assert_eq!((code, &answer["built"], &answer["warnings"]), (0, &4.into(), &1.into()));
    assert!(project.lake_agrees());
    // Nothing is left to do for either.
    let (code, answer) = project.loial(&[]);
    assert_eq!((code, &answer["built"], &answer["finishedBefore"]), (0, &0.into(), &4.into()));
    // Loial goes on from what Lake has built.
    project.write_module("Base", &format!("{BASE}\ndef four := 4\n"));
    assert!(project.run("lake", &["build", "Small.Base"]).status.success());
    let (code, answer) = project.loial(&[]);
    assert_eq!((code, &answer["built"], &answer["finishedBefore"]), (0, &3.into(), &1.into()));
    assert!(project.lake_agrees());
}

/// A tactic's words mean the same as before if no code of a macro has changed, whatever else has.
#[test]
#[ignore = "needs Lean and a built worker"]
fn recordings_survive_changes_below_a_macro() {
    let project = Project::new("macros");
    let helper = |tactic: &str| {
        format!("import Small.Base\ndef closing : Lean.MacroM (Lean.TSyntax `tactic) := `(tactic| {tactic})\n")
    };
    project.write_module("Helper", &helper("omega"));
    project.write_module("Tactics", "import Small.Helper\nmacro \"finish\" : tactic => closing\n");
    project.write_module("User", "import Small.Tactics\ntheorem user (a b : Nat) (h : a < b) : a ≤ b := by finish\n");
    assert_eq!(project.loial(&[]).0, 0);
    let user = ["Small/User.lean"];
    // Everything above `Base` is checked again, with the recordings.
    project.write_module("Base", &BASE.replace("two : Nat := 2", "two : Nat := 5\n\ndef more : Nat := 1"));
    let (code, answer) = project.loial(&user);
    assert_eq!((code, &answer["built"], &answer["replayed"]), (0, &4.into(), &1.into()));
    // The macro is the same, but not a function that it calls.
    project.write_module("Helper", &helper("first | omega | rfl"));
    let (code, answer) = project.loial(&user);
    assert_eq!((code, &answer["built"], &answer["replayed"]), (0, &3.into(), &0.into()));
    project.write_module("Helper", &helper("exact nothing"));
    let (code, answer) = project.loial(&user);
    assert_eq!((code, names(&answer["unfinished"])), (1, vec!["Small.User"]));
}

/// The recorded proof uses a theorem that has another name now. Only a search finds that one.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_failed_replay_becomes_a_search() {
    let project = Project::new("fallback");
    let base = |name: &str| {
        let theorem = format!("@[simp] theorem {name} (n : Nat) : twice n = n + n := Nat.two_mul n");
        format!("def twice (n : Nat) : Nat := 2 * n\n{theorem}\n")
    };
    project.write_module("Base", &base("first"));
    let statement = "theorem middle (n : Nat) : twice n = n + n";
    project.write_module("Middle", &format!("import Small.Base\n{statement} := by simp\n"));
    let middle = ["Small/Middle.lean"];
    assert_eq!(project.loial(&middle).0, 0);
    project.write_module("Base", &base("second"));
    let (code, answer) = project.loial(&middle);
    assert_eq!((code, &answer["built"], &answer["replayed"]), (0, &2.into(), &0.into()));
    // The new recording counts from then on.
    project.write_module("Base", &format!("{}def six : Nat := 6\n", base("second")));
    let (code, answer) = project.loial(&middle);
    assert_eq!((code, &answer["built"], &answer["replayed"]), (0, &2.into(), &1.into()));
}

/// Lean makes theorems such as `half.eq_2` only when a tactic asks for them, and in a replay no tactic runs.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_replay_finds_equation_theorems() {
    let project = Project::new("equations");
    let base = "def before : Nat → Nat\n  | 0 => 7\n  | n + 1 => n\n";
    project.write_module("Base", base);
    let statement = "theorem middle (g : Nat → Nat) (n : Nat) : g (before (n + 1)) = g n";
    project.write_module("Middle", &format!("import Small.Base\n{statement} := by rw [before]\n"));
    let middle = ["Small/Middle.lean"];
    assert_eq!(project.loial(&middle).0, 0);
    project.write_module("Base", &format!("{base}def six : Nat := 6\n"));
    let (code, answer) = project.loial(&middle);
    assert_eq!((code, &answer["built"], &answer["replayed"]), (0, &2.into(), &1.into()));
}

/// A warning from inside a block is recorded with the proof. A `match` makes a definition that nobody else needs.
#[test]
#[ignore = "needs Lean and a built worker"]
fn proofs_with_warnings_and_matches_are_replayed() {
    let project = Project::new("warnings");
    let old = "@[deprecated Nat.le_refl (since := \"2020-01-01\")] theorem old (n : Nat) : n ≤ n := Nat.le_refl n";
    let cases = "theorem cases (n : Nat) : n = 0 ∨ 0 < n := by\n  exact match n with\n    | 0 => .inl rfl\n    | n + 1 => .inr (Nat.succ_pos n)";
    let base = format!("{old}\n");
    project.write_module("Base", &base);
    let middle = format!("import Small.Base\ntheorem warns : 3 ≤ 3 := by\n  exact old 3\n{cases}\n");
    project.write_module("Middle", &middle);
    let build = |changed: &str, middle: &str| {
        project.write_module("Base", &format!("{base}{changed}"));
        project.write_module("Middle", middle);
        let (code, answer) = project.loial(&["Small/Middle.lean"]);
        let trace = std::fs::read_to_string(project.folder.join(".lake/build/lib/lean/Small/Middle.trace")).unwrap();
        let trace: Value = serde_json::from_str(&trace).unwrap();
        (code, answer["replayed"].as_u64().unwrap(), trace["log"].clone())
    };
    let (code, replayed, first) = build("", &middle);
    assert_eq!((code, replayed, first.as_array().unwrap().len()), (0, 0, 1), "{first}");
    assert_eq!(build("def six : Nat := 6\n", &middle), (0, 2, first.clone()));
    // Two lines further down.
    let (code, replayed, moved) = build("def six : Nat := 6\n", &middle.replace("theorem warns", "\n\ntheorem warns"));
    assert_eq!((code, replayed), (0, 2));
    let first = first[0]["message"].as_str().unwrap();
    assert_eq!(moved[0]["message"].as_str().unwrap(), first.replace(":3:", ":5:"));
}

/// An importer that needs `Registers` only for its compiled code doesn't know the module of names in `Hidden` that aren't
/// compiled, such as projections. That is no reason to think that the initializer may do anything.
#[test]
#[ignore = "needs Lean and a built worker"]
fn initializers_can_call_what_importers_dont_see() {
    let project = Project::new("hidden");
    project.write_module("Hidden", "module\n\npublic structure Flags where\n  quick : Bool\n");
    let act = "def act (flags : Flags) : IO Unit := if flags.quick then pure () else throw (.userError \"slow\")";
    project.write_module("Registers", &format!("module\n\nimport Small.Hidden\n\n{act}\n\ninitialize act ⟨true⟩\n"));
    project.write_module("Uses", "module\n\nmeta import Small.Registers\n\ntheorem one : 1 = 1 := rfl\n");
    // Each in a process of its own, because one that has checked `Registers` knows `Hidden` already.
    assert_eq!(project.loial(&["Small/Registers.lean"]).0, 0);
    let (code, answer) = project.loial(&["Small/Uses.lean"]);
    assert_eq!((code, &answer["built"]), (0, &1.into()));
    let log = std::fs::read_to_string(project.folder.join(".lake/build/loial/log.jsonl")).unwrap();
    assert!(log.contains("Small.Uses") && !log.contains("\"refused\""), "{log}");
}

/// Everything above a file gets another key if a single byte differs.
#[test]
#[ignore = "needs Lean and a built worker"]
fn files_are_the_same_as_those_of_lake() {
    let project = Project::new("bytes");
    project.write_module("Derived", DERIVED);
    let read_all = || {
        let compiled = project.folder.join(".lake/build/lib/lean/Small");
        let mut files: Vec<(String, Vec<u8>)> = Vec::new();
        for entry in std::fs::read_dir(compiled).unwrap().flatten() {
            let name = entry.file_name().into_string().unwrap();
            // Traces also have messages and times.
            if !name.contains(".trace") {
                files.push((name, std::fs::read(entry.path()).unwrap()));
            }
        }
        files.sort_unstable();
        files
    };
    assert_eq!(project.loial(&[]).0, 0);
    let ours = read_all();
    std::fs::remove_dir_all(project.folder.join(".lake/build")).unwrap();
    assert!(project.run("lake", &["build"]).status.success());
    let theirs = read_all();
    let names = |files: &[(String, Vec<u8>)]| files.iter().map(|file| file.0.clone()).collect::<Vec<_>>();
    assert_eq!(names(&ours), names(&theirs));
    let different: Vec<_> = ours.iter().zip(&theirs).filter(|(a, b)| a != b).map(|(a, _)| &a.0).collect();
    assert!(different.is_empty(), "{different:?}");
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn errors_stop_only_what_depends_on_them() {
    let project = Project::new("errors");
    project.write_module("Middle", &MIDDLE.replace("= 3 := by rfl", "= 4 := by rfl"));
    let (code, answer) = project.loial(&[]);
    assert_eq!(code, 1);
    assert_eq!(names(&answer["unfinished"]), ["Small.Middle"]);
    assert_eq!(names(&answer["waiting"]), ["Small.Leaf"]);
    assert_eq!(answer["built"], 2);
    assert!(!project.lake_agrees());
    project.write_module("Middle", MIDDLE);
    let (code, answer) = project.loial(&[]);
    assert_eq!((code, &answer["built"], &answer["finishedBefore"]), (0, &2.into(), &2.into()));
    assert!(project.lake_agrees());
    // A comment changes nothing for importers.
    project.write_module("Base", &BASE.replace("public section", "/- A comment. -/ public section"));
    let (code, answer) = project.loial(&[]);
    assert_eq!((code, &answer["finishedBefore"]), (0, &(4 - answer["built"].as_u64().unwrap()).into()));
    assert!(project.lake_agrees());
    // Times say nothing, and a missing file is noticed.
    project.write_module("Leaf", LEAF);
    assert_eq!(project.loial(&[]).1["built"], 0);
    std::fs::remove_file(project.folder.join(".lake/build/lib/lean/Small/Leaf.olean.private")).unwrap();
    assert_eq!(project.loial(&[]).1["built"], 1);
    // The options of the project count, too.
    let lakefile = std::fs::read_to_string(project.folder.join("lakefile.toml")).unwrap();
    project.write("lakefile.toml", &lakefile.replace("autoImplicit = false", "autoImplicit = true"));
    assert_eq!(project.loial(&[]).1["built"], 4);
    assert!(project.lake_agrees());
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn chosen_files_and_changes_since_a_commit() {
    let project = Project::new("chosen");
    let (code, answer) = project.loial(&["Small/Middle.lean"]);
    assert_eq!((code, &answer["built"]), (0, &2.into()));
    let git = |arguments: &[&str]| {
        let identity = ["-c", "user.name=test", "-c", "user.email=test@example.org"];
        assert!(project.run("git", &[&identity[..], arguments].concat()).status.success());
    };
    git(&["init", "-q"]);
    git(&["add", "-A"]);
    git(&["commit", "-qm", "all"]);
    let (code, answer) = project.loial(&["--since", "HEAD"]);
    assert_eq!((code, &answer["files"]), (0, &0.into()));
    project.write_module("Middle", &format!("{MIDDLE}\ntheorem more : 1 = 1 := rfl\n"));
    project.write_module("New", "module\n\ntheorem new : 2 = 2 := rfl\n");
    let (code, answer) = project.loial(&["--since", "HEAD"]);
    assert_eq!((code, &answer["files"], &answer["built"]), (0, &3.into(), &2.into()));
    let (code, answer) = project.loial(&["--since", "HEAD", "--importers"]);
    assert_eq!((code, &answer["files"], &answer["built"]), (0, &4.into(), &1.into()));
    // Problems with the request aren't results.
    assert_eq!(project.loial(&["Small/Absent.lean"]).0, 2);
    assert_eq!(project.loial(&["--since", "nonsense"]).0, 2);
    project.write_module("New", "module\n\nimport Small.Bose\n");
    assert_eq!(project.loial(&["Small/New.lean"]).0, 2);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn what_isnt_proved_is_reported_each_time() {
    let project = Project::new("unproved");
    let unproved = |answer: &Value| answer["unproved"].as_array().unwrap().len();
    let texts = [
        "theorem open_end : 1 = 2 := sorry\n",
        "example : 1 = 2 := sorry\n",
        "set_option warn.sorry false\nexample : 1 = 2 := sorry\n",
        "axiom wish : 1 = 2\n",
    ];
    for text in texts {
        project.write_module("Base", &format!("{BASE}\n{text}"));
        // Lake accepts all of these.
        assert!(project.run("lake", &["build", "Small.Base"]).status.success());
        for _ in 0..2 {
            let (code, answer) = project.loial(&[]);
            assert_eq!((code, unproved(&answer)), (1, 1), "{text}");
            assert_eq!(answer["unfinished"].as_array().unwrap().len(), 0, "{text}");
        }
        assert!(project.lake_agrees());
    }
    project.write("loial.json", "{\"axioms\": [\"Small.wi*\", \"wish\"]}");
    assert_eq!(project.loial(&[]).0, 0);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn other_files_and_replayed_proofs_count() {
    let project = Project::new("read");
    project.write("Small/x.txt", "1");
    let text = "def s := include_str \"x.txt\"\ntheorem same : s = \"1\" := by decide\n";
    project.write_module("Old", text);
    assert_eq!(project.loial(&[]).0, 0);
    assert_eq!(project.loial(&[]).1["built"], 0);
    project.write("Small/x.txt", "2");
    assert_eq!(project.loial(&[]).0, 1);
    project.write("Small/x.txt", "1");
    assert_eq!(project.loial(&[]).0, 0);
    // The second build of a changed file replays its proofs, and `--fresh` runs them.
    project.write_module("Leaf", &format!("{LEAF}\ntheorem more : 1 = 1 := rfl\n"));
    let (code, answer) = project.loial(&[]);
    assert_eq!((code, &answer["built"]), (0, &1.into()));
    assert!(answer["replayed"].as_u64().unwrap() > 0, "{answer}");
    assert_eq!(project.loial(&["--fresh"]).1["built"], 1);
    assert_eq!(project.loial(&["--fresh"]).1["built"], 0);
}
