//! `loial build` in a small project, from the command line. Lake has to agree each time.
//!
//! This needs a built worker, and `lean` and `lake` on the path: `cargo test --test build -- --ignored`.

mod common;

use common::settings::{end, isolated, usual_settings};
use common::worker_folder;
use loial::recordings::{FINGERPRINTS, RecordingFile};
use serde_json::{Value, json};
use std::path::PathBuf;
use std::process::Output;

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

/// Proofs for which Lean makes helpers of its own.
const MANY_PROOFS: &str = "module

public import Small.Base

public section

theorem plain (a b : Nat) (h : a < b) : a ≤ b := by omega

theorem Space.cases (n : Nat) : n = 0 ∨ 0 < n := by
  exact match n with
    | 0 => .inl rfl
    | n + 1 => .inr (Nat.succ_pos n)

theorem Other.unfolds (g : Nat → Nat) (n : Nat) : g (before (n + 1)) = g n := by rw [before]

theorem Third.simplifies (a b : Nat) : a + 0 = a ∧ b * 1 = b := by simp

theorem Fourth.decides : ∀ a : Fin 4, a.val < 4 := by decide

private theorem Fifth.hidden (a b c : Nat) (h : a < b) : a + c < b + c := by
  have first : c ≤ c := by omega
  induction c with
  | zero => simpa using h
  | succ c step => omega

def Sixth.uses (n : Nat) (h : 0 < n) : Fin n := ⟨0, by omega⟩

theorem Seventh.last (n : Nat) (h : 0 < n) : (Sixth.uses n h).val = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  grind [Sixth.uses]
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
        let worker_folder = worker_folder();
        let toolchain = std::fs::read_to_string(worker_folder.join("lean-toolchain")).unwrap();
        project.write("lean-toolchain", &toolchain);
        let library =
            "[[lean_lib]]\nname = \"Small\"\nglobs = [\"Small.+\"]\nweakLeanArgs = [\"-DmaxHeartbeats=300000\"]\n";
        let options = "[leanOptions]\nautoImplicit = false\nweak.linter.unusedVariables = true\n";
        let head = "name = \"small\"\nversion = \"0.2.0\"\ndefaultTargets = [\"Small\"]\n";
        project.write("lakefile.toml", &format!("{head}{options}{library}"));
        project.write(".gitignore", ".lake\n");
        std::fs::write(project.settings(), usual_settings(&project.folder, &json!({}))).unwrap();
        for (file, text) in [("Base", BASE), ("Middle", MIDDLE), ("Leaf", LEAF), ("Old", OLD)] {
            project.write_module(file, text);
        }
        project
    }

    fn settings(&self) -> PathBuf {
        self.folder.with_extension("settings.toml")
    }

    fn write(&self, name: &str, text: &str) {
        std::fs::write(self.folder.join(name), text).unwrap();
    }

    fn write_module(&self, name: &str, text: &str) {
        self.write(&format!("Small/{name}.lean"), text);
    }

    fn run(&self, program: &str, arguments: &[&str]) -> Output {
        let mut command = isolated(program, &self.folder, &self.settings());
        // Another cache could answer for Lake.
        command.env("LAKE_CACHE_DIR", self.folder.join(".lake/artifacts")).env_remove("LAKE_ARTIFACT_CACHE");
        command.env("LOIAL_JOBS", "2").args(arguments).output().unwrap()
    }

    fn loial(&self, arguments: &[&str]) -> (i32, Value) {
        let output = self.run(env!("CARGO_BIN_EXE_loial"), &[&["build", "--json", "--strict"], arguments].concat());
        let text = String::from_utf8_lossy(&output.stdout);
        let answer: Value = serde_json::from_str(&text).unwrap_or_default();
        eprintln!("{text}{}", String::from_utf8_lossy(&output.stderr));
        // No file here has a reason to need a process of its own.
        assert!(answer.is_null() || answer["checkedByLean"] == 0, "{}", answer["checkedByLeanBecause"]);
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
        end(&self.folder, &self.settings());
        if !std::thread::panicking() {
            let _ = std::fs::remove_dir_all(&self.folder);
            let _ = std::fs::remove_file(self.settings());
        }
    }
}

/// Builds everything again with Lake, and compares.
fn assert_same_as_lake(project: &Project) {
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
    let ours = read_all();
    std::fs::remove_dir_all(project.folder.join(".lake/build")).unwrap();
    assert!(project.run("lake", &["build"]).status.success());
    let theirs = read_all();
    let names = |files: &[(String, Vec<u8>)]| files.iter().map(|file| file.0.clone()).collect::<Vec<_>>();
    assert_eq!(names(&ours), names(&theirs));
    let different: Vec<_> = ours.iter().zip(&theirs).filter(|(a, b)| a != b).map(|(a, _)| &a.0).collect();
    assert!(different.is_empty(), "{different:?}");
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
    let project = Project::new("theorems");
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

/// Lean declares helpers for a proof, and refuses to declare their names again. This also holds if a block is replayed.
#[test]
#[ignore = "needs Lean and a built worker"]
fn names_that_a_replayed_block_takes_stay_taken() {
    let project = Project::new("taken");
    let base = "def five : Nat := 5\n";
    let middle = "import Small.Base\n\ntheorem nested (n : Nat) (h : n < n) : False := by\n  \
                  simp only [Nat.lt_irrefl] at h\n\n\
                  theorem pieces : (⟨3, by decide⟩ : Fin 5).val = 3 := by\n  \
                  have h : ∀ x : Fin 5, x.val < 5 := by intro x; omega\n  exact (match h 3 with | _ => rfl)\n";
    project.write_module("Base", base);
    project.write_module("Middle", middle);
    project.write_module("Leaf", "import Small.Middle\n");
    assert_eq!(project.loial(&[]).0, 0);
    project.write_module("Base", &format!("{base}\ndef six : Nat := 6\n"));
    let (code, answer) = project.loial(&[]);
    assert_eq!(code, 0, "{answer}");
    assert!(answer["replayed"].as_u64() > Some(1), "{answer}");
    let expect = |module: &str, text: &str, expected: i32| {
        project.write_module(module, &format!("import Small.Middle\n\n{text}\n"));
        let (code, answer) = project.loial(&[&format!("Small/{module}.lean")]);
        assert_eq!(code, expected, "{text}\n{answer}");
        answer
    };
    // It needs no helper, so nothing is built again.
    let answer = expect("Leaf", "theorem match_1_2 : True := trivial", 0);
    assert_eq!(answer["built"], 1, "{answer}");
    let answer = expect("Leaf", "def uses := @nested._simp_1_1", 0);
    assert_eq!(answer["built"], 2, "{answer}");
    // Now `Middle` has its helpers, and nothing is built again.
    let clash = |helper: &str| format!("theorem {helper} : True := trivial");
    let answer = expect("Leaf", &clash("nested._simp_1_1"), 1);
    assert_eq!(answer["built"], 0, "{answer}");
    for (number, helper) in ["nested._simp_1_1", "pieces._proof_1_1", "pieces.match_1_2"].iter().enumerate() {
        project.write_module("Base", &format!("{base}\ndef six : Nat := {number}\n"));
        let (code, answer) = project.loial(&["Small/Middle.lean"]);
        assert_eq!(code, 0, "{answer}");
        assert!(answer["replayed"].as_u64() > Some(1), "{answer}");
        let answer = expect("Leaf", &clash(helper), 1);
        assert_eq!(answer["built"], 1, "{helper} {answer}");
        assert!(answer.to_string().contains("has already been declared"), "{helper} {answer}");
        assert!(!project.run("lake", &["build", "Small.Leaf"]).status.success(), "{helper}");
    }
}

/// The same for files that `lean` checks because linters of Mathlib and `warningAsError` decide about them. A module with the
/// name of such a linter is enough for that.
#[test]
#[ignore = "needs Lean and a built worker"]
fn files_for_lean_see_the_helpers_too() {
    let project = Project::new("linters");
    let build = |arguments: &[&str]| {
        let output = project.run(env!("CARGO_BIN_EXE_loial"), &[&["build", "--json"], arguments].concat());
        let answer: Value = serde_json::from_slice(&output.stdout).unwrap();
        (output.status.code().unwrap(), answer)
    };
    std::fs::create_dir_all(project.folder.join("Mathlib/Tactic/Linter")).unwrap();
    project.write("Mathlib/Tactic/Linter/Header.lean", "");
    let lakefile = std::fs::read_to_string(project.folder.join("lakefile.toml")).unwrap();
    project.write("lakefile.toml", &format!("{lakefile}\n[[lean_lib]]\nname = \"Mathlib\"\nglobs = [\"Mathlib.+\"]\n"));
    let base = "def five : Nat := 5\n";
    let middle = "import Small.Base\nimport Mathlib.Tactic.Linter.Header\n\ntheorem nested (n : Nat) (h : n < n) : \
                  False := by\n  simp only [Nat.lt_irrefl] at h\n";
    let leaf = |name: &str| {
        format!("import Small.Middle\n\nset_option warningAsError true\n\ntheorem {name} : True := trivial\n")
    };
    project.write_module("Base", base);
    project.write_module("Middle", middle);
    project.write_module("Leaf", &leaf("plain"));
    let (code, answer) = build(&[]);
    assert_eq!((code, &answer["checkedByLean"]), (0, &1.into()), "{answer}");
    project.write_module("Base", &format!("{base}\ndef six : Nat := 6\n"));
    project.write_module("Leaf", &leaf("nested._simp_1_1"));
    let (code, answer) = build(&["Small/Middle.lean"]);
    assert_eq!((code, &answer["replayed"]), (0, &1.into()), "{answer}");
    let (code, answer) = build(&["Small/Leaf.lean"]);
    assert_eq!(code, 1, "{answer}");
    assert!(answer.to_string().contains("has already been declared"), "{answer}");
}

/// `simp` makes the theorem `Route.congr_simp`, and so does a replay. It is in the compiled file, as after a search.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_replay_makes_the_same_helpers() {
    let project = Project::new("helpers");
    let base = "module\n\npublic section\n\n@[expose] def Route (n : Nat) (_ : 0 < n) : Prop := n = n\n";
    let middle = "module\n\npublic import Small.Base\n\npublic section\n\n\
                  @[expose] def Near (n : Nat) (_ : 0 < n) : Prop := n = n\n\n\
                  theorem near (n : Nat) (h : 0 < n) (h' : 0 < n + 0) :\n    \
                  (Route (n + 0) h' ∧ Near (n + 0) h') = (Route n h ∧ Near n h) := by\n  simp only [Nat.add_zero]\n";
    let leaf = "import Small.Middle\n\ntheorem leaf (n : Nat) (h : 0 < n) : Near n h = Near n h :=\n  \
                Near.congr_simp n n rfl h\n\ntheorem route (n : Nat) (h : 0 < n) : Route n h = Route n h :=\n  \
                Route.congr_simp n n rfl h\n";
    project.write_module("Base", base);
    project.write_module("Middle", middle);
    project.write_module("Leaf", leaf);
    assert_eq!(project.loial(&[]).0, 0);
    project.write_module("Base", &format!("{base}\ndef six : Nat := 6\n"));
    let (code, answer) = project.loial(&[]);
    // The other one is in `Old`.
    assert_eq!((code, &answer["replayed"]), (0, &2.into()), "{answer}");
    assert!(project.lake_agrees());
    let has_helpers = || {
        let bytes =
            |part: &str| std::fs::read(project.folder.join(".lake/build/lib/lean/Small/Middle").with_extension(part));
        ["olean", "olean.private"].map(|part| {
            let bytes = bytes(part).unwrap();
            ["Near", "congr_simp"].map(|name| bytes.windows(name.len()).any(|found| found == name.as_bytes()))
        })
    };
    let ours = has_helpers();
    std::fs::remove_dir_all(project.folder.join(".lake/build")).unwrap();
    assert!(project.run("lake", &["build"]).status.success());
    assert_eq!(ours, has_helpers());
    // Since 4.38, it is only in the private part.
    assert!(ours.iter().any(|part| part[1]), "Lean doesn't make this theorem anymore: {ours:?}");
}

/// Another checkout of the project has other files, and its recordings fit all the same.
#[test]
#[ignore = "needs Lean and a built worker"]
fn recordings_of_another_checkout_are_replayed() {
    let text = "import Small.Base\n\ntheorem adds (a b : Nat) : a + b = b + a := by omega\n\n\
                theorem decides : 3 < 5 := by decide\n\ntheorem names (h : two = 2) : 2 = two := by\n  exact h.symm\n";
    let (first, second) = (Project::new("first-checkout"), Project::new("second-checkout"));
    for project in [&first, &second] {
        project.write_module("Middle", text);
        project.write_module("Leaf", "import Small.Middle\n");
    }
    assert_eq!(first.loial(&[]).0, 0);
    let recording = || std::fs::read(first.folder.join(".lake/build/loial/recordings/Small/Middle.cbor")).unwrap();
    let before = recording();
    second.write_module("Middle", &text.replace("3 < 5", "3 < 6"));
    second.write_module("Base", &format!("{BASE}\ndef six : Nat := 6\n"));
    // From a folder inside the other checkout, and through the process of the project.
    let from = first.folder.join("Small");
    let options = ["--recordings-from", from.to_str().unwrap(), "Small/Middle.lean"];
    let (code, answer) = second.loial(&options);
    assert_eq!((code, &answer["replayed"], &answer["recordingsProblem"]), (0, &2.into(), &Value::Null), "{answer}");
    let log = std::fs::read_to_string(second.folder.join(".lake/build/loial/log.jsonl")).unwrap();
    let mut checks = log.lines().map(|line| serde_json::from_str::<Value>(line).unwrap());
    let check = checks.find(|entry| entry["step"] == "check" && entry["module"] == "Small.Middle").unwrap();
    assert_eq!(check["searched"], 1, "{check}");
    // By now, the project has all of them itself.
    second.write_module("Base", &format!("{BASE}\ndef seven : Nat := 7\n"));
    assert_eq!(second.loial(&["Small/Middle.lean"]).1["replayed"], 3);
    // A build of everything runs without that process.
    second.write_module("Middle", text);
    std::fs::remove_dir_all(second.folder.join(".lake/build/loial/recordings")).unwrap();
    let (code, answer) = second.loial(&options[..2]);
    assert!(code == 0 && answer["replayed"].as_u64() >= Some(3), "{answer}");
    assert!(second.lake_agrees());
    assert_eq!(recording(), before);
    // Why the recordings are of no use is said.
    let build_after = |edit: &dyn Fn(&mut RecordingFile)| {
        let path = first.folder.join(".lake/build/loial/recordings/Small/Middle.cbor");
        let mut file = RecordingFile::read(&path).unwrap();
        edit(&mut file);
        file.write(&path).unwrap();
        std::fs::remove_dir_all(second.folder.join(".lake/build/loial/recordings")).unwrap();
        let changed =
            std::fs::read_to_string(second.folder.join("Small/Base.lean")).unwrap() + "\ndef more : Nat := 1\n";
        second.write_module("Base", &changed.replace("def more", &format!("def more{}", changed.len())));
        let output = second.run(env!("CARGO_BIN_EXE_loial"), &[&["build"], &options[..]].concat());
        assert!(output.status.success());
        String::from_utf8(output.stdout).unwrap()
    };
    let text = build_after(&|file| file.fingerprints = 1);
    assert!(text.contains("another version of Loial") && !text.contains("replayed, checked"), "{text}");
    let text = build_after(&|file| file.fingerprints = FINGERPRINTS);
    assert!(text.contains("3 proofs replayed") && !text.contains("version of Loial"), "{text}");
    let text = build_after(&|file| file.recordings.iter_mut().for_each(|recording| recording.goal.0 += 1));
    assert!(text.contains("nothing was replayed"), "{text}");
    // Nothing to replay from, and nothing to replay.
    let folder = second.folder.to_str().unwrap();
    std::fs::remove_dir_all(second.folder.join(".lake/build/loial/recordings")).unwrap();
    assert_eq!(first.loial(&["--recordings-from", folder]).0, 2);
    assert_eq!(second.loial(&["--fresh", options[0], options[1]]).0, 2);
}

/// A recording notes what short names such as `h.foo` stand for. While that stays the same, the block is replayed.
#[test]
#[ignore = "needs Lean and a built worker"]
fn blocks_with_short_names_are_replayed() {
    let project = Project::new("short");
    let base = "structure Box where\n  size : Nat\n\ntheorem Box.same (b : Box) (n : Nat) : b.size + n = n + b.size := \
                Nat.add_comm ..\n\ntheorem Box.refl (b : Box) : b = b := rfl\n";
    project.write_module("Base", base);
    project.write_module(
        "Middle",
        "import Small.Base\n\ntheorem rewrites (b : Box) (h : b.size = 2) : b.size + 1 = 1 + b.size := by\n  \
         rw [b.same 1]\n\ntheorem simplifies (b : Box) : b.size + 1 = 1 + b.size := by\n  simp only [b.same]\n\n\
         theorem nests (b : Box) (h : b.size = 2) : 2 = b.size ∧ b = b := by\n  constructor\n  · exact h.symm.trans rfl\n  \
         · have : b = b := by exact b.refl |>.trans rfl\n    exact this\n\n\
         theorem shortens (a b : Nat) (h : a = b) : b = a := by\n  exact (.symm h)\n",
    );
    project.write_module("Leaf", "import Small.Middle\n");
    let (code, answer) = project.loial(&[]);
    assert_eq!(code, 0, "{answer}");
    project.write_module("Base", &format!("{base}\ndef six : Nat := 6\n"));
    let (code, answer) = project.loial(&["Small/Middle.lean"]);
    assert_eq!((code, &answer["replayed"]), (0, &4.into()), "{answer}");
    // Only the blocks that name it are searched again.
    project.write_module("Base", &base.replace("(b : Box) : b = b", "(c : Box) : c = c"));
    let (code, answer) = project.loial(&["Small/Middle.lean"]);
    assert_eq!((code, &answer["replayed"]), (0, &3.into()), "{answer}");
}

/// The value of a `let` variable is part of the goal: a proof can need it, and with another value, it is another goal.
#[test]
#[ignore = "needs Lean and a built worker"]
fn proofs_with_let_variables_are_replayed() {
    let project = Project::new("let");
    project.write_module("Base", "def six : Nat := 6\n");
    let middle = |value: &str| {
        format!(
            "import Small.Base\ntheorem uses (n : Nat) : n + 0 < n + 7 :=\n  let k := {value}\n  let unused := n\n  \
             have small : k < 7 := by simp [k]\n  Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.zero_le k) small) n\n\
             theorem intro_let : let k := {value}; k < 7 := by\n  intro k\n  simp [k]\n"
        )
    };
    project.write_module("Leaf", "import Small.Middle\n");
    project.write_module("Middle", &middle("5"));
    let (code, answer) = project.loial(&[]);
    assert_eq!(code, 0, "{answer}");
    project.write_module("Base", "def six : Nat := 6\ndef seven : Nat := 7\n");
    let (code, answer) = project.loial(&["Small/Middle.lean"]);
    assert_eq!((code, &answer["replayed"]), (0, &2.into()), "{answer}");
    assert!(project.loial(&[]).0 == 0 && project.lake_agrees());
    project.write_module("Middle", &middle("4"));
    let (code, answer) = project.loial(&["Small/Middle.lean"]);
    assert_eq!((code, &answer["replayed"]), (0, &0.into()), "{answer}");
    project.write_module("Middle", &middle("8"));
    assert_eq!(project.loial(&["Small/Middle.lean"]).0, 1);
}

/// Lean notes which equation theorems hold by definition. A block that makes such a theorem was once not recorded.
#[test]
#[ignore = "needs Lean and a built worker"]
fn blocks_that_make_equation_theorems_by_definition_are_replayed() {
    let project = Project::new("definition");
    let base = "public section\n\n@[expose] def pick : Nat → Nat\n  | 0 => 7\n  | _ => 1\n";
    for (file, head) in [("Middle", ""), ("Leaf", "module\n\n")] {
        let theorem = format!("theorem {} : pick 0 = 7 := by simp only [pick]\n", file.to_lowercase());
        project.write_module(file, &format!("{head}import Small.Base\n\n{theorem}"));
    }
    project.write_module("Base", &format!("module\n\n{base}"));
    assert_eq!(project.loial(&[]).0, 0);
    project.write_module("Base", &format!("module\n\n{base}\ndef six : Nat := 6\n"));
    let (code, answer) = project.loial(&["Small/Middle.lean", "Small/Leaf.lean"]);
    assert_eq!((code, &answer["replayed"]), (0, &2.into()), "{answer}");
    assert!(project.loial(&[]).0 == 0 && project.lake_agrees());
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

/// What packages usually register can't tell a file anything about an earlier one, so their files share a process.
#[test]
#[ignore = "needs Lean and a built worker"]
fn files_with_ordinary_initializers_share_a_process() {
    let project = Project::new("ordinary");
    project.write_module(
        "Registers",
        "module\n\npublic meta import Lean\n\npublic meta section\n\nopen Lean\n\n\
         register_option small.quick : Bool := { defValue := true }\n\
         initialize registerTraceClass `small\n\
         initialize marked : TagAttribute ← registerTagAttribute `marked \"marks something\"\n\
         initialize names : SimplePersistentEnvExtension Name NameSet ←\n  \
         registerSimplePersistentEnvExtension { addEntryFn := .insert, addImportedFn := fun _ => {} }\n",
    );
    for file in ["One", "Two", "Three"] {
        let text = "module\n\nimport Small.Registers\n\n@[marked] theorem small : 1 + 1 = 2 := by decide\n";
        project.write_module(file, &text.replace("small :", &format!("{} :", file.to_lowercase())));
    }
    let (code, answer) = project.loial(&[]);
    assert_eq!((code, &answer["built"], &answer["checkedByLean"]), (0, &8.into(), &0.into()));
    let log = std::fs::read_to_string(project.folder.join(".lake/build/loial/log.jsonl")).unwrap();
    assert!(!log.contains("\"refused\""), "{log}");
    assert_same_as_lake(&project);
}

/// Files without `module` see all of what they import. Once, the shared state left such imports out, so each file that didn't
/// fit an earlier one's state read all of them again.
#[test]
#[ignore = "needs Lean and a built worker"]
fn files_without_module_start_from_a_shared_state() {
    let project = Project::new("without-module");
    for name in ["Base", "Middle", "Leaf", "Old"] {
        std::fs::remove_file(project.folder.join(format!("Small/{name}.lean"))).unwrap();
    }
    for (file, imports) in [("One", "Lean"), ("Two", "Lean"), ("Three", "Small.One"), ("Four", "Small.Two")] {
        let theorem = file.to_lowercase();
        project.write_module(file, &format!("import {imports}\n\ntheorem {theorem} : 1 + 1 = 2 := rfl\n"));
    }
    let (code, answer) = project.loial(&[]);
    assert_eq!((code, &answer["built"]), (0, &4.into()), "{answer}");
    let log = std::fs::read_to_string(project.folder.join(".lake/build/loial/log.jsonl")).unwrap();
    let steps = log.lines().map(|line| serde_json::from_str::<Value>(line).unwrap());
    let checks: Vec<Value> = steps.filter(|step| step["step"] == "check").collect();
    assert_eq!(checks.len(), 4);
    assert!(checks.iter().all(|check| check["addedModules"].as_u64().unwrap() < 10), "{log}");
    assert_same_as_lake(&project);
}

/// A worker refuses a file with unknown state only after it has made the state after the imports, which takes seconds with a
/// large package. So the others that see the same don't try.
#[test]
#[ignore = "needs Lean and a built worker"]
fn one_refusal_is_enough_for_all_files_with_the_same_state() {
    let project = Project::new("refusals");
    let state = "module\n\npublic meta import Lean\n\npublic meta initialize counter : IO.Ref Nat ← IO.mkRef 0\n";
    let mut settings = std::fs::read_to_string(project.folder.join("lakefile.toml")).unwrap();
    settings.push_str("[[require]]\nname = \"other\"\npath = \"other\"\n");
    project.write("lakefile.toml", &settings);
    std::fs::create_dir_all(project.folder.join("other")).unwrap();
    project.write("other/lakefile.toml", "name = \"other\"\n[[lean_lib]]\nname = \"Other\"\n");
    project.write("other/lean-toolchain", &std::fs::read_to_string(project.folder.join("lean-toolchain")).unwrap());
    project.write("other/Other.lean", state);
    project.write_module("State", state);
    for (state, files) in [("Other", ["A1", "A2", "A3"]), ("Small.State", ["B1", "B2", "B3"])] {
        for file in files {
            let theorem = file.to_lowercase();
            project.write_module(
                file,
                &format!("module\n\nimport {state}\n\npublic theorem {theorem} : 1 + 1 = 2 := rfl\n"),
            );
        }
    }
    // Files that come later are refused, too.
    project.write_module("Later", "module\n\nimport Small.A1\nimport Other\n\ntheorem later : 1 + 1 = 2 := a1\n");
    let output = project.run("lake", &["build", "Other"]);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let output = project.run(env!("CARGO_BIN_EXE_loial"), &["build", "--json", "-j", "1"]);
    let answer: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert!(output.status.success() && answer["checkedByLean"] == 7, "{answer}");
    let log = std::fs::read_to_string(project.folder.join(".lake/build/loial/log.jsonl")).unwrap();
    assert_eq!(log.matches("needs a process of its own").count(), 2, "{log}");
    assert_same_as_lake(&project);
}

/// At first, only one file of a new project can be checked. The worker has to plan for those that come after it, too, or it
/// would be replaced as soon as they are ready.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_new_project_needs_one_worker_of_each_kind() {
    let project = Project::new("one-worker");
    project.write_module("First", "module\n\npublic theorem first : 1 + 1 = 2 := by decide\n");
    for number in 0..20 {
        let text = format!("module\n\nimport Small.First\n\ntheorem next{number} : 1 + 1 = 2 := first\n");
        project.write_module(&format!("Next{number}"), &text);
    }
    let (code, answer) = project.loial(&["-j", "2"]);
    assert_eq!(code, 0, "{answer}");
    let log = std::fs::read_to_string(project.folder.join(".lake/build/loial/log.jsonl")).unwrap();
    // `Small.Old` has no `module`, so it needs a worker of its own kind.
    assert_eq!(log.matches("\"step\":\"worker\"").count(), 2, "{log}");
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

/// `Shared` has something for every part of its compiled files. Each other file imports it in another way, and in both
/// orders with a second module, so that most states are made from those of files that see it differently.
#[test]
#[ignore = "needs Lean and a built worker"]
fn each_way_to_import_gives_the_files_of_lake() {
    let project = Project::new("ways");
    let own = |space: &str| {
        format!(
            "module

public section

class {space}.Holds (n : Nat) : Prop where
  proof : 0 < n

@[expose] def {space}.shown (n : Nat) : Nat := n + 1

def {space}.hidden (n : Nat) : Nat := n + 2

private def {space}.own (n : Nat) : Nat := {space}.hidden n

@[simp] theorem {space}.shown_eq (n : Nat) : {space}.shown n = n + 1 := rfl

instance {space}.holds : {space}.Holds 3 := ⟨by decide⟩

@[inline] meta def {space}.code (n : Nat) : Nat := n

namespace {space}
scoped notation \"three{space}\" => 3
end {space}

abbrev {space}.Alias := Nat

structure {space}.Pair where
  one : Nat
  two : Nat
"
        )
    };
    project.write_module("Shared", &own("FirstSpace"));
    project.write_module("Other", &own("SecondSpace"));
    let ways = ["import", "public import", "meta import", "public meta import", "import all"];
    for (number, way) in ways.iter().enumerate() {
        for (other_number, other_way) in ["import", "public import"].iter().enumerate() {
            let (one, two) = (format!("{way} Small.Shared"), format!("{other_way} Small.Other"));
            for (order, imports) in [format!("{one}\n{two}"), format!("{two}\n{one}")].iter().enumerate() {
                let name = format!("Way{number}{other_number}{order}");
                // What a `meta import` shows can only be used in code for elaboration.
                let uses = match *way {
                    "meta import" | "public meta import" => "meta def usesCode : Nat := FirstSpace.code 1\n",
                    _ => "theorem usesFirst (n : Nat) : FirstSpace.shown n = n + 1 := by simp\n",
                };
                let text = format!(
                    "module

{imports}

{uses}
public theorem FirstSpace.of{name} (n : Nat) (h : 0 < n) : n ≠ 0 := by omega

public theorem SecondSpace.of{name} (n : Nat) : n + 0 = n := by simp

theorem usesSecond (n : Nat) : SecondSpace.shown n = n + 1 := by simp

open SecondSpace in
public def {name} : Nat → Nat
  | 0 => threeSecondSpace
  | n + 1 => {name} n
"
                );
                project.write_module(&name, &text);
            }
        }
    }
    assert_eq!(project.loial(&["-j", "1"]).0, 0);
    assert_same_as_lake(&project);
}

/// Lake's key doesn't know who has built a file. Loial has to know which of its own ones have a mistake.
#[test]
#[ignore = "needs Lean and a built worker"]
fn files_of_versions_with_a_mistake_dont_count() {
    let project = Project::new("format");
    assert_eq!(project.loial(&["Small/Leaf.lean"]).1["built"], 3);
    let notes = project.folder.join(".lake/build/loial/files.json");
    let mut old: Value = serde_json::from_str(&std::fs::read_to_string(&notes).unwrap()).unwrap();
    // This is how the first versions wrote it.
    old["Small.Middle"].as_array_mut().unwrap().truncate(4);
    std::fs::write(&notes, old.to_string()).unwrap();
    assert_eq!(project.loial(&["Small/Leaf.lean"]).1["built"], 1);
    assert_eq!(project.loial(&["Small/Leaf.lean"]).1["built"], 0);
}

/// What importers see after a replay is what they saw before, so they aren't built again.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_replay_leaves_the_public_part_as_it_was() {
    let project = Project::new("public");
    let base = "module\n\npublic section\n\n@[expose] def before : Nat → Nat\n  | 0 => 7\n  | n + 1 => n\n";
    project.write_module("Base", base);
    project.write_module("Middle", MANY_PROOFS);
    let read = || std::fs::read(project.folder.join(".lake/build/lib/lean/Small/Middle.olean")).unwrap();
    assert_eq!(project.loial(&["Small/Middle.lean"]).0, 0);
    let first = read();
    project.write_module("Base", &format!("{base}\ndef six : Nat := 6\n"));
    let (code, answer) = project.loial(&["Small/Middle.lean"]);
    assert_eq!((code, &answer["built"], answer["replayed"].as_u64().unwrap() > 3), (0, &2.into(), true));
    let second = read();
    // Only the private part differs, because Lean makes no helpers for a finished proof.
    assert!(first == second);
}

/// One process answers many requests, in which proofs and statements change, forth and back, with an error between them.
/// Another folder has the same texts, and Lake builds them there.
#[test]
#[ignore = "needs Lean and a built worker"]
fn many_requests_to_one_process_give_the_files_of_lake() {
    let (ours, theirs) = (Project::new("many"), Project::new("many-lake"));
    let base = "module\n\npublic section\n\n@[expose] def before : Nat → Nat\n  | 0 => 7\n  | n + 1 => n\n";
    let write = |name: &str, text: &str| [&ours, &theirs].iter().for_each(|project| project.write_module(name, text));
    write("Base", base);
    write(
        "Leaf",
        "module\n\nimport Small.Middle\n\ntheorem leaf (n : Nat) (h : 0 < n) : (Sixth.uses n h).val + 0 = 0 := by\n  rw [Nat.add_zero]\n  exact Seventh.last n h\n",
    );
    let read = |project: &Project, file: &str| {
        std::fs::read(project.folder.join(".lake/build/lib/lean/Small").join(file)).unwrap()
    };
    // Lake writes the manifest, and a worker isn't kept if that changes.
    ours.run("lake", &["build", "--no-build"]);
    let mut starts = 0;
    for request in 0..20 {
        let proof = ["omega", "exact Nat.le_of_lt h", "skip; omega"][request % 3];
        let middle = MANY_PROOFS.replacen("by omega", &format!("by {proof}"), 1);
        // Importers see this.
        write("Base", &if request % 7 == 4 { base.replace("| 0 => 7", "| 0 => 8") } else { base.into() });
        write("Middle", &middle);
        let is_wrong = request == 5 || request == 11;
        if is_wrong {
            write("Middle", &middle.replace("b * 1 = b", "b * 1 = a"));
        }
        // `--fresh` runs all proofs, so that even the private parts are the same.
        let is_fresh = [1, 2, 13, 19].contains(&request);
        let arguments = ["build", "--fresh", "Small/Leaf.lean"];
        let arguments: Vec<&str> = arguments.into_iter().filter(|text| is_fresh || *text != "--fresh").collect();
        let output = ours.run(env!("CARGO_BIN_EXE_loial"), &arguments);
        let said = format!("{output:?}");
        starts += said.matches("starting a worker").count();
        assert!(starts == 1, "request {request}: {said}");
        assert_eq!(output.status.code(), Some(i32::from(is_wrong)), "request {request}: {said}");
        assert_eq!(theirs.run("lake", &["build", "Small.Leaf"]).status.success(), !is_wrong);
        if is_wrong {
            continue;
        }
        let all = ["olean", "olean.server", "olean.private", "ir", "ir.sig", "ilean"];
        for module in ["Base", "Middle", "Leaf"] {
            for part in if is_fresh { &all[..] } else { &all[..1] } {
                let file = format!("{module}.{part}");
                assert!(read(&ours, &file) == read(&theirs, &file), "request {request}: {file}");
            }
        }
        let output = ours.run("lake", &["build", "--no-build", "Small.Leaf"]);
        assert!(output.status.success(), "request {request}: {output:?}");
    }
}

/// Commands before the first change don't run again. The files have all the same bytes as if they had.
#[test]
#[ignore = "needs Lean and a built worker"]
fn commands_before_a_change_are_kept() {
    let (ours, theirs) = (Project::new("kept-one"), Project::new("kept-two"));
    let base = "module\n\npublic section\n\n@[expose] def before : Nat → Nat\n  | 0 => 7\n  | n + 1 => n\n";
    let write = |name: &str, text: &str| [&ours, &theirs].iter().for_each(|project| project.write_module(name, text));
    write("Base", base);
    // A warning, `include_str`, and something for each linter that looks at the whole file.
    let middle = format!(
        "{MANY_PROOFS}\ntheorem warned (a b : Nat) (unused : a = a) : a + b = b + a := by omega\n\ntheorem end_ : before 1 = 0 := by rfl\n"
    );
    let middle = middle
        .replace("theorem plain", "/-- Read. -/\ndef read : String := include_str \"../note.txt\"\n\ntheorem plain");
    for project in [&ours, &theirs] {
        project.write("note.txt", "one");
    }
    write("Middle", &middle);
    ours.run("lake", &["build", "--no-build"]);
    let build = |arguments: &[&str]| {
        let (code, answer) = ours.loial(&[arguments, &["Small/Middle.lean"]].concat());
        let log = std::fs::read_to_string(ours.folder.join(".lake/build/loial/log.jsonl")).unwrap();
        let mut entries = log.lines().map(|line| serde_json::from_str::<Value>(line).unwrap());
        let last = entries.rfind(|entry| entry["module"] == "Small.Middle" && entry["step"] == "check");
        (code, answer["warnings"].clone(), last.map_or(0, |entry| entry["commandsKept"].as_u64().unwrap()))
    };
    let assert_same = |what: &str| {
        assert!(theirs.run("lake", &["build", "Small.Middle"]).status.success());
        for part in ["olean", "olean.server", "olean.private", "ir", "ir.sig", "ilean"] {
            let [a, b] = [&ours, &theirs].map(|project| {
                let bytes = std::fs::read(project.folder.join(format!(".lake/build/lib/lean/Small/Middle.{part}")));
                // Warnings are kept there with the path of the source. Both paths have the same length.
                let bytes = bytes.unwrap();
                let at = bytes.windows(8).enumerate().filter(|(_, text)| *text == b"kept-one" || *text == b"kept-two");
                let places: Vec<usize> = at.map(|(place, _)| place).collect();
                places.into_iter().fold(bytes, |mut bytes, place| {
                    bytes[place..place + 8].copy_from_slice(b"the-same");
                    bytes
                })
            });
            assert!(a == b, "{what}: {part}");
        }
    };
    let (code, warnings, kept) = build(&["--fresh"]);
    assert_eq!((code, kept), (0, 0));
    assert_same("first");
    // The last proof changes, with a wrong one in between, and then goes back.
    for (proof, expected) in [("by decide", 0), ("by exact nothing", 1), ("by simp [before]", 0), ("by rfl", 0)] {
        write("Middle", &middle.replace("before 1 = 0 := by rfl", &format!("before 1 = 0 := {proof}")));
        let (code, now, kept) = build(&[]);
        assert_eq!(code, expected, "{proof}");
        // All commands before the last one.
        assert_eq!(kept, 11, "{proof}");
        if code == 0 {
            assert_eq!(now, warnings);
            assert_same(proof);
        }
    }
    // Another file that a kept command has read, and then another import.
    for project in [&ours, &theirs] {
        project.write("note.txt", "two");
    }
    let changed = middle.replace("by rfl\n", "by decide\n");
    write("Middle", &changed);
    let (code, _, kept) = build(&["--fresh"]);
    assert_eq!((code, kept), (0, 0));
    write("Base", &base.replace("0 => 7", "0 => 8"));
    write("Middle", &middle);
    let (code, _, kept) = build(&[]);
    assert_eq!((code, kept), (0, 0));
    for project in [&ours, &theirs] {
        project.write("note.txt", "three");
    }
    write("Middle", &changed);
    let (code, _, kept) = build(&[]);
    assert_eq!((code, kept), (0, 0));
}

/// Agents use both. Neither builds again what the other one has built, and Loial sees new files although its process has
/// read the old ones.
#[test]
#[ignore = "needs Lean and a built worker"]
fn lake_and_a_process_that_stays_take_turns() {
    let project = Project::new("turns");
    let leaf = ["Small/Leaf.lean"];
    assert_eq!(project.loial(&leaf).0, 0);
    // Lake builds an import that the process has read.
    project.write_module("Base", &BASE.replace("three : Nat := 3", "three : Nat := 4"));
    project.write_module("Middle", &MIDDLE.replace("three = 3", "three = 4"));
    assert!(project.run("lake", &["build", "Small.Middle"]).status.success());
    let (code, answer) = project.loial(&leaf);
    assert_eq!((code, names(&answer["unfinished"])), (1, vec!["Small.Leaf"]));
    project.write_module("Leaf", &LEAF.replace("= 3", "= 4"));
    let (code, answer) = project.loial(&leaf);
    assert_eq!((code, &answer["built"], &answer["finishedBefore"]), (0, &1.into(), &2.into()));
    let output = project.run("lake", &["build", "--no-build", "Small.Leaf"]);
    assert!(output.status.success(), "{output:?}");
    // Nothing is left of Lake's or Loial's files.
    std::fs::remove_dir_all(project.folder.join(".lake/build/lib")).unwrap();
    let (code, answer) = project.loial(&leaf);
    assert_eq!((code, &answer["built"]), (0, &3.into()));
}

/// The one who asked has gone, so the build ends. The next one starts from what is finished.
#[test]
#[ignore = "needs Lean and a built worker"]
fn an_interrupted_request_leaves_nothing_wrong() {
    let project = Project::new("interrupted");
    let leaf = ["Small/Leaf.lean"];
    assert_eq!(project.loial(&leaf).0, 0);
    let endless = "set_option maxHeartbeats 0 in\ntheorem endless : 1 = 2 := by\n  repeat (first | skip)\n";
    project.write_module("Leaf", &format!("{LEAF}\n{endless}"));
    let mut command = isolated(env!("CARGO_BIN_EXE_loial"), &project.folder, &project.settings());
    let mut child = command.args(["build", "Small/Leaf.lean"]).env("LOIAL_JOBS", "2").spawn().unwrap();
    std::thread::sleep(std::time::Duration::from_secs(3));
    assert!(child.try_wait().unwrap().is_none());
    child.kill().unwrap();
    child.wait().unwrap();
    assert!(!project.run("lake", &["build", "--no-build", "Small.Leaf"]).status.success());
    project.write_module("Leaf", &LEAF.replace("  exact three_eq", "  rfl"));
    let (code, answer) = project.loial(&leaf);
    assert_eq!((code, &answer["built"], &answer["finishedBefore"]), (0, &1.into(), &2.into()));
}

/// Everything above a file gets another key if a single byte differs.
#[test]
#[ignore = "needs Lean and a built worker"]
fn files_are_the_same_as_those_of_lake() {
    let project = Project::new("bytes");
    project.write_module("Derived", DERIVED);
    assert_eq!(project.loial(&[]).0, 0);
    assert_same_as_lake(&project);
}

/// Lean writes a namespace into a file unless a public import has it already. So the state for a file has to know which
/// imports are public, also if it was made from the state of a file that has them in another order or not public.
#[test]
#[ignore = "needs Lean and a built worker"]
fn namespaces_of_private_imports_are_registered_again() {
    let project = Project::new("namespaces");
    // An empty namespace isn't written at all, and `One` exists in `Init`.
    let space = |space: &str, name: &str| format!("public theorem {space}.of{name} : True := trivial\n");
    project.write_module("One", &format!("module\n\n{}", space("FirstSpace", "One")));
    project.write_module("Two", &format!("module\n\n{}", space("SecondSpace", "Two")));
    let files = [
        ("First", "public import Small.One\nimport Small.Two"),
        ("Swapped", "import Small.Two\npublic import Small.One"),
        ("Neither", "import Small.One\nimport Small.Two"),
        ("Both", "public import Small.One\npublic import Small.Two"),
        ("Late", "import Small.Two\nimport Small.Middle\npublic import Small.One"),
    ];
    for (name, imports) in files {
        let text = format!("module\n\n{imports}\n\n{}{}", space("FirstSpace", name), space("SecondSpace", name));
        project.write_module(name, &text);
    }
    assert_eq!(project.loial(&["-j", "1"]).0, 0);
    assert_same_as_lake(&project);
}

/// Two modules give attributes to a theorem of a third one. Lean notes both for whoever uses the theorem, in the order in
/// which the file imports them.
#[test]
#[ignore = "needs Lean and a built worker"]
fn modules_with_attributes_are_noted_in_the_order_of_the_imports() {
    let project = Project::new("attributes");
    let common = "public def size : Nat := 3\npublic theorem size_eq : size = 3 := by unfold size; rfl\n";
    project.write_module("Common", &format!("module\n\n{common}"));
    for (name, attribute) in [("One", "simp"), ("Two", "grind =")] {
        let text = format!("module\n\npublic import Small.Common\n\nattribute [{attribute}] size_eq\n");
        project.write_module(name, &text);
    }
    let files = [
        ("First", "import Small.One\nimport Small.Two"),
        ("Swapped", "import Small.Two\nimport Small.One"),
        ("Late", "import Small.Two\nimport Small.Middle\nimport Small.One"),
    ];
    for (name, imports) in files {
        project.write_module(
            name,
            &format!("module\n\n{imports}\n\ntheorem {name}.uses : size = 3 := by simp only [size_eq]\n"),
        );
    }
    assert_eq!(project.loial(&["-j", "1"]).0, 0);
    assert_same_as_lake(&project);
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
        // Nothing but the compiled file shows these.
        "set_option warn.sorry false in\ntheorem open_end : 1 = 2 := sorry\n",
        "set_option warn.sorry false\n@[expose] def open_end : 1 = 2 := sorry\n",
        "example : 1 = 2 := sorry\n",
        "set_option warn.sorry false\nexample : 1 = 2 := sorry\n",
        "axiom wish : 1 = 2\n",
    ];
    for text in texts {
        project.write_module("Base", &format!("{BASE}\n{text}"));
        for round in 0..3 {
            if round == 1 {
                // Lake accepts all of these.
                std::fs::remove_dir_all(project.folder.join(".lake/build")).unwrap();
                assert!(project.run("lake", &["build", "Small.Base"]).status.success());
            }
            let (code, answer) = project.loial(&[]);
            assert_eq!((code, unproved(&answer)), (1, 1), "{text}");
            assert!(!text.contains("open_end") || answer["unproved"][0][1] == "`sorry` in open_end", "{text}");
            assert_eq!(answer["unfinished"].as_array().unwrap().len(), 0, "{text}");
        }
        assert!(project.lake_agrees());
    }
    project.write("loial.toml", "allowed_axioms = [\"Small.wi*\", \"wish\"]");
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

/// `lean` doesn't say which other files it has read.
#[test]
#[ignore = "needs Lean and a built worker"]
fn other_files_count_also_when_lean_has_checked() {
    let project = Project::new("read-by-lean");
    std::fs::create_dir_all(project.folder.join("Mathlib/Tactic/Linter")).unwrap();
    project.write("Mathlib/Tactic/Linter/Header.lean", "");
    let lakefile = std::fs::read_to_string(project.folder.join("lakefile.toml")).unwrap();
    project.write("lakefile.toml", &format!("{lakefile}\n[[lean_lib]]\nname = \"Mathlib\"\nglobs = [\"Mathlib.+\"]\n"));
    let build = |module: &str| {
        let file = format!("Small/{module}.lean");
        let output = project.run(env!("CARGO_BIN_EXE_loial"), &["build", "--json", &file]);
        let answer: Value = serde_json::from_slice(&output.stdout).unwrap();
        (output.status.code().unwrap(), answer["checkedByLean"].as_u64().unwrap())
    };
    let head = "import Mathlib.Tactic.Linter.Header\n\nset_option warningAsError true\n\n";
    let same = |content: &str| format!("theorem same : {content} = \"1\" := by decide\n");
    project.write_module("Reads", &format!("{head}{}", same("(include_str \"x.txt\")")));
    // The text of this one doesn't show it.
    project.write_module("Macro", "import Lean\n\nmacro \"content\" : term => `(include_str \"x.txt\")\n");
    project.write_module("Hidden", &format!("import Small.Macro\n{head}{}", same("content")));
    for module in ["Reads", "Hidden"] {
        project.write("Small/x.txt", "1");
        assert_eq!(build(module), (0, 1), "{module}");
        project.write("Small/x.txt", "2");
        assert_eq!(build(module), (1, 1), "{module}");
    }
    // Others stay finished.
    project.write_module("Plain", &format!("{head}theorem plain : True := trivial\n"));
    assert_eq!(build("Plain"), (0, 1));
    assert_eq!(build("Plain"), (0, 0));
}

/// Whatever the reason is, a build ends.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_worker_that_stands_still_is_replaced() {
    let project = Project::new("still");
    project.write(
        "Small/Sleeps.lean",
        "module\n\nmeta import Lean.Elab.Command\n\nrun_cmd (IO.sleep 12000 : IO Unit)\ntheorem last : 1 + 1 = 2 := by decide\n",
    );
    std::fs::write(
        project.settings(),
        usual_settings(&project.folder, &json!({"builds": {"end_stuck_worker_after": "4s"}})),
    )
    .unwrap();
    let output = project.run(env!("CARGO_BIN_EXE_loial"), &["build", "--json"]);
    let text = String::from_utf8_lossy(&output.stdout);
    let answer: Value = serde_json::from_str(&text).unwrap_or_default();
    assert!(output.status.success(), "{text}{}", String::from_utf8_lossy(&output.stderr));
    assert_eq!(answer["checkedByLeanBecause"]["the worker has done nothing for 4 s"], 1, "{text}");
    assert!(project.lake_agrees());
}

/// A command that needs a stack of about 0.8 kB for each step.
fn deep(steps: u64) -> String {
    format!(
        "module\n\nmeta import Lean.Elab.Command\n\nmeta def steps : Nat → Nat\n  | 0 => 0\n  \
        | n + 1 => (steps n * 2 + n) % 1000003\n\nrun_cmd if steps {steps} = 1 then throwError \"unexpected\"\n\n\
        public theorem two : 1 + 1 = 2 := by decide\n"
    )
}

/// By default, Lean's threads have a stack of about 1 GB, so `--tstack=400000` forbids something.
#[test]
#[ignore = "needs Lean and a built worker"]
fn folders_heartbeats_and_the_stack_are_those_of_the_project() {
    let project = Project::new("arguments");
    project.write(
        "lakefile.toml",
        "name = \"small\"\nsrcDir = \"src\"\ndefaultTargets = [\"Small\", \"Above\"]\n\
        moreLeanArgs = [\"--tstack=400000\"]\n[leanOptions]\nmaxHeartbeats = 4000000\n\
        [[lean_lib]]\nname = \"Small\"\nglobs = [\"Small.+\"]\n\
        [[lean_lib]]\nname = \"Above\"\nsrcDir = \"..\"\n",
    );
    std::fs::create_dir_all(project.folder.join("src")).unwrap();
    std::fs::rename(project.folder.join("Small"), project.folder.join("src/Small")).unwrap();
    project.write("src/Small/Deep.lean", &deep(400_000));
    // More than 200,000 heartbeats, which is Lean's limit if nobody says anything.
    let long = "module\n\nmeta import Lean\n\ntheorem long : 1 + 1 = 2 := by\n  run_tac do\n    \
        IO.addHeartbeats 300000000\n    Lean.Core.checkMaxHeartbeats \"test\"\n  rfl\n";
    project.write("src/Small/Long.lean", long);
    project.write("Above.lean", "module\n\nimport Small.Deep\n\ntheorem above : 1 + 1 = 2 := two\n");
    // Nothing here is left to `lean`.
    let (code, answer) = project.loial(&[]);
    assert_eq!((code, &answer["built"]), (0, &7.into()), "{answer}");
    assert!(project.lake_agrees());
    for file in ["src/Small/Deep.lean", "src/Small/Long.lean", "Above.lean"] {
        let output = project.run(env!("CARGO_BIN_EXE_loial"), &["check", "--fresh", file]);
        let text = String::from_utf8_lossy(&output.stdout);
        assert!(output.status.success(), "{file}: {text}{}", String::from_utf8_lossy(&output.stderr));
        assert!(text.starts_with(&format!("checked {file}")), "{text}");
    }
    // This works with the usual stack, but not with that of the project.
    project.write("src/Small/Deep.lean", &deep(900_000));
    let output = project.run(env!("CARGO_BIN_EXE_loial"), &["check", "src/Small/Deep.lean"]);
    assert!(!output.status.success(), "{}", String::from_utf8_lossy(&output.stdout));
    let output = project.run(env!("CARGO_BIN_EXE_loial"), &["build", "Small.Deep"]);
    assert!(!output.status.success(), "{}", String::from_utf8_lossy(&output.stdout));
    assert!(!project.run("lake", &["build", "Small.Deep"]).status.success());
    let text = std::fs::read_to_string(project.folder.join("lakefile.toml")).unwrap();
    project.write("lakefile.toml", &text.replace("moreLeanArgs = [\"--tstack=400000\"]\n", ""));
    let output = project.run(env!("CARGO_BIN_EXE_loial"), &["check", "src/Small/Deep.lean"]);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stdout));
}

/// How many blocks of a module were replayed and searched when it was checked last.
fn counts(project: &Project, module: &str) -> (u64, u64) {
    let log = std::fs::read_to_string(project.folder.join(".lake/build/loial/log.jsonl")).unwrap();
    let mut checks = log.lines().map(|line| serde_json::from_str::<Value>(line).unwrap());
    let name = format!("Small.{module}");
    let check = checks.rfind(|entry| entry["step"] == "check" && entry["module"] == *name);
    let check = check.unwrap_or_else(|| panic!("{module} wasn't checked"));
    (check["replayed"].as_u64().unwrap(), check["searched"].as_u64().unwrap())
}

/// The modules that a compiled file needs, as `uses.lean` finds them.
fn uses(project: &Project, module: &str) -> [Vec<String>; 4] {
    let script = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/uses.lean");
    let file = format!(".lake/build/lib/lean/Small/{module}");
    let output = project.run("lake", &["env", "lean", "--run", script, &file]);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stdout));
    let answer: Value = serde_json::from_slice(&output.stdout).unwrap();
    ["noted", "used", "named", "linted"].map(|field| {
        let mut entries: Vec<String> = answer[field].as_array().unwrap().iter().map(Value::to_string).collect();
        entries.sort_unstable();
        entries
    })
}

/// A replayed file says that it needs what the text needs: modules of macros and of lemmas that leave no trace in a proof, and
/// those of names that led to nothing. Tools that write import lists rely on that.
#[test]
#[ignore = "needs Lean and a built worker"]
fn replayed_files_need_the_same_modules() {
    let project = Project::new("uses");
    project.write_module("Tools", "module\n\npublic section\n\nmacro \"finish\" : tactic => `(tactic| omega)\n");
    project.write_module("Twice", "module\n\n@[expose] public section\n\ndef twice (n : Nat) : Nat := 2 * n\n");
    let lemma = |text: &str| format!("module\n\npublic import Small.Twice\n\n@[expose] public section\n\n{text}\n");
    project.write_module("Rules", &lemma("@[simp] theorem twice_zero : twice 0 = 0 := rfl"));
    project.write_module("Idle", &lemma("theorem idle (n : Nat) : twice n + 1 ≠ 0 := by omega"));
    project.write_module("Fields", &lemma("theorem Nat.IsSmall.le {n : Nat} (h : n < 3) : n ≤ 3 := by omega"));
    let head = "module\n\nimport Small.Tools\nimport Small.Rules\nimport Small.Idle\nimport Small.Fields\n\n";
    // Lean notes a module once, and these come first.
    let early = "def early : { n : Nat // twice 0 = n ∧ n < 1 } := ⟨0, by simp, by finish⟩\n\n";
    let theorems = "theorem first : twice 0 + 0 = 0 ∧ True := by\n  simp   [idle] -- No comment.\n\n\
        theorem second (n : Nat) (h : n < 3) : n ≤ 3 ∧ twice 0 = 0 := by\n  constructor\n  · finish\n  · simp\n\n\
        theorem third (n : Nat) (h : n < 3) : n ≤ 3 ∧ twice 0 = 0 :=\n  ⟨by finish, by simp [idle]⟩\n\n\
        theorem fourth (n : Nat) (h : n < 3) : n ≤ 3 := by\n  open Nat in exact IsSmall.le h\n";
    let build = |module: &str, text: &str, options: &[&str]| {
        project.write_module(module, text);
        let (code, answer) = project.loial(options);
        assert_eq!(code, 0);
        assert_eq!(answer["incompleteUses"], serde_json::json!([]));
        counts(&project, module)
    };
    // Only slow searches are recorded.
    let parts: Vec<String> = (0..200).map(|number| format!("twice 0 + (n + {number}) = n + {number}")).collect();
    let slow =
        format!("theorem slow (n : Nat) : {} := by\n  constructor\n  all_goals simp [idle]\n", parts.join(" ∧ "));
    let theorems = &format!("{theorems}\n{slow}");
    let everything = ["--recordings", "searches"];
    for (options, whole, part) in [(&everything[..0], "Whole", "Part"), (&everything[..], "Other", "Piece")] {
        assert_eq!(build(whole, &format!("{head}{early}{theorems}"), options).0, 0);
        // The proofs move to a file without the first command, and spaces and comments change.
        let moved = theorems.replace("  simp   [idle] -- No comment.", "  -- A comment.\n  simp [ idle ]");
        let (replayed, searched) = build(part, &format!("{head}{moved}"), options);
        assert!(replayed > 0 && (searched == 0 || !options.is_empty()), "{replayed} {searched}");
        let [noted, used, named, _] = uses(&project, part);
        assert_eq!(project.loial(&[options, &["--fresh", &format!("Small/{part}.lean")]].concat()).0, 0);
        assert_eq!(counts(&project, part).0, 0);
        let [noted_by_lean, used_by_lean, named_by_lean, _] = uses(&project, part);
        assert!(noted_by_lean.iter().any(|use_| use_.contains("Small.Rules")), "{noted_by_lean:?}");
        let missing: Vec<_> = noted_by_lean.iter().filter(|use_| !noted.contains(use_)).collect();
        // What only a helper of the search uses is noted.
        let more = noted.iter().filter(|use_| !noted_by_lean.contains(use_));
        let more: Vec<&str> = more.map(|use_| use_.trim_matches('"').split(' ').next().unwrap()).collect();
        let is_used = |list: &[String], module: &str| list.iter().any(|name| name.trim_matches('"') == module);
        assert!(more.iter().all(|module| is_used(&used_by_lean, module)), "{more:?}");
        let lost = used_by_lean.iter().map(|name| name.trim_matches('"'));
        let lost: Vec<&str> = lost.filter(|name| !is_used(&used, name) && !more.contains(name)).collect();
        let unnamed: Vec<_> = named_by_lean.iter().filter(|name| !named.contains(name)).collect();
        let nothing = missing.is_empty() && lost.is_empty() && unnamed.is_empty();
        assert!(nothing, "not noted: {missing:?}\nnot used: {lost:?}\nnot named: {unnamed:?}");
        assert_eq!(named, named_by_lean);
    }
}

/// Linters that watch tactics say of a replayed proof that nothing in it ran. That must not get into the compiled file either.
#[test]
#[ignore = "needs Lean and a built worker"]
fn wrong_warnings_about_replays_are_not_kept() {
    let project = Project::new("lints");
    project.write_module(
        "Lints",
        "import Lean\nopen Lean Elab Command Linter\n\nregister_option linter.unusedTactic : Bool := { defValue := true }\n\n\
         initialize addLinter { run := fun stx => do\n  if let some block := stx.find? (·.isOfKind ``Parser.Tactic.tacticSeq) then\n    \
         logLint linter.unusedTactic block \"unused\" }\n",
    );
    let text = "import Small.Lints\n\ntheorem first (a b : Nat) : a + b = b + a := by omega\n";
    let build = |text: &str| {
        project.write_module("Linted", text);
        let (code, answer) = project.loial(&["Small/Linted.lean"]);
        assert_eq!(code, 0);
        (counts(&project, "Linted"), answer["warnings"].as_u64().unwrap(), uses(&project, "Linted")[3].len())
    };
    assert_eq!(build(text), ((0, 1), 1, 1));
    assert_eq!(build(&format!("{text}\ntheorem second : 1 < 2 := by decide\n")), ((1, 1), 1, 1));
}

/// Recordings of earlier versions don't say all that a text uses. They are still replayed, and each build says which files they
/// are in.
#[test]
#[ignore = "needs Lean and a built worker"]
fn incomplete_uses_are_reported() {
    let project = Project::new("incomplete-uses");
    let path = project.folder.join(".lake/build/loial/recordings/Small/Leaf.cbor");
    assert_eq!(project.loial(&[]).1["incompleteUses"], serde_json::json!([]));
    let mut file = RecordingFile::read(&path).unwrap();
    for recording in &mut file.recordings {
        let (effects, proof) = recording.text.split_once('\n').unwrap();
        let mut effects: Value = serde_json::from_str(effects).unwrap();
        assert!(effects.as_object_mut().unwrap().remove("names").is_some());
        recording.text = format!("{effects}\n{proof}");
    }
    file.write(&path).unwrap();
    project.write_module("Leaf", &format!("{LEAF}\ntheorem more : 1 < 2 := by decide\n"));
    let (none, leaf) = (serde_json::json!([]), serde_json::json!(["Small.Leaf"]));
    let listed = |arguments: &[&str]| {
        let (code, answer) = project.loial(arguments);
        assert_eq!(code, 0);
        (answer["replayed"].as_u64().unwrap(), answer["incompleteUses"].clone())
    };
    assert_eq!(listed(&[]), (1, leaf.clone()));
    // Also if there is nothing to build, for files that are named.
    assert_eq!(listed(&["Small/Leaf.lean", "Small/Base.lean"]), (0, leaf.clone()));
    assert_eq!(listed(&[]), (0, none.clone()));
    assert_eq!(listed(&["--fresh", "Small/Leaf.lean"]), (0, none.clone()));
    assert_eq!(listed(&["Small/Leaf.lean"]), (0, none.clone()));
    project.write_module("Leaf", &format!("{LEAF}\ntheorem more : 1 < 3 := by decide\n"));
    assert_eq!(listed(&[]), (1, none.clone()));
}

/// Three parts, of which each has what it needs. The last one uses a macro of its own, and that uses another one.
const PARTS: [&str; 3] = [
    "theorem First.adds (a b : Nat) : a + b = b + a := by omega\n\n\
     theorem First.decides : 3 < 5 := by decide\n",
    "section\nvariable (n : Nat)\n\n/-- A \"doc\" comment. -/\ndef Second.half : Nat := n / 2\n\n\
     theorem Second.small : Second.half n ≤ n := by\n  unfold Second.half\n  omega\nend\n",
    "namespace Third\nopen Nat\n\nlocal macro \"finish\" : tactic => `(tactic| omega)\n\
     local syntax \"close\" \"it\" : tactic\nlocal macro_rules\n  | `(tactic| close it) => `(tactic| finish)\n\n\
     set_option maxHeartbeats 1000000 in\n@[simp] theorem less (a b : Nat) (h : a < b) : a ≤ b := by close it\n\n\
     theorem local_syntax (a : Nat) (h : a < 3) : a ≤ 7 := by\n  finish\nend Third\n",
];

/// Proofs are replayed in other surroundings: with more imports and definitions, in a file with another name, and in parts.
#[test]
#[ignore = "needs Lean and a built worker"]
fn proofs_are_replayed_in_other_surroundings() {
    let project = Project::new("surroundings");
    let whole = PARTS.join("\n");
    // Its macros are for syntax of its own, so nobody else notices them.
    project.write_module(
        "Macros",
        "macro \"other\" : tactic => `(tactic| trivial)\nmacro \"⟪\" t:term \"⟫\" : term => pure t\n",
    );
    project.write_module("Whole", &format!("import Small.Base\n\n{whole}"));
    assert_eq!(project.loial(&[]).0, 0);
    assert_eq!(counts(&project, "Whole"), (0, 5));
    let build = |module: &str, text: &str| {
        project.write_module(module, text);
        assert_eq!(project.loial(&[]).0, 0);
        counts(&project, module)
    };
    let imports = "import Small.Base\nimport Small.Macros\n";
    assert_eq!(build("Whole", &format!("{imports}\n{whole}")), (5, 0), "with another import");
    let more = "-- A comment with \"\n/-! More. -/\nnoncomputable section\nuniverse u v\nvariable {α : Type u}\n\
                def unrelated (a : α) : α := a\ninstance : Inhabited (Fin 3) := ⟨0⟩\n\
                @[simp] theorem unrelated_eq (a : α) : unrelated a = a := rfl\n\
                structure Pair where\n  first : Nat\n  second : Nat\nend\nlocal notation \"⟦\" a \"⟧\" => unrelated a\n";
    assert_eq!(build("Whole", &format!("{imports}{more}\n{whole}")), (5, 0), "with other commands above");
    std::fs::remove_file(project.folder.join("Small/Whole.lean")).unwrap();
    assert_eq!(build("Renamed", &format!("{imports}{more}\n{whole}")), (5, 0), "in a file with another name");
    // The old file is gone long before its parts are built.
    std::fs::remove_file(project.folder.join("Small/Renamed.lean")).unwrap();
    std::fs::remove_file(project.folder.join(".lake/build/loial/recordings/Small/Whole.cbor")).unwrap();
    assert_eq!(project.loial(&[]).0, 0);
    project.write_module("First", &format!("{}\ntheorem wrong : 1 = 2 := by decide\n", PARTS[0]));
    assert_eq!(project.loial(&[]).0, 1);
    project.write_module("First", PARTS[0]);
    project.write_module("Second", PARTS[1]);
    project.write_module("Third", &format!("import Small.Second\n{}", PARTS[2]));
    assert_eq!(project.loial(&[]).0, 0);
    let all = ["First", "Second", "Third"].map(|part| counts(&project, part));
    assert_eq!(all, [(2, 0), (1, 0), (2, 0)], "in parts");
    // The old file stays, with less in it, and nothing says that its parts come first.
    project
        .write_module("Fourth", &whole.replace("Third", "Fourth").replace("Second", "Sixth").replace("First", "Fifth"));
    assert_eq!(project.loial(&[]).0, 0);
    let rename = |part: &str| part.replace("Third", "Fourth").replace("Second", "Sixth").replace("First", "Fifth");
    project.write_module("Fourth", &rename(PARTS[2]));
    project.write_module("Sixth", &rename(PARTS[1]));
    assert_eq!(project.loial(&[]).0, 0);
    assert_eq!([counts(&project, "Fourth"), counts(&project, "Sixth")], [(2, 0), (1, 0)]);
    assert!(project.lake_agrees());
}

/// Two files can have private definitions of the same name, and macros can bring both into a third one.
#[test]
#[ignore = "needs Lean and a built worker"]
fn private_definitions_of_other_files_are_told_apart() {
    let project = Project::new("private-apart");
    let hidden = |word: &str, value: u8| {
        format!("private def hidden : Nat := {value}\n\nmacro \"{word}\" : term => `(hidden)\n")
    };
    project.write_module("Left", &hidden("leftValue", 1));
    project.write_module("Right", &hidden("rightValue", 2));
    let middle = |word: &str| format!("import Small.Left\nimport Small.Right\n\ndef chosen : Nat := {word}\n");
    project.write_module("Chosen", &middle("leftValue"));
    project.write_module("Uses", "import Small.Chosen\n\ntheorem chosen_is_one : chosen = 1 := by\n  decide\n");
    let (code, _) = project.loial(&[]);
    assert_eq!(code, 0);
    project.write_module("Chosen", &middle("rightValue"));
    let (code, answer) = project.loial(&[]);
    assert_eq!((code, names(&answer["unfinished"])), (1, vec!["Small.Uses"]));
}

/// Lean's pool takes the oldest task first, and a file with many long proofs makes all of its tasks at once.
#[test]
#[ignore = "needs Lean and a built worker"]
fn short_files_do_not_wait_for_all_proofs_of_a_long_one() {
    let project = Project::new("turns");
    for file in ["Base", "Middle", "Leaf", "Old"] {
        std::fs::remove_file(project.folder.join(format!("Small/{file}.lean"))).unwrap();
    }
    let proofs = |name: &str, count: usize, size: usize| -> String {
        let head = "module\n\npublic section\n\nset_option maxRecDepth 100000\n";
        let proofs = (0..count).map(|number| {
            format!(
                "\ntheorem {name}{number} : ∀ a b : Fin {size}, a.val + b.val + {number} = b.val + a.val + {number} := by\n  \
                 decide\n"
            )
        });
        std::iter::once(head.to_string()).chain(proofs).collect()
    };
    project.write_module("Long", &proofs("long", 30, 35));
    project.write_module("Short", &proofs("short", 5, 2));
    assert_eq!(project.loial(&[]).0, 0);
    let log = std::fs::read_to_string(project.folder.join(".lake/build/loial/log.jsonl")).unwrap();
    let time = |module: &str| {
        let steps = log.lines().map(|line| serde_json::from_str::<Value>(line).unwrap());
        steps.filter(|step| step["module"] == module).find_map(|step| step["milliseconds"].as_u64()).unwrap()
    };
    let (long, short) = (time("Small.Long"), time("Small.Short"));
    eprintln!("{long} ms and {short} ms");
    assert!(short * 3 < long, "{short} ms beside a file with {long} ms");
}

/// Private names contain the name of the file, and so do those of theorems that Lean makes there for itself.
#[test]
#[ignore = "needs Lean and a built worker"]
fn proofs_with_private_names_move_to_other_files() {
    let project = Project::new("private-names");
    project.write_module(
        "Defined",
        "module\n\n@[expose] public section\n\ndef half : Nat → Nat\n  | 0 => 0\n  | 1 => 0\n  | n + 2 => half n + 1\n\n\
         def kind (n : Nat) : Nat := match n with\n  | 0 => 5\n  | _ + 1 => 6\n",
    );
    let head = "module\n\npublic import Small.Defined\n";
    let helpers = |bound: &str| {
        format!(
            "structure Pair where\n  first : Nat\n  second : first = 2\n\n\
             theorem helper (n : Nat) (h : n = {bound}) : half (n + 2) = 2 := by\n  subst h\n  simp [half]\n\n"
        )
    };
    let hide = |text: &str| text.replace("structure", "private structure").replace("theorem", "private theorem");
    let users = "public theorem uses : half 4 = 2 := by\n  exact helper 2 rfl\n\n\
                 public theorem simplifies (n : Nat) : half (n + 4) = half n + 2 ∧ kind 0 = 5 := by\n  simp [half, kind]\n\n\
                 private theorem projects (p : Pair) : p.first < 3 := by\n  have := p.2\n  omega\n";
    let build = |module: &str, text: &str| {
        project.write_module(module, &format!("{head}{text}"));
        let (code, _) = project.loial(&[]);
        (code, counts(&project, module))
    };
    assert_eq!(build("Whole", &format!("{}{users}", hide(&helpers("2")))), (0, (0, 4)));
    std::fs::remove_file(project.folder.join("Small/Whole.lean")).unwrap();
    assert_eq!(build("Renamed", &format!("{}{users}", hide(&helpers("2")))), (0, (4, 0)));
    std::fs::remove_file(project.folder.join("Small/Renamed.lean")).unwrap();
    // The helpers go to a file of their own and become public.
    assert_eq!(build("Helpers", &format!("\npublic section\n\n{}", helpers("2"))), (0, (1, 0)));
    assert_eq!(build("Users", &format!("import Small.Helpers\n\n{users}")), (0, (3, 0)));
    assert!(project.lake_agrees());
    // The same names, but another statement.
    project.write_module(
        "Helpers",
        &format!("{head}\npublic section\n\n{}", helpers("3").replace("= 2 := by", "= 2 ∨ True := by")),
    );
    let (code, answer) = project.loial(&[]);
    assert_eq!((code, names(&answer["unfinished"])), (1, vec!["Small.Users"]));
}

/// A process that stays doesn't run the commands above a change again. What they are still counts for the blocks below.
#[test]
#[ignore = "needs Lean and a built worker"]
fn commands_that_stay_count_for_new_blocks() {
    let project = Project::new("staying");
    let text = |last: &str| {
        format!("import Small.Base\n\n{}\ntheorem last (a : Nat) (h : a < 3) : a ≤ 7 := by {last}\n", PARTS.join("\n"))
    };
    let file = ["Small/Whole.lean"];
    let build = |text: &str| {
        project.write_module("Whole", text);
        assert_eq!(project.loial(&file).0, 0);
        counts(&project, "Whole")
    };
    build(&text("omega"));
    build(&text("exact Nat.le_trans (Nat.le_of_lt h) (by decide)"));
    let whole = text("exact Nat.le_trans (Nat.le_of_lt h) (by decide)");
    assert_eq!(build(&whole.replacen("import", "import Small.Leaf\nimport", 1)), (6, 0));
}

/// Most macros of a file are only for some of its proofs. The others are replayed without them, or after a change of them.
#[test]
#[ignore = "needs Lean and a built worker"]
fn local_macros_count_only_for_proofs_that_use_them() {
    let project = Project::new("local-macros");
    let part = |name: &str, tactic: &str| {
        format!(
            "local syntax \"{name}_it\" (term)? : tactic\nlocal macro_rules\n  | `(tactic| {name}_it) => `(tactic| {tactic})\n  \
             | `(tactic| {name}_it $h) => `(tactic| first | exact $h | {tactic})\n\n\
             theorem {name} : 2 + 2 = 4 := by {name}_it\n\n"
        )
    };
    let infix = |value: &str| {
        format!(
            "local syntax:65 term:65 \" ⊕⊕ \" term:66 : term\nlocal macro_rules | `($a ⊕⊕ $b) => `({value})\n\n\
             theorem sum : 2 + 2 = 4 := by\n  have := 1 ⊕⊕ 2\n  decide\n\n"
        )
    };
    let build = |module: &str, text: &str| {
        project.write_module(module, text);
        assert_eq!(project.loial(&[]).0, 0);
        counts(&project, module)
    };
    let (first, second, third) = (part("first", "decide"), part("second", "decide"), infix("$a + $b"));
    build("Whole", &format!("{first}{second}{third}"));
    assert_eq!(build("Whole", &format!("{first}{}{third}", part("second", "omega"))), (2, 1));
    assert_eq!(build("Whole", &format!("{first}{}{}", part("second", "omega"), infix("$a * $b"))), (2, 1));
    assert_eq!(build("First", &first), (1, 0));
    assert_eq!(build("Third", &infix("$a * $b")), (1, 0));
    // One rule for other syntax is enough to count for all proofs below, and `first` is above.
    let mixed = format!(
        "{first}local macro_rules\n  | `(tactic| first_it) => `(tactic| rfl)\n  | `(tactic| trivial) => `(tactic| rfl)\n\n"
    );
    assert_eq!(build("Whole", &format!("{mixed}{}", part("second", "omega"))), (1, 1));
}

/// A macro counts with the macros of other files that its result uses. New rules for syntax that was there before count, too.
#[test]
#[ignore = "needs Lean and a built worker"]
fn macros_of_several_files_count_together() {
    let project = Project::new("several-macros");
    let inner = |tactic: &str| format!("macro \"inner\" : tactic => `(tactic| {tactic})\n");
    project.write_module("Inner", &inner("decide"));
    project.write_module("Outer", "import Small.Inner\nmacro \"outer\" : tactic => `(tactic| inner)\n");
    project.write_module("Rules", "macro_rules | `(tactic| trivial) => `(tactic| omega)\n");
    let user = |imports: &str| {
        format!("{imports}theorem first : 2 + 2 = 4 := by outer\n\ntheorem second : 2 + 3 = 5 := by decide\n")
    };
    project.write_module("User", &user("import Small.Outer\n"));
    let build = || {
        assert_eq!(project.loial(&[]).0, 0);
        counts(&project, "User")
    };
    assert_eq!(build(), (0, 2));
    project.write_module("Inner", &inner("omega"));
    assert_eq!(build(), (1, 1));
    // The order of the imports doesn't matter, and neither do macros of others.
    project.write_module("Zero", "macro \"zero\" : tactic => `(tactic| rfl)\n");
    project.write_module("User", &user("import Small.Zero\nimport Small.Outer\n"));
    assert_eq!(build(), (2, 0));
    // Any macro could lead to these rules.
    project.write_module("User", &user("import Small.Outer\nimport Small.Rules\n"));
    assert_eq!(build(), (0, 2));
}

/// Each case is a file before and after a change. Afterwards, none of its proofs may be replayed, although the words and the
/// goals of the blocks are the same.
#[test]
#[ignore = "needs Lean and a built worker"]
fn changes_of_what_a_block_means_are_noticed() {
    let project = Project::new("meanings");
    project.write_module(
        "Scoped",
        "def Red.one : Nat := 1\ndef Blue.one : Nat := 2\nnamespace Quick\nscoped macro \"go\" : tactic => `(tactic| omega)\nend Quick\n\
         namespace Slow\nscoped macro \"go\" : tactic => `(tactic| decide)\nend Slow\n\
         @[simp] def g (n : Nat) : Nat := n\n",
    );
    let simple = "theorem t : (2 : Nat) + 2 = 4 := by";
    let cases: [(&str, String, String); 12] = [
        (
            "Open",
            format!("open Red\n{simple}\n  have := one\n  decide\n"),
            format!("open Blue\n{simple}\n  have := one\n  decide\n"),
        ),
        ("OpenScoped", format!("open scoped Quick\n{simple} go\n"), format!("open scoped Slow\n{simple} go\n")),
        ("Namespace", format!("namespace Quick\n{simple} go\n"), format!("namespace Slow\n{simple} go\n")),
        ("Option", format!("{simple} decide\n"), format!("set_option maxRecDepth 700\n{simple} decide\n")),
        (
            "OptionIn",
            format!("set_option maxRecDepth 600 in\n{simple} decide\n"),
            format!("set_option maxRecDepth 700 in\n{simple} decide\n"),
        ),
        (
            "Attribute",
            "theorem h (n : Nat) : g n = n := rfl\nattribute [local simp] h\ntheorem t : g 2 = 2 := by simp\n".into(),
            "theorem h (n : Nat) : g n = n := rfl\ntheorem t : g 2 = 2 := by simp\n".into(),
        ),
        (
            "AttributeOfTheorem",
            "@[local simp] theorem h (n : Nat) : g n = n := rfl\ntheorem t : g 2 = 2 := by simp\n".into(),
            "theorem h (n : Nat) : g n = n := rfl\ntheorem t : g 2 = 2 := by simp\n".into(),
        ),
        (
            "Notation",
            format!("local notation \"two\" => (2 : Nat)\n{simple}\n  have := two\n  decide\n"),
            format!("local notation \"two\" => (3 : Nat)\n{simple}\n  have := two\n  decide\n"),
        ),
        (
            "Macro",
            format!(
                "local macro \"inner\" : tactic => `(tactic| decide)\nlocal macro \"outer\" : tactic => `(tactic| inner)\n{simple} outer\n"
            ),
            format!(
                "local macro \"inner\" : tactic => `(tactic| omega)\nlocal macro \"outer\" : tactic => `(tactic| inner)\n{simple} outer\n"
            ),
        ),
        (
            "Rules",
            format!(
                "local syntax \"mine\" : tactic\nlocal macro_rules | `(tactic| mine) => `(tactic| decide)\n{simple} mine\n"
            ),
            format!(
                "local syntax \"mine\" : tactic\nlocal macro_rules | `(tactic| mine) => `(tactic| omega)\n{simple} mine\n"
            ),
        ),
        (
            "RulesOfOthers",
            format!("{simple} trivial\n"),
            format!("local macro_rules | `(tactic| trivial) => `(tactic| omega)\n{simple} trivial\n"),
        ),
        (
            "Helper",
            format!(
                "theorem helper : 4 = 4 := rfl\nlocal macro \"use_it\" : tactic => `(tactic| exact helper)\n{simple} use_it\n"
            ),
            format!(
                "theorem helper : 2 + 2 = 4 := rfl\nlocal macro \"use_it\" : tactic => `(tactic| exact helper)\n{simple} use_it\n"
            ),
        ),
    ];
    let write = |second: bool| {
        for (name, before, after) in &cases {
            let text = if second { after } else { before };
            // Their names must not meet.
            project.write_module(
                name,
                &format!("import Small.Scoped\n{}", text.replace("theorem t ", &format!("theorem t{name} "))),
            );
        }
    };
    write(false);
    assert_eq!(project.loial(&[]).0, 0);
    // Another import makes a file be checked again, and shows that the blocks would be replayed.
    project.write_module(
        "Scoped",
        &(std::fs::read_to_string(project.folder.join("Small/Scoped.lean")).unwrap() + "def more : Nat := 1\n"),
    );
    assert_eq!(project.loial(&[]).0, 0);
    for (name, ..) in &cases {
        assert_eq!(counts(&project, name), (1, 0), "{name} before");
    }
    write(true);
    project.loial(&[]);
    for (name, ..) in &cases {
        assert_eq!(counts(&project, name).0, 0, "{name} after");
    }
}

/// What no longer counts for a recording can still make its theorem false. Lean elaborates the statement anew, and then the
/// goal is another one, or the kernel refuses the proof.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_theorem_that_becomes_false_is_never_replayed() {
    let project = Project::new("false");
    project.write_module("Two", "def number : Nat := 2\ninstance : Inhabited (Fin 3) := ⟨2⟩\n");
    project.write_module("Three", "def number : Nat := 3\ninstance : Inhabited (Fin 3) := ⟨1⟩\n");
    let cases = [
        ("Import", "import Small.Two\ntheorem t : number = 2 := by decide\n", "Small.Two", "Small.Three"),
        (
            "ImportedInstance",
            "import Small.Two\ntheorem t : (default : Fin 3) = 2 := by decide\n",
            "Small.Two",
            "Small.Three",
        ),
        ("Definition", "def f : Nat := 2\ntheorem t : f = 2 := by decide\n", ":= 2\n", ":= 3\n"),
        (
            "Below",
            "def f : Nat := 2\ndef g : Nat := f\ntheorem t : g = 2 := by decide\n",
            "f : Nat := 2",
            "f : Nat := 3",
        ),
        (
            "Instance",
            "structure A where\n  n : Nat\n  deriving DecidableEq\ninstance : Add A := ⟨fun a _ => a⟩\n\
             theorem t : (A.mk 1 + A.mk 2) = A.mk 1 := by decide\n",
            "fun a _ => a",
            "fun _ a => a",
        ),
        (
            "Structure",
            "structure A where\n  n : Nat := 2\ntheorem t : ({} : A).n = 2 := by decide\n",
            "Nat := 2\n",
            "Nat := 3\n",
        ),
        (
            "Theorem",
            "theorem h (n : Nat) (_ : n < 2) : n * n < 3 := by\n  have : n = 0 ∨ n = 1 := by omega\n  rcases this with rfl | rfl <;> decide\n\
             theorem t (n : Nat) (_ : n < 2) : n * n < 3 := by\n  apply h\n  assumption\n",
            "n < 2) : n * n < 3 := by\n  have",
            "n < 1) : n * n < 3 := by\n  have",
        ),
        ("Variable", "variable (n : Nat) (h : n = 2)\ninclude h\ntheorem t : n < 3 := by omega\n", "n = 2", "n = 3"),
        ("BinderType", "variable (n : Fin 3)\ntheorem t : n.val < 3 := by omega\n", "Fin 3", "Fin 4"),
        (
            "Section",
            "section\nvariable (n : Fin 3)\ntheorem t : n.val < 3 := by omega\nend\n",
            "(n : Fin 3)\n",
            "(n : Fin 3)\nend\nsection\nvariable (n : Fin 4)\n",
        ),
        (
            "Universe",
            "universe u\nvariable (a : Type u)\ntheorem t (x : a) : x = x := by exact rfl\n",
            "universe u\n",
            "universe v\n",
        ),
        ("Comment", "def f : Nat := 2 -- + 1\ntheorem t : f = 2 := by decide\n", "-- + 1", "+ 1"),
        (
            "Namespace",
            "namespace A\ndef f : Nat := 2\nend A\nnamespace B\ndef f : Nat := 3\nend B\nopen A\ntheorem t : f = 2 := by decide\n",
            "open A",
            "open B",
        ),
        (
            "Notation",
            "local notation \"two\" => (2 : Nat)\ntheorem t : two = 2 := by decide\n",
            "(2 : Nat)",
            "(3 : Nat)",
        ),
    ];
    let text = |name: &str, text: &str| text.replace("theorem t ", &format!("theorem t{name} "));
    for (name, before, ..) in cases {
        project.write_module(name, &text(name, before));
    }
    assert_eq!(project.loial(&[]).0, 0);
    for (name, before, old, new) in cases {
        assert!(before.contains(old), "{name}");
        project.write_module(name, &text(name, &before.replacen(old, new, 1)));
    }
    let expected: Vec<String> = cases.iter().map(|case| format!("Small.{}", case.0)).collect();
    let mut expected: Vec<&str> = expected.iter().map(String::as_str).collect();
    expected.sort_unstable();
    let (code, answer) = project.loial(&[]);
    assert_eq!((code, names(&answer["unfinished"])), (1, expected.clone()));
    // Lean says the same of each.
    let (code, answer) = project.loial(&["--fresh"]);
    assert_eq!((code, names(&answer["unfinished"])), (1, expected));
}

/// A goal can contain the proof of the block before it. That counts only by what it proves, and data counts in full.
#[test]
#[ignore = "needs Lean and a built worker"]
fn proofs_in_a_goal_count_by_their_statements() {
    let project = Project::new("proofs-in-goals");
    let changes = |name: &str, before: &str, old: &str, new: &str| {
        assert!(before.contains(old), "{name}");
        let text = |text: &str| text.replace("theorem t", &format!("theorem t{name}"));
        project.write_module(name, &text(before));
        assert_eq!(project.loial(&[]).0, 0, "{name}");
        project.write_module(name, &text(&before.replacen(old, new, 1)));
        let (code, answer) = project.loial(&[]);
        let fresh = |answer: &Value| names(&answer["unfinished"]).join(" ");
        let found = (counts(&project, name), code, fresh(&answer));
        let (code, answer) = project.loial(&["--fresh"]);
        assert_eq!((found.1, &found.2), (code, &fresh(&answer)), "{name}");
        std::fs::remove_file(project.folder.join(format!("Small/{name}.lean"))).unwrap();
        (found.0, found.1)
    };
    let pair = "theorem t : ∃ s : {n : Nat // n < 10}, s.1 = 3 :=\n  let s : {n : Nat // n < 10} := ⟨3, by decide⟩\n  \
                let f (k : Nat) : {n : Nat // k ≤ n} := ⟨k + s.1, by omega⟩\n  \
                have h : ∀ k, (f k).1 = k + 3 := by intro k; rfl\n  ⟨s, by exact (h 0 ▸ rfl)⟩\n";
    assert_eq!(changes("Neighbor", pair, "3, by decide", "3, by omega"), ((3, 1), 0));
    assert_eq!(changes("Binder", pair, "by omega", "by exact Nat.le_add_right k _"), ((3, 1), 0));
    // From here on, the later block is wrong after the change.
    let cases = [
        ("Subtype", pair, "⟨3, by", "⟨4, by"),
        ("BelowBinder", pair, "⟨k + s.1, by", "⟨k + s.1 + 1, by"),
        (
            "Instance",
            "theorem t : True :=\n  let i : Inhabited Nat := ⟨3⟩\n  have h : i.default = 3 := by rfl\n  trivial\n",
            "⟨3⟩",
            "⟨4⟩",
        ),
        (
            "LocalSimp",
            "class Size (α : Type) where\n  size : Nat\n\ntheorem t : True :=\n  let i : Size Nat := ⟨3⟩\n  \
             have h : i.size = 3 := by simp [Size.size, i]\n  trivial\n",
            "⟨3⟩",
            "⟨4⟩",
        ),
        (
            "GlobalSimp",
            "class Size (α : Type) where\n  size : Nat\n\ninstance sizeOfNat : Size Nat := ⟨3⟩\n\n\
             theorem t : Size.size Nat = 3 := by simp [Size.size]\n",
            "⟨3⟩",
            "⟨4⟩",
        ),
        (
            "Decidable",
            "theorem t (p : Prop) (h : p) : True :=\n  let d : Decidable p := isTrue h\n  \
             have : @decide p d = true := by rfl\n  trivial\n",
            "isTrue h",
            "Classical.propDecidable p",
        ),
        (
            "AnySort",
            "def pick.{u} {α : Sort u} (a _ : α) : α := a\n\
             theorem t.{u} (α : Sort u) (f : α → Nat) (a b : α) : True :=\n  let x := pick a b\n  \
             have : f x = f a := by rfl\n  trivial\n",
            "pick a b\n",
            "pick b a\n",
        ),
        (
            "SameName",
            "theorem size : 1 < 3 := by decide\ntheorem t : True :=\n  let s := Fin.mk _ size\n  \
             have : s.rev.val = 1 := by decide\n  trivial\n",
            "1 < 3",
            "1 < 4",
        ),
    ];
    for (name, before, old, new) in cases {
        let ((replayed, _), code) = changes(name, before, old, new);
        assert_eq!(code, 1, "{name}");
        // What isn't affected can be replayed: the bounds of `Subtype` and `BelowBinder`.
        assert!(replayed == 0 || before == pair, "{name}");
    }
}

/// Where a file doesn't pass an import on, Lean derives private equation theorems for the functions from there, even if
/// another import already has public ones.
#[test]
#[ignore = "needs a built worker"]
fn a_replay_derives_the_same_equations() {
    let project = Project::new("equations");
    let function = "\n@[expose] def total : List Nat → Nat\n  | [] => 0\n  | first :: rest => first + total rest\n";
    project.write_module("Base", &format!("{BASE}{function}"));
    // The proof can name the function, but the statement can't.
    let theorem = "theorem NAME (a : Nat) : ∃ n, n = a := ⟨total [a], by simp [total]⟩\n";
    project.write_module("Middle", &format!("{MIDDLE}\n{}", theorem.replace("NAME", "one")));
    let leaf = theorem.replace("NAME", "other");
    project
        .write_module("Leaf", &format!("module\n\nimport Small.Middle\nimport Small.Base\n\npublic section\n\n{leaf}"));
    assert_eq!(project.loial(&[]).0, 0);
    let compiled = |name: &str| project.folder.join(".lake/build/lib/lean/Small").join(name);
    for name in ["Middle", "Leaf"] {
        let searched = std::fs::read(compiled(&format!("{name}.olean"))).unwrap();
        std::fs::remove_file(compiled(&format!("{name}.trace"))).unwrap();
        let (code, answer) = project.loial(&[&format!("Small/{name}.lean")]);
        assert_eq!((code, &answer["built"]), (0, &Value::from(1)));
        assert_ne!(answer["replayed"], 0);
        assert!(std::fs::read(compiled(&format!("{name}.olean"))).unwrap() == searched, "{name} differs");
    }
    // This one finds them in an import, and then no longer. The proof itself doesn't use them.
    let text = "theorem last : ∃ n, n = 1 := by\n  have : 1 = 1 := by simp [total]\n  exact ⟨1, this⟩\n";
    let last = |import: &str| format!("module\n\npublic import Small.{import}\n\npublic section\n\n{text}");
    project.write_module("Last", &last("Middle"));
    assert_eq!(project.loial(&["Small/Last.lean"]).0, 0);
    project.write_module("Last", &last("Base"));
    let (code, answer) = project.loial(&["Small/Last.lean"]);
    assert_eq!((code, &answer["replayed"]), (0, &Value::from(1)));
    let replayed = std::fs::read(compiled("Last.olean")).unwrap();
    let (code, answer) = project.loial(&["--fresh", "Small/Last.lean"]);
    assert_eq!((code, &answer["replayed"]), (0, &Value::from(0)));
    assert!(std::fs::read(compiled("Last.olean")).unwrap() == replayed);
}
