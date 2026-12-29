//! `loial check` in small projects, from the command line. Most cases are ways to get a wrong "checked".
//!
//! This needs a built worker, and `lean` and `lake` on the path:
//! `cargo test --test check -- --ignored`.

mod changes;
#[path = "../common/mod.rs"]
mod common;
mod passed;
mod replays;
mod reuse;

use common::settings::{end, isolated, usual_settings};
use common::{worker_folder, worker_path};
use serde_json::{Value, json};
use std::path::PathBuf;
use std::process::{Child, Command, Output, Stdio};
use std::time::{Duration, Instant};

const BASE: &str = "module

public section
namespace Small

def two : Nat := 2

/-- Its value matters to those who unfold it. -/
@[expose] def three : Nat := 3

theorem two_pos : 0 < three := by decide

private theorem hidden : 1 + 1 = 2 := by decide

end Small
";

const MIDDLE: &str = "module

public import Small.Base

public section
namespace Small

theorem three_eq : three = 3 := by rfl

theorem unrelated (a b : Nat) : a + b = b + a := by omega

end Small
";

const LEAF: &str = "module

public import Small.Middle

public section
namespace Small

theorem first (a : Nat) : a + 0 = a := by simp

theorem uses : three + 0 = 3 := by
  rw [Nat.add_zero]
  exact three_eq

theorem last (a b : Nat) (h : a < b) : a ≤ b := by omega

end Small
";

const OTHER: &str = "module

public import Small.Base

public section

private theorem hidden : 2 + 2 = 4 := by decide

theorem other : 2 + 2 = 4 := hidden
";

struct Project {
    folder: PathBuf,
}

impl Project {
    fn new(name: &str) -> Project {
        let folder = std::env::temp_dir().join(format!("loial-check-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(folder.join("Small")).unwrap();
        let project = Project { folder: folder.canonicalize().unwrap() };
        let worker_folder = worker_folder();
        let toolchain = std::fs::read_to_string(worker_folder.join("lean-toolchain")).unwrap();
        project.write("lean-toolchain", &toolchain);
        project.write("lakefile.toml", "name = \"small\"\n[[lean_lib]]\nname = \"Small\"\nglobs = [\"Small.+\"]\n");
        project.write(".gitignore", ".lake\n");
        project.write("../settings.toml", &usual_settings(&project.folder, &json!({})));
        for (file, text) in [("Base", BASE), ("Middle", MIDDLE), ("Leaf", LEAF), ("Other", OTHER)] {
            project.write_module(file, text);
        }
        project.build(&["Leaf", "Other"]);
        project.run("git", &["init", "-q"]);
        project.run("git", &["add", "-A"]);
        let identity = ["-c", "user.name=test", "-c", "user.email=test@example.org"];
        project.run("git", &[&identity[..], &["commit", "-qm", "all"]].concat());
        project
    }

    fn write(&self, name: &str, text: &str) {
        std::fs::write(self.path(name), text).unwrap();
    }

    fn path(&self, name: &str) -> PathBuf {
        match name.strip_prefix("../") {
            Some(name) => self.folder.with_extension(name),
            None => self.folder.join(name),
        }
    }

    fn write_module(&self, name: &str, text: &str) {
        self.write(&format!("Small/{name}.lean"), text);
    }

    fn run(&self, program: &str, arguments: &[&str]) -> Output {
        let output = Command::new(program).args(arguments).current_dir(&self.folder).output().unwrap();
        assert!(output.status.success(), "{program} {arguments:?}: {output:?}");
        output
    }

    fn loial(&self, arguments: &[&str]) -> Command {
        let mut command = isolated(env!("CARGO_BIN_EXE_loial"), &self.folder, &self.path("../settings.toml"));
        command.args(arguments).args(["-j", "2"]);
        command
    }

    fn build(&self, modules: &[&str]) {
        assert!(self.lake_build(modules));
    }

    fn lake_build(&self, modules: &[&str]) -> bool {
        let targets: Vec<String> = modules.iter().map(|module| format!("Small.{module}")).collect();
        let mut command = Command::new("lake");
        // Files from Lake's cache of an earlier test wouldn't be in the project's folder.
        command.arg("build").args(targets).current_dir(&self.folder).env("LAKE_ARTIFACT_CACHE", "false");
        command.output().unwrap().status.success()
    }

    /// What Lean writes for importers of a file with this text. The project's own files stay as they are.
    fn visible_part(&self, text: &str) -> Vec<u8> {
        self.write(".lake/visible.lean", text);
        self.run("lake", &["env", "lean", "-o", ".lake/visible.olean", ".lake/visible.lean"]);
        std::fs::read(self.path(".lake/visible.olean")).unwrap()
    }

    /// The exit code and the output.
    fn check(&self, arguments: &[&str]) -> (i32, String) {
        read(self.loial(&[&["check", "--strict"], arguments].concat()).output().unwrap())
    }

    /// Lean's own opinion of a file, with its imports as they are now.
    fn lean_accepts(&self, module: &str) -> bool {
        self.lake_build(&[module])
    }

    fn expect(&self, arguments: &[&str], code: i32, texts: &[&str]) -> String {
        let (found, output) = self.check(arguments);
        assert_eq!(found, code, "{arguments:?}\n{output}");
        let start = ["checked", "rejected", "not checked"][code as usize];
        assert!(output.starts_with(start), "{output}");
        for text in texts {
            assert!(output.contains(text), "{text:?} isn't in\n{output}");
        }
        output
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        end(&self.folder, &self.path("../settings.toml"));
        let _ = std::fs::remove_file(self.path("../settings.toml"));
        let _ = std::fs::remove_dir_all(&self.folder);
    }
}

fn read(output: Output) -> (i32, String) {
    (output.status.code().unwrap(), String::from_utf8(output.stdout).unwrap())
}

fn wait(mut child: Child) -> (i32, String) {
    let start = Instant::now();
    while child.try_wait().unwrap().is_none() {
        assert!(start.elapsed() < Duration::from_secs(60), "no answer");
        std::thread::sleep(Duration::from_millis(20));
    }
    read(child.wait_with_output().unwrap())
}

const LEAF_FILE: &str = "Small/Leaf.lean";

/// What Lake says about the project depends on its variables, so there is one answer for each environment.
#[test]
#[ignore = "needs Lean and a built worker"]
fn lake_is_asked_once_for_each_environment() {
    let project = Project::new("asked");
    let is_asked = |cache: &str| {
        let output = project.loial(&["check", LEAF_FILE]).env("LAKE_ARTIFACT_CACHE", cache).output().unwrap();
        assert!(output.status.success(), "{output:?}");
        String::from_utf8(output.stderr).unwrap().contains("asking Lake about the project")
    };
    assert_eq!([is_asked("false"), is_asked("true")], [true, true]);
    assert_eq!([is_asked("false"), is_asked("true"), is_asked("false")], [false, false, false]);
    let text = std::fs::read_to_string(project.path("lakefile.toml")).unwrap();
    project.write("lakefile.toml", &format!("{text}\n# changed\n"));
    assert_eq!([is_asked("false"), is_asked("true"), is_asked("false")], [true, true, false]);
}

/// Lean declares helpers for a proof, and refuses to declare their names again. This also holds if the proof is reused.
#[test]
#[ignore = "needs Lean and a built worker"]
fn names_that_a_reused_proof_takes_stay_taken() {
    let project = Project::new("taken");
    for (name, header) in [("Plain", ""), ("Modern", "module\n\npublic section\n\n")] {
        let text = format!(
            "{header}theorem {name}.nested (n : Nat) (h : n < n) : False := by\n  simp only [Nat.lt_irrefl] at h\n\n\
             theorem {name}.pieces : (⟨3, by decide⟩ : Fin 5).val = 3 := by\n  \
             have h : ∀ x : Fin 5, x.val < 5 := by intro x; omega\n  exact (match h 3 with | _ => rfl)\n\n\
             theorem {name}.other : 1 + 1 = 2 := by decide\n"
        );
        project.write_module(name, &text);
        project.build(&[name]);
        project.run("git", &["add", "-A"]);
        project.run("git", &["-c", "user.name=test", "-c", "user.email=test@example.org", "commit", "-qm", "more"]);
        project.write_module(name, &text.replace("= 2 := by decide", "= 2 := by rfl"));
        let file = format!("Small/{name}.lean");
        project.expect(&[&file], 0, &["2 proofs from earlier"]);
        let clashes = [
            format!("theorem {name}.nested._simp_1_1 : True := trivial"),
            format!("theorem {name}.pieces._proof_1_1 : True := trivial"),
            format!("theorem {name}.pieces.match_1_2 : True := trivial"),
            // The full name counts, however it is written.
            format!("namespace {name}.pieces\n\ntheorem match_1_2 : True := trivial"),
            format!("private theorem {name}.nested._simp_1_1 : True := trivial"),
            format!("namespace {name}\n\nprivate theorem nested._simp_1_1 : True := trivial"),
        ];
        for clash in clashes {
            project.write_module("Clash", &format!("import Small.{name}\n\n{clash}\n"));
            let (code, answer) = project.check(&["Small/Clash.lean"]);
            assert_eq!(code, i32::from(!project.lean_accepts("Clash")), "{clash}\n{answer}");
            // In a file with `module`, what a proof makes is private, and its name stays free elsewhere.
            assert!(name == "Modern" || clash.contains("private") || code == 1, "{clash}\n{answer}");
        }
        // Lean's helpers always stand under the name of a declaration, so these are free. The last one uses a helper.
        let uses = if name == "Plain" { "\ndef uses := @Plain.nested._simp_1_1\n" } else { "" };
        let free =
            format!("theorem match_1_2 : True := trivial\n\nprivate theorem _simp_1_1 : True := trivial\n{uses}");
        project.write_module("Clash", &format!("import Small.{name}\n\n{free}"));
        project.expect(&["Small/Clash.lean"], 0, &[]);
        assert!(project.lean_accepts("Clash"));
        let twice = "theorem PREFIX.nested._simp_1_1 : True := trivial\n".replace("PREFIX", name);
        project.write_module(name, &format!("{text}\n{twice}"));
        project.expect(&[&file], 1, &["has already been declared"]);
        assert!(!project.lean_accepts(name));
    }
}

/// `simp` makes the theorem `Route.congr_simp` in the file. If the proof is reused, `simp` doesn't run, and the theorem isn't
/// there. Lean then makes it in the importer that names it.
#[test]
#[ignore = "needs Lean and a built worker"]
fn importers_can_name_what_a_reused_proof_did_not_make() {
    let project = Project::new("helpers");
    let route = "module\n\npublic section\n\n@[expose] def Route (n : Nat) (_ : 0 < n) : Prop := n = n\n\n\
                 theorem route (n : Nat) (h : 0 < n) (h' : 0 < n + 0) : Route (n + 0) h' = Route n h := by\n  \
                 simp only [Nat.add_zero]\n\ntheorem other : 1 + 1 = 2 := by decide\n";
    project.write_module("Route", route);
    let user = "import Small.Route\n\ntheorem user (n : Nat) (h : 0 < n) : Route n h = Route n h :=\n  \
                Route.congr_simp n n rfl h\n\ntheorem again (n : Nat) (h : 0 < n) (h' : 0 < n + 0) : \
                Route (n + 0) h' = Route n h := by\n  simp only [Nat.add_zero]\n";
    project.write_module("User", &format!("module\n\n{user}"));
    project.write_module("PlainUser", user);
    project.build(&["Route"]);
    // The text that the compiled file was made from.
    project.run("git", &["add", "-A"]);
    project.run("git", &["-c", "user.name=test", "-c", "user.email=test@example.org", "commit", "-qm", "more"]);
    project.write_module("Route", &route.replace("by decide", "by rfl"));
    let answer = project.expect(&["Small/Route.lean"], 0, &["1 proof from earlier"]);
    assert!(!answer.contains("gone"), "{answer}");
    project.expect(&["Small/User.lean", "Small/PlainUser.lean"], 0, &[]);
    assert!(project.lean_accepts("User") && project.lean_accepts("PlainUser"));
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn unchanged_files_and_edited_proofs() {
    let project = Project::new("edits");
    project.expect(&[], 2, &["no Lean file differs"]);
    let first = project.expect(&[LEAF_FILE], 0, &["Small/Leaf.lean", "3 reused, 0 anew"]);
    assert_eq!(first.lines().count(), 1, "{first}");
    project.write_module("Leaf", &LEAF.replace("  exact three_eq", "  have : True := trivial\n  exact three_eq"));
    project.expect(&[], 0, &["2 reused, 1 anew"]);
    // The other text again, which is known by now.
    project.write_module("Leaf", LEAF);
    project.expect(&[LEAF_FILE], 0, &[]);
    project.expect(&["--fresh", LEAF_FILE], 0, &["0 reused, 3 anew"]);
    let (code, output) = project.check(&["--json", LEAF_FILE]);
    let answer: Value = serde_json::from_str(&output).unwrap();
    assert!(code == 0 && answer["exit"] == 0 && answer["files"][0]["result"] == "checked", "{output}");
    let log = std::fs::read_to_string(project.path(".lake/build/loial/checks.jsonl")).unwrap();
    let times: Vec<u64> =
        log.lines().map(|line| serde_json::from_str::<Value>(line).unwrap()["at"].as_u64().unwrap()).collect();
    assert!(times.len() > 1 && times.is_sorted(), "{log}");
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn wrong_proofs_are_rejected() {
    let project = Project::new("wrong");
    project.write_module("Leaf", &LEAF.replace("  exact three_eq", "  skip"));
    project.expect(&[LEAF_FILE], 1, &["Small/Leaf.lean:10:", "error in uses", "⊢ three = 3", "1 error"]);
    project.expect(&[LEAF_FILE], 1, &["error in uses"]);
    project.write_module("Leaf", &LEAF.replace("  exact three_eq", "  sorry"));
    project.expect(&[LEAF_FILE], 1, &["`sorry`", "Small.uses"]);
    // Asking again doesn't make it better.
    project.expect(&[LEAF_FILE], 1, &["`sorry`"]);
    let with_axiom = "axiom wish : three = 4\n\ntheorem uses : three = 4 := wish\n\ntheorem first";
    project.write_module(
        "Leaf",
        &LEAF.replace("theorem first", with_axiom).replace("theorem uses : three +", "theorem uses' : three +"),
    );
    project.expect(&[LEAF_FILE], 1, &["Small.wish"]);
    // The kernel's own check, and not only the elaborator's.
    let forged = "open Lean Elab Command in\nrun_cmd liftCoreM <| addDecl (.thmDecl { name := `forged, levelParams := [], \
        type := mkConst ``False, value := mkConst ``True.intro })\n\ntheorem first";
    let text =
        LEAF.replace("public import Small.Middle", "public import Small.Middle\npublic meta import Lean.Elab.Command");
    project.write_module("Leaf", &text.replace("theorem first", forged));
    project.expect(&[LEAF_FILE], 1, &["error"]);
    project.write_module(
        "Leaf",
        &LEAF.replace("theorem first (a : Nat) : a + 0 = a", "theorem first (a : Nat) : a + 1 = a"),
    );
    project.expect(&[LEAF_FILE], 1, &["error in first"]);
    // The start of the file is wrong.
    project.write_module("Leaf", &LEAF.replace("Small.Middle", "Small.Muddle"));
    project.expect(&[LEAF_FILE], 1, &["Small.Muddle", "similar: Small.Middle"]);
    project.write_module("Leaf", LEAF);
    project.expect(&[LEAF_FILE], 0, &[]);
}

/// Lean numbers the names that nobody has written, and the numbers change with the text above.
#[test]
#[ignore = "needs Lean and a built worker"]
fn made_up_names_of_variables_dont_matter() {
    let project = Project::new("numbers");
    let text = "theorem first : 1 + 1 = 2 := by decide\n\ndef Both (p : Nat → Nat → Prop) : Prop := ∀ a b, p a b\n\n\
                theorem hidden : ∀ _ : Nat, ∀ _ : Nat, (fun _ => 1) 2 = 1 := by\n  intro _ _\n  rfl\n\n\
                theorem uses : Both fun _ _ => True := by\n  have := hidden 1 2\n  exact fun _ _ => trivial\n";
    project.write_module("Numbers", text);
    project.expect(&["Small/Numbers.lean"], 0, &[]);
    let changed = text.replace("by decide", "by\n  have : ∀ _ : Nat, True := fun _ => trivial\n  intros\n  rfl");
    project.write_module("Numbers", &changed);
    project.expect(&["Small/Numbers.lean"], 0, &["2 proofs from earlier"]);
    assert!(project.lean_accepts("Numbers"));
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn changes_in_imports_are_seen() {
    let project = Project::new("imports");
    project.expect(&[LEAF_FILE], 0, &[]);
    // A value that a proof of an importer unfolds.
    project.write_module("Base", &BASE.replace("Nat := 3", "Nat := 4"));
    assert!(!project.lean_accepts("Middle"));
    project.expect(&["Small/Middle.lean"], 1, &["error in three_eq"]);
    project.expect(&[LEAF_FILE], 1, &["Small.Middle"]);
    // Lake has compiled the new version by now, so nothing has changed since the last build. The importers count.
    project.expect(&["Small/Base.lean"], 0, &["not checked: 3 importers"]);
    project.write_module("Base", &BASE.replace("Nat := 3", "Nat := 5"));
    let output = project.expect(&["--importers", "Small/Base.lean"], 1, &["Small.Middle", "three"]);
    assert_eq!(output.matches("error in three_eq").count(), 1, "{output}");
    project.write_module("Base", BASE);
    project.build(&["Leaf"]);
    // Only a proof changes, so importers see no change.
    project.write_module("Base", &BASE.replace("by decide\n\nprivate", "(by decide)\n\nprivate"));
    let output = project.expect(&["Small/Base.lean"], 0, &["anew"]);
    assert!(!output.contains("importer"), "{output}");
    // But `simp` lets Lean up to 4.37 write down an equation of `three`, which importers could notice.
    let with_simp = BASE.replace("decide\n\nprivate", "simp [three]\n\nprivate");
    let shows = project.visible_part(&with_simp) != project.visible_part(BASE);
    project.write_module("Base", &with_simp);
    let output = project.expect(&["Small/Base.lean"], 0, &[if shows { "3 importers" } else { "anew" }]);
    assert_eq!(output.contains("importer"), shows, "{output}");
    // An error in an import.
    project.write_module("Base", &BASE.replace("0 < three := by decide", "0 < three := by omega"));
    project.expect(&[LEAF_FILE], 1, &["Small.Base"]);
    // `sorry` in an import.
    project.write_module("Base", &BASE.replace("0 < three := by decide", "0 < three := sorry"));
    project.expect(&[LEAF_FILE], 1, &["Small.Base", "`sorry`"]);
    // A declaration that is gone.
    project.write_module("Base", BASE);
    project.write_module("Middle", &MIDDLE.replace("three_eq", "three_is_three"));
    project.expect(&["--importers", "Small/Middle.lean"], 1, &["Small.Leaf", "three_eq"]);
    project.write_module("Middle", MIDDLE);
    project.expect(&["Small/Middle.lean", LEAF_FILE], 0, &[]);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn private_names_stay_private() {
    let project = Project::new("private");
    let text = LEAF.replace("theorem last", "theorem peek : 1 + 1 = 2 := hidden\n\ntheorem last");
    project.write_module("Leaf", &text);
    assert!(!project.lean_accepts("Leaf"));
    project.expect(&[LEAF_FILE], 1, &["error in peek", "hidden"]);
    // Two files with the same private name, both visible.
    let both = LEAF.replace("public import Small.Middle", "public import Small.Middle\npublic import Small.Other");
    project
        .write_module("Leaf", &both.replace("theorem last", "private theorem hidden : 3 = 3 := rfl\n\ntheorem last"));
    project.expect(&[LEAF_FILE, "Small/Other.lean", "Small/Base.lean"], 0, &[]);
}

/// Drafts are often in a hidden folder, which no library contains.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_file_of_no_library_is_checked_like_one_of_the_project() {
    let project = Project::new("draft");
    let options = "[leanOptions]\nautoImplicit = true\n";
    let lakefile = std::fs::read_to_string(project.folder.join("lakefile.toml")).unwrap();
    project.write("lakefile.toml", &lakefile.replace("[[lean_lib]]", &format!("{options}[[lean_lib]]")));
    project.build(&["Leaf"]);
    let text = "module\n\nimport Small.Middle\n\ntheorem draft (h : a = b) : b = a ∧ Small.three = 3 := ⟨h.symm, Small.three_eq⟩\n";
    let file = ".drafts/2 new-ones/Try.lean";
    std::fs::create_dir_all(project.folder.join(".drafts/2 new-ones")).unwrap();
    project.write(file, text);
    project.expect(&[file], 0, &["1 declaration"]);
    project.write(file, &text.replace("h.symm", "h"));
    project.expect(&[file], 1, &[&format!("{file}:5:"), "error in draft"]);
    project.write(file, &text.replace("⟨h.symm, Small.three_eq⟩", "sorry"));
    project.expect(&[file], 1, &["sorry"]);
    project.write(".lake/Try.lean", text);
    project.expect(&[".lake/Try.lean"], 2, &["no library"]);
}

/// A proof that runs until someone stops it.
const ENDLESS: &str = "set_option maxHeartbeats 0 in\ntheorem endless : True := by\n  repeat (have := 1; clear this)\n  trivial\n\ntheorem last";

#[test]
#[ignore = "needs Lean and a built worker"]
fn an_unfinished_check_is_no_result() {
    let project = Project::new("unfinished");
    let endless = LEAF.replace("theorem last", ENDLESS);
    project.write_module("Leaf", &endless);
    // On a busy machine, it can take a second until the worker comes to this command.
    project.expect(&["--limit", "3", LEAF_FILE], 2, &["endless", "--limit"]);
    project.expect(&["--limit", "3", LEAF_FILE], 2, &["endless"]);
    // The file is changed during the check.
    let child = project.loial(&["check", LEAF_FILE]).stdout(Stdio::piped()).spawn().unwrap();
    std::thread::sleep(Duration::from_secs(2));
    project.write_module("Leaf", LEAF);
    let (code, output) = wait(child);
    assert!(code == 2 && output.contains("changed"), "{output}");
    project.expect(&[LEAF_FILE], 0, &[]);
    // A newer request for the same file, and one that has to wait.
    project.write_module("Leaf", &endless);
    let child = project.loial(&["check", LEAF_FILE]).stdout(Stdio::piped()).spawn().unwrap();
    std::thread::sleep(Duration::from_secs(1));
    project.expect(&["--limit", "1", LEAF_FILE], 2, &["endless"]);
    let (code, output) = wait(child);
    assert!(code == 2 && output.contains("newer request"), "{output}");
    // The process is ended.
    let child = project.loial(&["check", LEAF_FILE]).stdout(Stdio::piped()).spawn().unwrap();
    std::thread::sleep(Duration::from_secs(1));
    project.loial(&["stop"]).output().unwrap();
    assert_eq!(wait(child).0, 2);
    project.write_module("Leaf", LEAF);
    project.expect(&[LEAF_FILE], 0, &[]);
}

/// The command is killed, for example by whoever started it with a time limit.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_check_that_nobody_waits_for_ends() {
    let project = Project::new("abandoned");
    project.write_module("Leaf", &LEAF.replace("theorem last", ENDLESS));
    let mut child = project.loial(&["check", "--limit", "300", LEAF_FILE]).stdout(Stdio::null()).spawn().unwrap();
    std::thread::sleep(Duration::from_secs(3));
    child.kill().unwrap();
    child.wait().unwrap();
    let start = Instant::now();
    project.expect(&["Small/Other.lean"], 0, &[]);
    assert!(start.elapsed() < Duration::from_secs(30), "{:?}", start.elapsed());
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn a_changed_meaning_isnt_taken_from_memory() {
    let project = Project::new("meaning");
    project.expect(&[LEAF_FILE], 0, &[]);
    // The texts of the theorems stay the same, but `three` is another one now.
    let local = "def three : Nat := 5\n\ntheorem first";
    project.write_module(
        "Leaf",
        &LEAF
            .replace("namespace Small\n", "namespace Small.Inner\n")
            .replace("theorem first", local)
            .replace("end Small", "end Small.Inner"),
    );
    project.expect(&[LEAF_FILE], 1, &["error in uses"]);
    // An option that a proof depends on.
    project.write_module("Leaf", &LEAF.replace("theorem last", "set_option maxRecDepth 5 in\ntheorem last"));
    let accepted = project.lean_accepts("Leaf");
    assert_eq!(project.check(&[LEAF_FILE]).0 == 0, accepted);
    // Two theorems with the same name.
    project.write_module(
        "Leaf",
        &LEAF.replace("theorem last", "theorem first (a : Nat) : a + 0 = a := by simp\n\ntheorem last"),
    );
    project.expect(&[LEAF_FILE], 1, &["first"]);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn options_are_those_of_the_project_now() {
    let project = Project::new("options");
    let text = LEAF.replace("theorem last", "theorem any (x : α) : x = x := rfl\n\ntheorem last");
    project.write_module("Leaf", &text);
    project.expect(&[LEAF_FILE], 0, &[]);
    let lakefile = std::fs::read_to_string(project.path("lakefile.toml")).unwrap();
    project.write("lakefile.toml", &format!("{lakefile}leanOptions = {{ autoImplicit = false }}\n"));
    project.expect(&[LEAF_FILE], 1, &["α"]);
    // Nothing is built at all.
    std::fs::remove_dir_all(project.path(".lake")).unwrap();
    project.expect(&[LEAF_FILE], 1, &["α"]);
    project.write_module("Leaf", LEAF);
    project.expect(&[LEAF_FILE], 0, &[]);
}

/// Two versions of the program would otherwise hold two workers for the same folder. `tests/cores.rs` has the same for a server.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_new_version_replaces_the_process_of_the_old_one() {
    let project = Project::new("versions");
    let processes = || {
        let pattern = format!("serve {}", project.folder.display());
        let output = Command::new("pgrep").args(["-f", &pattern]).output().unwrap();
        String::from_utf8(output.stdout).unwrap().lines().map(String::from).collect::<Vec<_>>()
    };
    let output = project.loial(&["check", "Small/Leaf.lean"]).env("LOIAL_SERVER", "off").output().unwrap();
    assert_eq!(output.status.code(), Some(0));
    let first = processes();
    assert_eq!(first.len(), 1);
    let other = project.path("../loial");
    std::fs::copy(env!("CARGO_BIN_EXE_loial"), &other).unwrap();
    let run = |arguments: &[&str]| {
        let mut command = isolated(&other, &project.folder, &project.path("../settings.toml"));
        command.args(arguments).env("LOIAL_SERVER", "off").output().unwrap()
    };
    assert_eq!(run(&["check", "Small/Leaf.lean"]).status.code(), Some(0));
    let start = std::time::Instant::now();
    while processes().iter().any(|process| first.contains(process)) {
        assert!(start.elapsed().as_secs() < 10, "the old process is still there");
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    assert_eq!(processes().len(), 1);
    run(&["stop"]);
    std::fs::remove_file(&other).unwrap();
}
