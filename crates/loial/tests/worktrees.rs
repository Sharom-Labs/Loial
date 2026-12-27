//! One worker that checks files of two worktrees in turns. In both, the modules have the same names, but not the same
//! content. Every answer has to be the one that Lake gives for the same files in a folder of their own.
//!
//! This needs a built worker, and `lean` and `lake` on the path.

mod common;

use common::{worker_folder, worker_path};
use serde_json::json;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const LIBRARY: &str = "name = \"p\"\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n";

type Files<'a> = &'a [(&'a str, &'a str)];

/// Worktrees that one server serves.
struct Server {
    folder: PathBuf,
    /// How many workers were started.
    workers: std::cell::Cell<usize>,
}

impl Server {
    fn new(name: &str) -> Server {
        // The path of a socket has to be short.
        let folder = Path::new("/tmp").join(format!("loial-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder).unwrap();
        let folder = folder.canonicalize().unwrap();
        let settings = json!({
            "worker": worker_path(), "store": "off", "share_folder": folder.join("builds"), "server": "on",
        });
        std::fs::write(folder.join("settings.json"), settings.to_string()).unwrap();
        Server { folder, workers: Default::default() }
    }

    /// Writes files of a worktree, and the same into its twin, which only Lake sees.
    fn write(&self, tree: &str, files: Files) {
        for folder in self.folders(tree) {
            for (name, text) in files {
                let name = if name.contains(['.', '-']) { name.to_string() } else { format!("P/{name}.lean") };
                let path = folder.join(name);
                std::fs::create_dir_all(path.parent().unwrap()).unwrap();
                std::fs::write(path, text).unwrap();
            }
        }
    }

    fn remove(&self, tree: &str, module: &str) {
        for folder in self.folders(tree) {
            std::fs::remove_file(folder.join(format!("P/{module}.lean"))).unwrap();
        }
    }

    fn folders(&self, tree: &str) -> [PathBuf; 2] {
        [self.folder.join(tree), self.folder.join(format!("{tree}-lake"))]
    }

    fn add(&self, tree: &str, files: Files) {
        let toolchain = std::fs::read_to_string(worker_folder().join("lean-toolchain")).unwrap();
        self.write(tree, &[("lakefile.toml", LIBRARY), ("lean-toolchain", &toolchain)]);
        self.write(tree, files);
    }

    fn lake(&self, folder: &Path, target: &str) -> bool {
        let mut command = Command::new("lake");
        command.args(["build", target]).current_dir(folder).env("LAKE_ARTIFACT_CACHE", "false");
        command.output().unwrap().status.success()
    }

    fn loial(&self, tree: &str, arguments: &[&str]) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_loial"));
        command.args(arguments).args(["-j", "2"]).current_dir(self.folder.join(tree)).env("TMPDIR", &self.folder);
        command.env("LOIAL_SETTINGS", self.folder.join("settings.json"));
        command.env_remove("LOIAL_JOBS").env_remove("LOIAL_SERVER").env_remove("LOIAL_STORE");
        command
    }

    fn read(&self, output: Output) -> (i32, String) {
        let said = String::from_utf8(output.stderr).unwrap();
        self.workers.set(self.workers.get() + said.matches("starting a worker").count());
        (output.status.code().unwrap(), format!("{}{said}", String::from_utf8(output.stdout).unwrap()))
    }

    fn check(&self, tree: &str, module: &str, options: &[&str]) -> (i32, String) {
        let file = format!("P/{module}.lean");
        self.read(self.loial(tree, &[&["check", &file], options].concat()).output().unwrap())
    }

    /// Loial comes to the same result as Lake, which has to be `is_right`.
    fn expect(&self, tree: &str, module: &str, is_right: bool) {
        let (code, output) = self.check(tree, module, &[]);
        assert_eq!(code, i32::from(!is_right), "{module} in {tree}:\n{output}");
        self.expect_of_lake(tree, module, is_right);
    }

    fn expect_of_lake(&self, tree: &str, module: &str, is_right: bool) {
        let folder = &self.folders(tree)[1];
        // Lake doesn't know which files a text reads.
        let _ = std::fs::remove_dir_all(folder.join(".lake/build"));
        assert_eq!(self.lake(folder, &format!("P.{module}")), is_right, "Lake and {module} in {tree}");
    }
}

impl Drop for Server {
    fn drop(&mut self) {
        for arguments in [&["stop", "../one"][..], &["stop", "../two"], &["stop", "--all"]] {
            let _ = self.loial("one", arguments).output();
        }
        if !std::thread::panicking() {
            let _ = std::fs::remove_dir_all(&self.folder);
        }
    }
}

/// Both worktrees begin with `common`, and each gets its own files on top. C is right only in the first one. `is_built` says
/// whether Lake has compiled each version, or only the common one.
fn differ(name: &str, common: Files, one: Files, two: Files) -> Server {
    let server = Server::new(name);
    for (tree, files) in [("one", one), ("two", two)] {
        server.add(tree, common);
        server.write(tree, files);
    }
    let alternate = || {
        for _ in 0..2 {
            server.expect("one", "C", true);
            server.expect("two", "C", false);
        }
    };
    // First, the server makes all versions itself.
    alternate();
    // Then it finds compiled files.
    for tree in ["one", "two"] {
        server.lake(&server.folder.join(tree), "P");
    }
    alternate();
    // Each worktree goes back to what the other one has.
    for (tree, files) in [("two", one), ("one", two)] {
        server.write(tree, files);
    }
    for _ in 0..2 {
        // If an earlier proof still holds for the kernel, the text isn't run, and Loial says so.
        let (code, output) = server.check("one", "C", &[]);
        assert!(code == 1 || code == 0 && output.contains("from earlier versions, not run"), "{output}");
        server.expect("two", "C", true);
    }
    for (tree, code) in [("one", 1), ("two", 0), ("one", 1)] {
        let (found, output) = server.check(tree, "C", &["--fresh"]);
        assert_eq!(found, code, "{tree}:\n{output}");
    }
    // These have used a worker for each worktree, and not the one in common.
    server.workers.set(server.workers.get() - 2);
    server.expect_of_lake("one", "C", false);
    server
}

/// All of it was the work of one worker.
fn differ_in_one_worker(name: &str, common: Files, one: Files, two: Files) {
    let server = differ(name, common, one, two);
    assert_eq!(server.workers.get(), 1);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn a_lemma_says_something_else() {
    let c = ("C", "import P.B\ntheorem c : 2 + 2 = 4 := key\ntheorem d (a : Nat) : a + 0 = a := by simp\n");
    differ_in_one_worker(
        "lemma",
        &[("B", "import P.A\ntheorem b (a b : Nat) : a + b = b + a := by omega\n"), c],
        &[("A", "theorem key : 2 + 2 = 4 := by decide\n")],
        &[("A", "theorem key : 2 + 2 = 2 + 2 ∨ False := by decide\n")],
    );
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn a_lemma_is_wrong() {
    let common = [("C", "import P.A\ntheorem c : 2 + 2 = 5 ∨ True := .inr trivial\n")];
    let wrong = [("A", "theorem key : 2 + 2 = 5 := by decide\n")];
    differ_in_one_worker("wrong", &common, &[("A", "theorem key : 2 + 2 = 4 := by decide\n")], &wrong);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn a_lemma_is_wrong_in_the_module_system() {
    let common = [
        ("B", "module\npublic import P.A\npublic section\ntheorem b : three = 3 := by rfl\n"),
        ("C", "module\nimport P.B\ntheorem c : three = 3 := by\n  simp only [b]\n"),
    ];
    let a = |value: &str| format!("module\npublic section\n@[expose] def three : Nat := {value}\n");
    differ_in_one_worker("modules", &common, &[("A", &a("3"))], &[("A", &a("4"))]);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn another_simp_set() {
    let common = [
        ("B", "import P.A\ntheorem b : f 1 = 0 := key 1\n"),
        ("C", "import P.B\ntheorem c (a : Nat) : f (a + 1) = 0 := by simp\n"),
    ];
    let a = |start: &str| {
        format!("opaque f : Nat → Nat\naxiom key0 : ∀ n, f n = 0\n{start}theorem key (n : Nat) : f n = 0 := key0 n\n")
    };
    let settings = ("loial.json", r#"{"axioms": ["key0"]}"#);
    differ_in_one_worker("simp", &common, &[("A", &a("@[simp] ")), settings], &[("A", &a("")), settings]);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn another_notation() {
    let common =
        [("B", "import P.A\ndef b : Nat := 1 ⊞ 1\n"), ("C", "import P.B\ntheorem c : 2 ⊞ 3 = 5 := by decide\n")];
    let a = |meaning: &str| format!("infixl:65 \" ⊞ \" => {meaning}\n");
    differ_in_one_worker("notation", &common, &[("A", &a("Nat.add"))], &[("A", &a("Nat.mul"))]);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn another_attribute() {
    let common = [("C", "import P.A\ntheorem c : two = 2 := by with_reducible rfl\n")];
    let a = |attribute: &str| format!("@[{attribute}] def two : Nat := 2\n");
    differ_in_one_worker("attribute", &common, &[("A", &a("reducible"))], &[("A", &a("irreducible"))]);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn another_instance() {
    let common = [("C", "import P.A\ntheorem c : (default : T).n = 1 := by decide\n")];
    let a = |value: &str| format!("structure T where\n  n : Nat\ninstance : Inhabited T := ⟨⟨{value}⟩⟩\n");
    differ_in_one_worker("instance", &common, &[("A", &a("1"))], &[("A", &a("2"))]);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn another_macro_helper() {
    let common = [
        ("B", "import P.A\nmacro \"close\" : tactic => finish\n"),
        ("C", "import P.B\ntheorem c (a b : Nat) : a + b = b + a := by close\n"),
    ];
    let a = |tactic: &str| {
        format!("import Lean.Elab.Tactic\nopen Lean in\ndef finish : MacroM (TSyntax `tactic) := `(tactic| {tactic})\n")
    };
    differ_in_one_worker("macro", &common, &[("A", &a("omega"))], &[("A", &a("rfl"))]);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn another_option() {
    let common = [("C", "theorem c (a : α) : a = a := rfl\n")];
    let library = |value: &str| format!("{LIBRARY}leanOptions = {{ autoImplicit = {value} }}\n");
    let (on, off) = (library("true"), library("false"));
    differ_in_one_worker("option", &common, &[("lakefile.toml", &on)], &[("lakefile.toml", &off)]);
}

/// The texts are the same, but the files that they read aren't.
#[test]
#[ignore = "needs Lean and a built worker"]
fn another_file_that_is_read() {
    let common = [
        ("A", "def text := include_str \"../value.txt\"\n"),
        ("C", "import P.A\ntheorem c : text = \"yes\" := by decide +kernel\n"),
    ];
    differ_in_one_worker("read", &common, &[("value.txt", "yes")], &[("value.txt", "no")]);
}

/// `lean` runs in the project's folder.
#[test]
#[ignore = "needs Lean and a built worker"]
fn code_sees_the_folder_of_its_worktree() {
    let c = "import Lean\nrun_elab\n  if (← IO.FS.readFile \"value.txt\") != \"yes\" then throwError \"no\"\n";
    let server = Server::new("folder");
    for (tree, value) in [("one", "yes"), ("two", "no")] {
        server.add(tree, &[("C", c), ("value.txt", value)]);
    }
    for number in 0..3 {
        for tree in ["one", "two"] {
            // Another text each time, because Loial doesn't see such a dependency.
            server.write(tree, &[("C", &format!("{c}theorem t{number} : True := trivial\n"))]);
            server.expect(tree, "C", tree == "one");
        }
    }
    assert_eq!(server.workers.get(), 1);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn a_removed_file() {
    let files = [
        ("A", "theorem key : 2 + 2 = 4 := by decide\n"),
        ("B", "import P.A\n"),
        ("C", "import P.B\ntheorem c : 2 + 2 = 4 := key\n"),
    ];
    let server = Server::new("removed");
    for tree in ["one", "two"] {
        server.add(tree, &files);
        server.expect(tree, "C", true);
    }
    server.remove("two", "A");
    for _ in 0..2 {
        server.expect("one", "C", true);
        server.expect("two", "C", false);
    }
    // Now nothing leads to the lemma anymore, but the import exists.
    server.write("two", &[("B", "theorem other : True := trivial\n")]);
    for _ in 0..2 {
        server.expect("two", "C", false);
        server.expect("one", "C", true);
    }
    server.write("two", &[("B", "theorem key : 2 + 2 = 4 := by decide\n")]);
    server.expect("two", "C", true);
    server.expect("one", "C", true);
    assert_eq!(server.workers.get(), 1);
}

/// A process runs an initializer once for each name of a module, so these can't share a worker. Each worktree gets one that
/// stays with it.
#[test]
#[ignore = "needs Lean and a built worker"]
fn another_initializer() {
    let common = [(
        "C",
        "import Lean\nimport P.A\nopen Lean Elab in\nelab \"value\" : term => return mkNatLit value\n\
         theorem c : value = 1 := by decide\n",
    )];
    let a = |value: &str| format!("initialize value : Nat ← pure {value}\n");
    let server = Server::new("initializer");
    for (tree, value) in [("one", "1"), ("two", "2")] {
        server.add(tree, &common);
        server.write(tree, &[("A", &a(value))]);
    }
    for _ in 0..3 {
        server.expect("one", "C", true);
        server.expect("two", "C", false);
    }
    assert_eq!(server.workers.get(), 2);
}

/// The same texts everywhere, and edits of one file in turns. The proofs of the other worktree don't count.
#[test]
#[ignore = "needs Lean and a built worker"]
fn edits_in_turns() {
    let text = |number: usize| {
        format!(
            "import P.A\ntheorem first (a b : Nat) : a + b = b + a := by omega\n\
             theorem second : key = {number} := by decide\ntheorem third (h : key = 7) : key = 7 := by simp [h]\n"
        )
    };
    let server = Server::new("edits");
    for tree in ["one", "two"] {
        server.add(tree, &[("A", "def key : Nat := 1\n"), ("C", &text(1))]);
        assert!(server.lake(&server.folder.join(tree), "P"));
    }
    for (tree, number) in [("one", 1), ("two", 2), ("one", 2), ("two", 1), ("one", 1), ("two", 3)] {
        server.write(tree, &[("C", &text(number))]);
        server.expect(tree, "C", number == 1);
    }
    server.write("two", &[("A", "def key : Nat := 3\n")]);
    server.expect("two", "C", true);
    server.expect("one", "C", true);
    assert_eq!(server.workers.get(), 1);
}

/// A check that ended without a result still runs an elaborator, which then reads and writes files by relative paths. When the
/// worker turns to the other worktree, nothing of that may be left.
fn leave_in_the_middle(name: &str, is_killed: bool) {
    let server = Server::new(name);
    let slow = |milliseconds: usize, number: usize| {
        format!(
            "import Lean\nrun_elab\n  IO.FS.writeFile \"begun{number}\" \"\"\n  IO.sleep {milliseconds}\n  \
             IO.FS.writeFile \"late{number}\" \"\"\n  \
             if (← IO.FS.readFile \"value.txt\") != \"yes\" then throwError \"no\"\n\
             def text := include_str \"../value.txt\"\ntheorem c{number} : text = \"yes\" := by decide +kernel\n"
        )
    };
    let quick = "def text := include_str \"../value.txt\"\ntheorem c : text = \"yes\" := by decide +kernel\n";
    server.add("one", &[("C", quick), ("value.txt", "yes")]);
    server.add("two", &[("C", quick), ("value.txt", "no")]);
    server.expect("one", "C", true);
    server.expect("two", "C", false);
    // The first one ends soon enough for the worker to stay, and the second one doesn't.
    for (number, milliseconds) in [(1, 2500), (2, 7000)] {
        let text = slow(milliseconds, number);
        server.write("one", &[("C", &text)]);
        if is_killed {
            let mut check = server.loial("one", &["check", "P/C.lean"]).spawn().unwrap();
            let start = std::time::Instant::now();
            while !server.folder.join(format!("one/begun{number}")).exists() {
                assert!(start.elapsed().as_secs() < 60, "it hasn't begun");
                std::thread::sleep(std::time::Duration::from_millis(20));
            }
            check.kill().unwrap();
            check.wait().unwrap();
        } else {
            let (code, output) = server.check("one", "C", &["--limit", "1"]);
            assert_eq!(code, 2, "{output}");
            assert!(output.contains("within 1 s"), "{output}");
        }
        // The same path has another content here.
        server.write("two", &[("C", &format!("{quick}theorem other{number} : True := trivial\n"))]);
        server.expect("two", "C", false);
        std::thread::sleep(std::time::Duration::from_millis(milliseconds as u64));
        assert!(
            !server.folder.join(format!("two/late{number}")).exists(),
            "the check of the other worktree went on here"
        );
        server.expect("one", "C", true);
        server.expect("two", "C", false);
        // And what is wrong in the first one is still found.
        server.write("one", &[("value.txt", "no")]);
        server.expect("one", "C", false);
        server.write("one", &[("value.txt", "yes")]);
        server.expect("one", "C", true);
    }
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn a_check_whose_command_was_killed() {
    leave_in_the_middle("killed", true);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn a_check_that_ran_out_of_time() {
    leave_in_the_middle("late", false);
}
