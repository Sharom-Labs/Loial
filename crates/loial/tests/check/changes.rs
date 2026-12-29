//! Changes in files, options, and imports that an answer has to notice, although the text of the checked file is the
//! same. Lake builds the same texts in another folder, and has to come to the same result.

use crate::common::settings::{end, isolated, usual_settings};
use crate::read;
use serde_json::json;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Clone, Copy, PartialEq)]
pub enum Lake {
    /// Lake comes to the same result.
    Agrees,
    /// Lake accepts `sorry` and new axioms.
    Accepts,
    /// Lake rejects the text of a proof that the kernel has checked again. Loial says that the text wasn't run.
    RejectsText,
}
use Lake::{Accepts, Agrees, RejectsText};

pub const LIBRARY: &str = "name = \"p\"\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n";

pub struct Twins {
    /// One for Loial, and one for Lake.
    pub folders: [PathBuf; 2],
    pub settings: PathBuf,
}

impl Twins {
    pub fn new(name: &str, files: &[(&str, &str)]) -> Twins {
        let folder = std::env::temp_dir().join(format!("loial-changes-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder).unwrap();
        let folder = folder.canonicalize().unwrap();
        let twins = Twins { folders: ["loial", "lake"].map(|name| folder.join(name)), settings: folder.join("s.toml") };
        std::fs::write(&twins.settings, usual_settings(&twins.folders[0], &json!({}))).unwrap();
        let toolchain =
            std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../worker/lean-toolchain"));
        twins.edit(&[("lakefile.toml", LIBRARY), ("lean-toolchain", &toolchain.unwrap())]);
        twins.edit(files);
        twins
    }

    pub fn edit(&self, files: &[(&str, &str)]) {
        for (name, text) in files {
            let name = if name.contains(['.', '-']) { name.to_string() } else { format!("P/{name}.lean") };
            for folder in &self.folders {
                let path = folder.join(&name);
                std::fs::create_dir_all(path.parent().unwrap()).unwrap();
                std::fs::write(path, text).unwrap();
            }
        }
    }

    /// Builds with Loial, so that there are recordings.
    pub fn record(&self) {
        let mut command = self.command(&["build", "-j", "2"]);
        let (code, output) = read(command.output().unwrap());
        assert_eq!(code, 0, "{output}");
    }

    pub fn lake(&self, folder: &Path, target: &str) -> bool {
        let mut command = Command::new("lake");
        command.args(["build", target]).current_dir(folder).env("LAKE_ARTIFACT_CACHE", "false");
        command.output().unwrap().status.success()
    }

    /// Lake builds in Loial's folder, too.
    pub fn build(&self, target: &str) {
        assert!(self.lake(&self.folders[0], target), "{target}");
    }

    /// Whether Lean computes data from a proof in P.`file`, as the case with this name needs it. From 4.37 on, no text was found in
    /// which the kernel looks into a proof for that: not with `Acc`, an equation, a structure such as `And`, or a type whose index
    /// says what the data is. Then the case is left out.
    pub fn computes_from_proof(&self, name: &str, file: &str) -> bool {
        if self.lake(&self.folders[1], &format!("P.{file}")) {
            return true;
        }
        let toolchain = std::fs::read_to_string(self.folders[1].join("lean-toolchain")).unwrap();
        let is_expected = !["v4.35.", "v4.36."].iter().any(|version| toolchain.contains(version));
        assert!(is_expected, "Lean rejects the first text of {name}");
        // `println!` would show nothing if the test passes.
        let text = format!("left out, because this version of Lean doesn't compute from a proof: {name}\n");
        std::io::stderr().write_all(text.as_bytes()).unwrap();
        false
    }

    pub fn check(&self, arguments: &[&str]) -> (i32, String) {
        self.run(&[&["check", "--strict"], arguments, &["-j", "2"]].concat())
    }

    pub fn run(&self, arguments: &[&str]) -> (i32, String) {
        read(self.command(arguments).output().unwrap())
    }

    pub fn command(&self, arguments: &[&str]) -> Command {
        let mut command = isolated(env!("CARGO_BIN_EXE_loial"), &self.folders[0], &self.settings);
        command.args(arguments);
        command
    }

    pub fn expect(&self, file: &str, options: &[&str], code: i32, lake: Lake) -> String {
        let path = format!("P/{file}.lean");
        let (found, output) = self.check(&[options, &[&path]].concat());
        assert_eq!(found, code, "{file} {options:?}\n{output}");
        let accepted = self.lake(&self.folders[1], &format!("P.{file}"));
        let expected = match lake {
            Agrees => code == 0,
            Accepts => true,
            RejectsText => false,
        };
        assert_eq!(accepted, expected, "Lake and {file} {options:?}\n{output}");
        assert!(lake != RejectsText || output.contains("from earlier versions"), "{output}");
        output
    }
}

impl Drop for Twins {
    fn drop(&mut self) {
        end(&self.folders[0], &self.settings);
        if !std::thread::panicking() {
            let _ = std::fs::remove_dir_all(self.settings.parent().unwrap());
        }
    }
}

/// Builds `first`, checks C, makes the change, and checks C twice, because an answer from memory can be another one.
fn after_change(name: &str, first: &[(&str, &str)], change: &[(&str, &str)], code: i32, lake: Lake) -> Twins {
    let twins = Twins::new(name, first);
    twins.build("P");
    // Nothing is in memory yet for the first of these.
    for is_known in [false, true] {
        if is_known {
            twins.edit(first);
            twins.expect("C", &[], 0, Agrees);
        }
        twins.edit(change);
        for _ in 0..2 {
            twins.expect("C", &[], code, lake);
        }
    }
    twins
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn a_change_two_imports_away() {
    let files = [
        ("A", "def width : Nat := 80\n"),
        ("B", "import P.A\ndef b : Nat := 7\n"),
        ("C", "import P.B\ntheorem c : width = 80 := rfl\n"),
    ];
    let twins = after_change("far", &files, &[("A", "def width : Nat := 100\n")], 1, Agrees);
    // The change shows from the other side, too.
    let output = twins.expect("A", &[], 0, Agrees);
    assert!(output.contains("not checked: 1 importer"), "{output}");
    let (code, output) = twins.check(&["--importers", "P/A.lean"]);
    assert!(code == 1 && output.contains("P.C"), "{output}");
    // The file is gone, or its start can't be read.
    twins.edit(&files);
    twins.expect("C", &[], 0, Agrees);
    twins.edit(&[("A", "/- open\ndef width : Nat := 80\n")]);
    twins.expect("C", &[], 1, Agrees);
    twins.folders.iter().for_each(|folder| std::fs::remove_file(folder.join("P/A.lean")).unwrap());
    twins.expect("C", &[], 1, Agrees);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn changes_that_no_text_names() {
    let states = |x: &str| format!("import P.B\ntheorem c : x = {x} := rfl\n");
    let cases = [
        // The macro that B uses, and an instance that is found first.
        ("macro", "macro \"val%\" : term => `(1)\n", "macro \"val%\" : term => `(2)\n", "def x : Nat := val%\n"),
        (
            "instance",
            "class V where v : Nat\ninstance one : V := ⟨1⟩\n",
            "class V where v : Nat\ninstance one : V := ⟨1⟩\ninstance two : V := ⟨2⟩\n",
            "def x : Nat := V.v\n",
        ),
        (
            "arguments",
            "def sub (n m : Nat) : Nat := n - m\n",
            "def sub (m n : Nat) : Nat := m - n\n",
            "def x : Nat := sub (n := 3) (m := 2)\n",
        ),
        (
            "renamed",
            "theorem foo (p : Prop) (h : p) : p := h\n",
            "theorem foo (p : Prop) (hp : p) : p := hp\n",
            "def x : Nat := 1\ntheorem b : True := foo True (h := trivial)\n",
        ),
    ];
    for (name, before, after, uses) in cases {
        let files = [("A", before), ("B", &format!("import P.A\n{uses}")), ("C", &states("1"))];
        let first = files.map(|(name, text)| (name, text as &str));
        after_change(name, &first, &[("A", after)], 1, Agrees);
    }
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn axioms_and_sorry_are_found_in_every_answer() {
    let uses = "import P.A\ntheorem c : 1 = 1 := foo\n";
    let first = [("A", "theorem foo : 1 = 1 := rfl\n"), ("C", uses)];
    let with_axiom = "axiom wish : False\ntheorem foo : 1 = 1 := wish.elim\n";
    let twins = after_change("axiom", &first, &[("A", with_axiom)], 1, Accepts);
    // Lake has built the axiom now, which makes it no better.
    twins.build("P");
    twins.expect("C", &[], 1, Accepts);
    twins.edit(&[("loial.toml", "allowed_axioms = [\"wish\"]")]);
    twins.expect("C", &[], 0, Agrees);
    // C doesn't use what isn't proved.
    let other = [("C", "import P.A\ntheorem d : 2 = 2 := rfl\n")];
    twins.edit(&other);
    for text in ["theorem foo : 1 = 1 := sorry\n", "example : 1 = 2 := sorry\n"] {
        twins.edit(&[("A", text)]);
        for _ in 0..2 {
            twins.expect("C", &[], 1, Accepts);
            twins.expect("A", &[], 1, Accepts);
        }
        twins.build("P");
        twins.expect("C", &[], 1, Accepts);
    }
    twins.edit(&[("A", "set_option warn.sorry false\nexample : 1 = 2 := sorry\n")]);
    twins.expect("A", &[], 1, Accepts);
    twins.build("P");
    twins.expect("C", &[], 1, Accepts);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn each_library_has_its_options() {
    let library = |name: &str, value: &str| {
        format!("[[lean_lib]]\nname = \"{name}\"\nglobs = [\"{name}.+\"]\nleanOptions = {{ autoImplicit = {value} }}\n")
    };
    let both = |p: &str, q: &str| format!("name = \"p\"\n{}{}", library("P", p), library("Q", q));
    let any = "theorem any (x : α) : x = x := rfl\n";
    let twins = Twins::new(
        "options",
        &[
            ("lakefile.toml", &both("true", "false")),
            ("Q/D.lean", "def d : Nat := 1\n"),
            ("B", any),
            ("C", "import P.B\nimport Q.D\ntheorem c : d = 1 := any 1\n"),
        ],
    );
    twins.build("P");
    twins.expect("C", &[], 0, Agrees);
    // The other library doesn't have the option.
    twins.edit(&[("Q/D.lean", &format!("def d : Nat := 1\n{}", any.replace("any", "other")))]);
    twins.expect("C", &[], 1, Agrees);
    twins.edit(&[("lakefile.toml", &both("true", "true"))]);
    twins.expect("C", &[], 0, Agrees);
    // An import was compiled with an option that isn't there anymore.
    twins.edit(&[("lakefile.toml", &both("false", "true"))]);
    twins.expect("C", &[], 1, Agrees);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn packages_in_other_folders_can_be_edited() {
    let twins = Twins::new(
        "package",
        &[
            (
                "lakefile.toml",
                &format!("name = \"p\"\n[[require]]\nname = \"dep\"\npath = \"dep\"\n{}", &LIBRARY[11..]),
            ),
            ("dep/lakefile.toml", "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n"),
            ("dep/Dep.lean", "import Dep.Basic\n"),
            ("dep/Dep/Basic.lean", "def value : Nat := 1\n"),
            ("C", "import Dep\ntheorem c : value = 1 := rfl\n"),
        ],
    );
    for folder in &twins.folders {
        assert!(Command::new("lake").arg("update").current_dir(folder).output().unwrap().status.success());
    }
    twins.build("P");
    twins.expect("C", &[], 0, Agrees);
    twins.edit(&[("dep/Dep/Basic.lean", "def value : Nat := 2\n")]);
    twins.expect("C", &[], 1, Agrees);
    assert!(twins.lake(&twins.folders[0], "Dep"));
    twins.expect("C", &[], 1, Agrees);
    twins.edit(&[("dep/Dep/Basic.lean", "def value : Nat := 1\n")]);
    twins.expect("C", &[], 0, Agrees);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn reused_proofs_have_to_fit() {
    let macros =
        |proof: &str| format!("theorem foo : 1 = 1 := rfl\nmacro \"myt\" : tactic => `(tactic| exact {proof})\n");
    let first = [("A", &macros("foo") as &str), ("C", "import P.A\ntheorem c : 1 = 1 := by myt\n")];
    let twins = after_change("text", &first, &[("A", &macros("(rfl : 1 = 2)"))], 1, Agrees);
    twins.expect("C", &["--fresh"], 1, Agrees);
    // What the earlier proof uses says something else, but the text finds another proof.
    let first = [
        ("A", "def a : Nat := 1\ntheorem foo : a = 1 := rfl\n"),
        ("B", "import P.A\ndef b : Nat := 1\n"),
        ("C", "import P.B\ntheorem c : a = 1 := by have h := foo; simp_all\n"),
    ];
    let twins = Twins::new("misfit", &first);
    twins.build("P");
    twins.expect("C", &[], 0, Agrees);
    twins.edit(&[("A", "def a : Nat := 1\ntheorem foo : a + 0 = 1 ∧ True := by decide\n")]);
    twins.build("P.A");
    twins.expect("C", &[], 0, Agrees);
    // The name of a theorem comes from a command that makes more than that.
    let command = "macro \"mk \" n:ident v:ident : command => `(theorem $n : 1 = 1 := rfl\nmacro \"myt\" : tactic => `(tactic| exact $v))\n";
    let text = |proof: &str| {
        format!(
            "theorem good : 1 = 1 := rfl\ntheorem bad : 2 = 2 := rfl\nset_option hygiene false in\n{command}mk foo {proof}\n\
             theorem c : 1 = 1 := by myt\n"
        )
    };
    after_change("command", &[("C", &text("good"))], &[("C", &text("bad"))], 1, Agrees);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn other_files_that_a_text_reads() {
    let twins = Twins::new(
        "read",
        &[("P/x.txt", "1"), ("C", "def s := include_str \"x.txt\"\ntheorem c : s = \"1\" := rfl\n")],
    );
    twins.expect("C", &[], 0, Agrees);
    twins.edit(&[("D", "import P.C\ntheorem d : s = \"1\" := c\n"), ("P/x.txt", "2")]);
    // Lake doesn't look at such files, and thinks that its own build is still good.
    for file in ["C", "D"] {
        assert_eq!(twins.check(&[&format!("P/{file}.lean")]).0, 1, "{file}");
    }
    twins.edit(&[("P/x.txt", "1")]);
    assert_eq!(twins.check(&["P/D.lean"]).0, 0);
}

/// Lean runs the initializers of a module only once in a process, so the values of an earlier version could stay.
#[test]
#[ignore = "needs Lean and a built worker"]
fn initializers_of_another_version() {
    let reads = |read: &str| format!("import P.A\nopen Lean\nelab \"val%\" : term => return mkNatLit {read}\n");
    let uses = "import P.B\ntheorem c : val% = 1 := rfl\n";
    for (name, start, read) in
        [("reference", "IO.Ref Nat ← IO.mkRef", "(← number.get)"), ("value", "Nat ← pure", "number")]
    {
        let [one, two] = ["1", "2"].map(|value| format!("import Lean\ninitialize number : {start} {value}\n"));
        after_change(name, &[("A", &one), ("B", &reads(read)), ("C", uses)], &[("A", &two)], 1, Agrees);
    }
}

/// The cases for replayed blocks, for reused proofs: the same text, but something that it names is used in another way.
#[test]
#[ignore = "needs Lean and a built worker"]
fn named_things_are_used_in_another_way() {
    let mut wrong = Vec::new();
    for case in ["named_forms", "imported_forms"] {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cases").join(case);
        let files = |round: &str| -> Vec<(String, String)> {
            let entries = std::fs::read_dir(source.join(round)).unwrap().map(|entry| entry.unwrap().path());
            let name = |path: &Path| path.file_stem().unwrap().to_str().unwrap().to_string();
            entries
                .map(|path| (name(&path), std::fs::read_to_string(&path).unwrap().replace("import ", "import P.")))
                .collect()
        };
        let (first, second) = (files("0"), files("1"));
        let edit = |files: &[(String, String)], twins: &Twins| {
            files.iter().for_each(|(name, text)| twins.edit(&[(name, text)]));
        };
        let twins = Twins::new(case, &[]);
        edit(&first, &twins);
        twins.build("P");
        // The text that the compiled files were made from.
        for arguments in ["init -q", "add -A P", "-c user.name=test -c user.email=test@example.org commit -qm first"] {
            let mut git = Command::new("git");
            git.args(arguments.split(' ')).current_dir(&twins.folders[0]);
            assert!(git.status().unwrap().success(), "{arguments}");
        }
        for (name, _) in first.iter().filter(|(name, _)| !name.ends_with("Base")) {
            // The first time, the proofs are those of the compiled file, and then those of the last check.
            for is_known in [false, true] {
                edit(&first, &twins);
                if is_known {
                    twins.expect(name, &[], 0, Agrees);
                }
                edit(&second, &twins);
                let (code, output) = twins.check(&[&format!("P/{name}.lean")]);
                if code != 1 || !output.starts_with("rejected") {
                    wrong.push(format!("{case} {name} {is_known}: {output}"));
                }
                assert!(!twins.lake(&twins.folders[1], &format!("P.{name}")), "{name}");
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Before a proof runs, Lean introduces the variables in braces at the start of its statement, but not for `by` and a few other
/// terms. This holds also for a text that runs because its earlier proof doesn't fit anymore.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_text_that_runs_again_starts_with_the_same_goal() {
    let theorems = [
        "macro \"prove\" : term => `(by intro n h; simp_all [five])",
        "theorem tactics : ∀ {n : Nat}, n = five → n ≤ 5 := by\n  intro n h\n  simp_all [five]",
        "theorem parentheses : ∀ {n : Nat}, n = five → n ≤ 5 := (by intro n h; simp_all [five])",
        "theorem expands : ∀ {n : Nat}, n = five → n ≤ 5 := prove",
        "theorem braces : ∀ {n : Nat}, n = five → n ≤ 5 := fun {n} h => by simp_all [five]",
        "theorem explicit : ∀ {n : Nat}, n = five → n ≤ 5 := @fun n h => by simp_all [five]",
        "theorem introduced : ∀ {n : Nat}, n = five → n ≤ 5 := fun h => by simp_all [five]",
        "theorem ascribed : ∀ {n : Nat}, n = five → n ≤ 5 := (fun h => by simp_all [five] : ∀ {n : Nat}, n = five → n ≤ 5)",
        "theorem strict : ∀ ⦃n : Nat⦄, n = five → n ≤ 5 := by\n  intro n h\n  simp_all [five]",
        "theorem instances : ∀ [Inhabited Nat] {n : Nat}, n = five → n ≤ 5 := by\n  intro i n h\n  simp_all [five]",
    ];
    let file = format!("import P.A\n\n{}\n", theorems.join("\n\n"));
    let files = [("A", "def five : Nat := 5\n\ntheorem more : 1 ≤ 2 := by decide\n"), ("C", &file)];
    let twins = after_change(
        "braces",
        &files,
        &[("A", "def five : Nat := 2 + 3\n\ntheorem more : 1 ≤ 2 := by decide\n")],
        0,
        Agrees,
    );
    // The same proofs, reused, because only another proof is different now.
    twins.edit(&[("A", "def five : Nat := 5\n\ntheorem more : 1 ≤ 2 := by omega\n")]);
    let output = twins.expect("C", &["--full"], 0, Agrees);
    assert!(output.contains("9 proofs from earlier versions"), "{output}");
}

/// The other way round: a text that Lean rejects would work if the variables were there already.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_text_gets_no_help_with_variables() {
    let files = [
        ("A", "abbrev Claim : Prop := (5 : Nat) = 4 + 1\n"),
        ("C", "import P.A\n\ntheorem claim : Claim := by\n  apply Eq.symm\n  simp\n"),
    ];
    after_change("help", &files, &[("A", "abbrev Claim : Prop := ∀ {n : Nat}, n + 0 = n\n")], 1, Agrees);
}

/// Lean marks a theorem for `dsimp` if its proof is only `rfl`. The mark must not get lost when something above it changes.
#[test]
#[ignore = "needs Lean and a built worker"]
fn theorems_by_rfl_stay_marked() {
    let text = |above: &str, below: &str| {
        format!(
            "theorem above : 1 + 1 = 2 := by {above}\n\ndef one : Nat := 1\n\ntheorem one_eq : one = 1 := rfl\n\n\
             theorem uses : one = 1 := by\n  {below}\n"
        )
    };
    let twins = Twins::new("marked", &[("C", &text("decide", "exact one_eq"))]);
    twins.build("P");
    twins.edit(&[("C", &text("rfl", "dsimp only [one_eq]"))]);
    twins.expect("C", &[], 0, Agrees);
    twins.edit(&[
        ("C", &text("omega", "dsimp only [one_eq]")),
        ("D", "import P.C\n\nexample : one = 1 := by dsimp only [one_eq]\n"),
    ]);
    twins.expect("C", &[], 0, Agrees);
    twins.expect("D", &[], 0, Agrees);
}
