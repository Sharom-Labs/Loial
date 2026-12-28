//! Ways to make Loial accept what Lean rejects, or understand it in another way. Each folder below `cases` is one of
//! them: `case.json` says which files are compiled before and which are checked, and the numbered folders have the files
//! as they are in the first run, in the second one, and so on. In each run, Loial has to agree with Lean.
//!
//! This needs a built worker, and `lean` on the path: `cargo test --test against_lean -- --ignored`.

mod common;

use common::{worker_folder, worker_path};
use loial::experiment::{Configuration, Experiment, Method};
use loial::facts::{compare, read_facts, write_facts};
use loial::header::parse_header;
use loial::lake::{hash_of_bytes, mix_all, source_hash};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

struct Case {
    name: String,
    /// Has the sources, and a folder for compiled files.
    folder: PathBuf,
    about: Value,
    lean: PathBuf,
}

/// For each module, whether the last step for it was successful.
type Results = BTreeMap<String, bool>;

impl Case {
    fn new(name: &str) -> Case {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cases").join(name);
        let about = std::fs::read_to_string(source.join("case.json")).unwrap();
        Case::with(name, serde_json::from_str(&about).unwrap())
    }

    fn with(name: &str, about: Value) -> Case {
        let folder = std::env::temp_dir().join(format!("loial-case-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(folder.join("build")).unwrap();
        let prefix = Command::new("lean").arg("--print-prefix").current_dir(worker_folder()).output().unwrap();
        let lean = PathBuf::from(String::from_utf8(prefix.stdout).unwrap().trim()).join("bin/lean");
        let folder = folder.canonicalize().unwrap();
        Case { name: name.into(), folder, about, lean }
    }

    fn list(&self, key: &str) -> Vec<String> {
        self.about[key].as_array().unwrap().iter().map(|name| name.as_str().unwrap().into()).collect()
    }

    fn optional_list(&self, key: &str) -> Vec<String> {
        if self.about[key].is_array() { self.list(key) } else { Vec::new() }
    }

    fn write(&self, module: &str, text: &str) {
        std::fs::write(self.folder.join(format!("{module}.lean")), text).unwrap();
        let is_module = text.trim_start().starts_with("module");
        let options = self.about.get("options").cloned().unwrap_or(json!({}));
        let setup = json!({
            "name": module, "isModule": is_module, "options": options, "plugins": [], "dynlibs": [], "importArts": {},
        });
        std::fs::write(self.folder.join(format!("{module}.setup.json")), setup.to_string()).unwrap();
    }

    fn take_files(&self, round: usize) {
        let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/cases/{}/{round}", self.name));
        for entry in std::fs::read_dir(folder).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_some_and(|extension| extension == "lean") {
                self.write(path.file_stem().unwrap().to_str().unwrap(), &std::fs::read_to_string(&path).unwrap());
            }
        }
    }

    /// Compiles a module, and writes down what Lake would.
    fn compile(&self, module: &str) {
        let path = |folder: &str, extension: &str| self.folder.join(format!("{folder}{module}.{extension}"));
        let status = Command::new(&self.lean)
            .arg(path("", "lean"))
            .arg("-o")
            .arg(path("build/", "olean"))
            .arg("--setup")
            .arg(path("", "setup.json"))
            .env("LEAN_PATH", self.folder.join("build"))
            .status();
        assert!(status.unwrap().success(), "{module}");
        let hash = |path: PathBuf| std::fs::read(path).ok().map(|bytes| format!("{:016x}", hash_of_bytes(&bytes)));
        let parts = ["olean", "olean.server", "olean.private"].map(|part| hash(path("build/", part)));
        let text = std::fs::read_to_string(path("", "lean")).unwrap();
        let header = parse_header(&text).unwrap();
        let mut inputs = vec![json!([path("", "lean"), format!("{:016x}", source_hash(&text))])];
        for import in header.imports.iter().map(|import| &import.module) {
            // The module system has more parts, and shows only the first one.
            if let Ok(bytes) = std::fs::read(self.folder.join(format!("build/{import}.olean"))) {
                let kind = if header.is_module { "importArts" } else { "importAllArts" };
                let combined = format!("{:016x}", mix_all([hash_of_bytes(&bytes)].into_iter()));
                inputs.push(json!([format!("{import}:{kind}"), combined]));
            }
        }
        let trace = json!({"outputs": {"o": parts.iter().flatten().collect::<Vec<_>>()}, "inputs": inputs});
        std::fs::write(path("build/", "trace"), trace.to_string()).unwrap();
    }

    /// Runs Lean and Loial. Returns what each accepts, and the differences between accepted files.
    fn run(&self, round: usize) -> (Results, Results, Vec<String>) {
        let configuration = self.configuration();
        let runs = [format!("lean{round}"), format!("loial{round}")];
        Experiment::run(&configuration, &runs[0], Method::Standard).unwrap();
        Experiment::run(&configuration, &runs[1], Method::Loial).unwrap();
        write_facts(&configuration, &runs).unwrap();
        let path = |run: &String| configuration.output.join(run).join("results.jsonl");
        let (lean, loial) = (read_results(&path(&runs[0])), read_results(&path(&runs[1])));
        // Then `lean` has checked the file, and the answers agree whatever Loial would say.
        let mut left_to_lean = lines_of(&path(&runs[1]), "fallback");
        left_to_lean.retain(|line| !self.optional_list("left_to_lean").contains(&module_in(line)));
        assert!(left_to_lean.is_empty(), "{}: Loial hasn't checked a file: {left_to_lean:?}", self.name);
        let mut different = Vec::new();
        for module in self.list("check").iter().filter(|module| lean[*module] && loial[*module]) {
            let facts = |run: &String| read_facts(&configuration.output, run, module).unwrap();
            let difference = compare(&facts(&runs[0]), &facts(&runs[1]));
            let names = difference.changed.iter().chain(&difference.entries);
            different.extend(names.map(|name| format!("{module}: {name}")));
        }
        (lean, loial, different)
    }

    fn configuration(&self) -> Configuration {
        let library = self.lean.parent().unwrap().with_file_name("src").join("lean");
        let modules = self.list("check");
        let settings = json!({
            "directory": self.folder, "lean": self.lean,
            "worker": worker_path(),
            "source_roots": [".", library], "setup_root": ".", "lean_path": self.folder.join("build"),
            "arguments": [], "libraries": [], "jobs": self.about["jobs"], "time_limit_seconds": 120,
            "modules": modules, "output": "output",
        });
        let path = self.folder.join("experiment.json");
        let recordings = std::env::var("LOIAL_RECORDINGS").unwrap_or("proofs".into());
        std::fs::write(&path, settings.to_string()).unwrap();
        Configuration::read(&path, None, Some(&recordings)).unwrap()
    }

    /// Loial has to say the same as Lean about each file.
    fn agrees(&self, round: usize) -> Results {
        let (lean, loial, different) = self.run(round);
        assert_eq!(loial, lean, "{} {round}", self.name);
        assert_eq!(different, Vec::<String>::new(), "{} {round}", self.name);
        loial
    }

    /// Changes names in a recording, as somebody could do by hand.
    fn replace_in_recording(&self, before: &str, after: &str) {
        let path = self.folder.join("output/.loial/F.cbor");
        let bytes = std::fs::read(&path).unwrap();
        let (before, after) = (format!("\"{before}\""), format!("\"{after}\""));
        assert_eq!(before.len(), after.len());
        let mut changed = Vec::new();
        let mut place = 0;
        while place < bytes.len() {
            if bytes[place..].starts_with(before.as_bytes()) {
                changed.extend(after.as_bytes());
                place += before.len();
            } else {
                changed.push(bytes[place]);
                place += 1;
            }
        }
        assert_ne!(changed, bytes, "{before} isn't in the recording");
        std::fs::write(path, changed).unwrap();
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            let _ = std::fs::remove_dir_all(&self.folder);
        }
    }
}

fn read_results(path: &Path) -> Results {
    lines_of(path, "check").iter().map(|line| (module_in(line), line["ok"] == true)).collect()
}

fn lines_of(path: &Path, step: &str) -> Vec<Value> {
    let text = std::fs::read_to_string(path).unwrap();
    let lines = text.lines().map(|line| serde_json::from_str::<Value>(line).unwrap());
    lines.filter(|line| line["step"] == step).collect()
}

fn module_in(line: &Value) -> String {
    line["module"].as_str().unwrap().into()
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn loial_agrees_with_lean() {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/cases");
    let mut names: Vec<String> =
        std::fs::read_dir(folder).unwrap().map(|entry| entry.unwrap().file_name().into_string().unwrap()).collect();
    names.sort_unstable();
    let wanted = std::env::var("LOIAL_CASE").ok();
    names.retain(|name| wanted.as_ref().is_none_or(|wanted| name == wanted));
    let mut failed = Vec::new();
    for name in &names {
        let result = std::panic::catch_unwind(|| {
            let case = Case::new(name);
            let rounds = (0..).take_while(|round| {
                let source = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/cases/{name}/{round}"));
                source.is_dir()
            });
            for round in rounds {
                case.take_files(round);
                // Some cases compile only a part of the files again.
                let modules = if round == 0 { case.list("compile") } else { case.optional_list("compile_again") };
                modules.iter().for_each(|module| case.compile(module));
                // Only a finished proof names what it uses.
                let are_searches = std::env::var("LOIAL_RECORDINGS").is_ok_and(|recordings| recordings == "searches");
                let is_edited = round > 0 && !are_searches;
                if let Some(names) = case.about["edit_recording"].as_array().filter(|_| is_edited) {
                    case.replace_in_recording(names[0].as_str().unwrap(), names[1].as_str().unwrap());
                }
                let results = case.agrees(round);
                eprintln!("{name} {round}: {results:?}");
            }
        });
        if result.is_err() {
            failed.push(name);
        }
    }
    assert!(failed.is_empty(), "{failed:?}");
}

/// Each file imports something else, so the worker makes a state for each. It must not keep them all.
#[test]
#[ignore = "needs Lean and a built worker"]
fn memory_stays_bounded() {
    let tactics = "Omega Rfl Simp Decide Ext Split Unfold Rewrite Induction Injection Location Match Meta Show Symm \
        SolveByElim Repeat RCases NormCast Monotonicity Lets LibrarySearch Generalize FalseOrByContra \
        ExposeNames Doc Delta Congr Classical Change Calc BoolToPropSimps AsAuxLemma Simpa SimpTrace SimpArith \
        Simproc Try TreeTacAttr Conv";
    let tactics: Vec<&str> = tactics.split_whitespace().collect();
    let largest = |count: usize| {
        let names: Vec<String> = (0..count).map(|number| format!("M{number}")).collect();
        let case = Case::with(&format!("memory{count}"), json!({"compile": [], "check": names, "jobs": 2}));
        for (number, name) in names.iter().enumerate() {
            let imports =
                [tactics[number % tactics.len()], tactics[(number * 7 + 3 + number / tactics.len()) % tactics.len()]];
            let imports = imports.map(|import| format!("public import Lean.Elab.Tactic.{import}\n")).concat();
            case.write(name, &format!("module\n{imports}theorem t{number} : 1 + 1 = 2 := rfl\n"));
        }
        Experiment::run(&case.configuration(), "loial", Method::Loial).unwrap();
        let path = case.folder.join("output/loial/results.jsonl");
        assert!(read_results(&path).values().all(|&ok| ok));
        let text = std::fs::read_to_string(path).unwrap();
        let results = text.lines().map(|line| serde_json::from_str::<Value>(line).unwrap());
        results.filter(|result| result["step"] == "worker").filter_map(|r| r["private_bytes"].as_u64()).max().unwrap()
    };
    // Few files show no leak: the first ones fill the tables that the worker is meant to keep.
    let (few, many) = (largest(80), largest(640));
    eprintln!("private memory: {} MB for 80 files, {} MB for 640", few >> 20, many >> 20);
    assert!(many < few + few / 2, "{few} {many}");
}

/// Pairs of texts that importers can tell apart.
const PAIRS: [(&str, &str, &str); 17] = [
    ("binder_swap", "def sub (n m : Nat) : Nat := n - m", "def sub (m n : Nat) : Nat := m - n"),
    ("binder_rename", "theorem foo (p : Prop) (h : p) : p := h", "theorem foo (p : Prop) (hp : p) : p := hp"),
    (
        "instance_priority",
        "class V where v : Nat\ninstance a : V := ⟨1⟩\ninstance b : V := ⟨2⟩",
        "class V where v : Nat\n@[instance low] def a : V := ⟨1⟩\ninstance b : V := ⟨2⟩",
    ),
    (
        "instance_prio2",
        "class V where v : Nat\ninstance a : V := ⟨1⟩\ninstance (priority := low) b : V := ⟨2⟩",
        "class V where v : Nat\ninstance a : V := ⟨1⟩\ninstance b : V := ⟨2⟩",
    ),
    (
        "simp_other",
        "@[simp] theorem a : 1 = 1 := rfl\ntheorem b : 2 = 2 := rfl",
        "theorem a : 1 = 1 := rfl\n@[simp] theorem b : 2 = 2 := rfl",
    ),
    ("no_simp", "@[simp] theorem a : 1 = 1 := rfl", "theorem a : 1 = 1 := rfl"),
    ("reducible", "@[reducible] def r : Nat := 1", "def r : Nat := 1"),
    ("implemented", "def e : Nat := 2\n@[implemented_by e] def d : Nat := 1", "def e : Nat := 2\ndef d : Nat := 1"),
    ("macro_body", r#"macro "val%" : term => `(1)"#, r#"macro "val%" : term => `(2)"#),
    (
        "precedence",
        r#"notation:65 a:65 " +++ " b:66 => Nat.sub a b"#,
        r#"notation:65 a:66 " +++ " b:65 => Nat.sub a b"#,
    ),
    (
        "scoped",
        "namespace N\nclass V where v : Nat\ninstance a : V := ⟨1⟩\nend N",
        "namespace N\nclass V where v : Nat\nscoped instance a : V := ⟨1⟩\nend N",
    ),
    (
        "alias",
        "namespace X\ndef x := 1\nend X\nnamespace Y\ndef x := 2\nend Y\nexport X (x)",
        "namespace X\ndef x := 1\nend X\nnamespace Y\ndef x := 2\nend Y\nexport Y (x)",
    ),
    ("partial_", "partial def f (n : Nat) : Nat := f (n+1)", "partial def f (n : Nat) : Nat := f (n+2)"),
    ("unsafe_", "unsafe def f (n : Nat) : Nat := n", "def f (n : Nat) : Nat := n"),
    ("ctor_order", "inductive A | x | y", "inductive A | y | x"),
    ("class_struct", "class A where a : Nat", "structure A where a : Nat"),
    (
        "default_inst",
        "class U (α : Type) where u : Nat\n@[default_instance] instance i : U Nat := ⟨1⟩\n@[default_instance low] instance j : U Bool := ⟨2⟩",
        "class U (α : Type) where u : Nat\n@[default_instance low] instance i : U Nat := ⟨1⟩\n@[default_instance] instance j : U Bool := ⟨2⟩",
    ),
];

/// Two texts that differ only in a proof.
const PROOFS: [&str; 2] = ["theorem t (p : Prop) : p → p := fun h => h", "theorem t (p : Prop) : p → p := fun i => i"];

#[test]
#[ignore = "needs Lean and a built worker"]
fn the_comparison_sees_every_difference() {
    let mut names: Vec<&str> = PAIRS.iter().map(|pair| pair.0).collect();
    names.push("proof");
    let case = Case::with("pairs", json!({"compile": [], "check": names, "jobs": 2}));
    let configuration = case.configuration();
    let runs = ["first", "second"].map(String::from);
    for (number, run) in runs.iter().enumerate() {
        PAIRS.iter().for_each(|pair| case.write(pair.0, &format!("{}\n", [pair.1, pair.2][number])));
        case.write("proof", PROOFS[number]);
        Experiment::run(&configuration, run, Method::Standard).unwrap();
    }
    write_facts(&configuration, &runs).unwrap();
    for name in names {
        let facts = |run: &String| read_facts(&configuration.output, run, name).unwrap();
        let difference = compare(&facts(&runs[0]), &facts(&runs[1]));
        let is_same = difference.changed.is_empty() && difference.entries.is_empty();
        assert_eq!(is_same, name == "proof", "{name}: {:?} {:?}", difference.changed, difference.entries);
    }
}
