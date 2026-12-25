//! Ways to make Loial accept what Lean rejects, or understand it in another way. Each folder below `cases` is one of
//! them: `case.json` says which files are compiled before and which are checked, and the numbered folders have the files
//! as they are in the first run, in the second one, and so on. In each run, Loial has to agree with Lean.
//!
//! This needs a built worker, and `lean` on the path: `cargo test --test against_lean -- --ignored`.

use loial::experiment::{Configuration, Experiment, Method};
use loial::facts::{compare, read_facts, write_facts};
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
        let folder = std::env::temp_dir().join(format!("loial-case-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(folder.join("build")).unwrap();
        let about = std::fs::read_to_string(source.join("case.json")).unwrap();
        let prefix = Command::new("lean").arg("--print-prefix").current_dir(worker_folder()).output().unwrap();
        let lean = PathBuf::from(String::from_utf8(prefix.stdout).unwrap().trim()).join("bin/lean");
        let folder = folder.canonicalize().unwrap();
        Case { name: name.into(), folder, about: serde_json::from_str(&about).unwrap(), lean }
    }

    fn list(&self, key: &str) -> Vec<String> {
        self.about[key].as_array().unwrap().iter().map(|name| name.as_str().unwrap().into()).collect()
    }

    fn write(&self, module: &str, text: &str) {
        std::fs::write(self.folder.join(format!("{module}.lean")), text).unwrap();
        let is_module = text.trim_start().starts_with("module");
        let setup = json!({
            "name": module, "isModule": is_module, "options": {}, "plugins": [], "dynlibs": [], "importArts": {},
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
    }

    /// Runs Lean and Loial. Returns what each accepts, and the differences between accepted files.
    fn run(&self, round: usize) -> (Results, Results, Vec<String>) {
        let library = self.lean.parent().unwrap().with_file_name("src").join("lean");
        let modules = self.list("check");
        let settings = json!({
            "directory": self.folder, "lean": self.lean,
            "worker": worker_folder().join(".lake/build/bin/loial-worker"),
            "source_roots": [".", library], "setup_root": ".", "lean_path": self.folder.join("build"),
            "arguments": [], "libraries": [], "jobs": self.about["jobs"], "time_limit_seconds": 120,
            "modules": modules, "output": "output",
        });
        let path = self.folder.join("experiment.json");
        let recordings = std::env::var("LOIAL_RECORDINGS").unwrap_or("proofs".into());
        std::fs::write(&path, settings.to_string()).unwrap();
        let configuration = Configuration::read(&path, None, Some(&recordings)).unwrap();
        let runs = [format!("lean{round}"), format!("loial{round}")];
        Experiment::run(&configuration, &runs[0], Method::Standard).unwrap();
        Experiment::run(&configuration, &runs[1], Method::Loial).unwrap();
        write_facts(&configuration, &runs).unwrap();
        let results = |run: &String| read_results(&configuration.output.join(run).join("results.jsonl"));
        let (lean, loial) = (results(&runs[0]), results(&runs[1]));
        let mut different = Vec::new();
        for module in modules.iter().filter(|module| lean[*module] && loial[*module]) {
            let facts = |run: &String| read_facts(&configuration.output, run, module).unwrap();
            let difference = compare(&facts(&runs[0]), &facts(&runs[1]));
            different.extend(difference.changed.iter().map(|name| format!("{module}: {name}")));
        }
        (lean, loial, different)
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

fn worker_folder() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../worker").canonicalize().unwrap()
}

fn read_results(path: &Path) -> Results {
    let text = std::fs::read_to_string(path).unwrap();
    let lines = text.lines().map(|line| serde_json::from_str::<Value>(line).unwrap());
    let checks = lines.filter(|line| line["step"] == "check");
    checks.map(|line| (line["module"].as_str().unwrap().to_string(), line["ok"] == true)).collect()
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
                if round == 0 {
                    case.list("compile").iter().for_each(|module| case.compile(module));
                }
                if let Some(names) = case.about["edit_recording"].as_array().filter(|_| round > 0) {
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
