//! Projects of unusual kinds. What Lake rejects is never checked.
//!
//! This needs a built worker, and `lean` and `lake` on the path: `cargo test --test projects -- --ignored`.

mod common;

use common::settings::{end, isolated, usual_settings};
use common::worker_folder;
use serde_json::json;
use std::path::PathBuf;

const RIGHT: &str = "theorem sum : 1 + 1 = 2 := by decide\n";
const WRONG: &str = "theorem sum : 1 + 1 = 3 := by decide\n";

struct Project(PathBuf);

impl Project {
    fn new(name: &str, lakefile: &str) -> Project {
        let folder = std::env::temp_dir().join(format!("loial-projects-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder).unwrap();
        let project = Project(folder.canonicalize().unwrap());
        std::fs::write(project.settings(), usual_settings(&project.0, &json!({}))).unwrap();
        std::fs::copy(worker_folder().join("lean-toolchain"), project.0.join("lean-toolchain")).unwrap();
        project.write("lakefile.toml", &format!("name = \"p\"\n{lakefile}"));
        project
    }

    fn settings(&self) -> PathBuf {
        self.0.with_extension("settings.toml")
    }

    fn write(&self, name: &str, text: &str) {
        let path = self.0.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }

    fn run(&self, program: &str, arguments: &[&str]) -> (i32, String) {
        let mut command = isolated(program, &self.0, &self.settings());
        command.env("LAKE_CACHE_DIR", self.0.join(".lake/artifacts")).env_remove("LAKE_ARTIFACT_CACHE");
        command
            .env("LOIAL_JOBS", "2")
            .env_remove("ELAN_TOOLCHAIN")
            .env("GIT_CEILING_DIRECTORIES", self.0.parent().unwrap());
        let output = command.args(arguments).output().unwrap();
        let text = String::from_utf8([output.stdout, output.stderr].concat()).unwrap();
        eprintln!("{program} {arguments:?}: {:?}\n{text}", output.status);
        (output.status.code().unwrap(), text)
    }

    /// Runs `loial` with arguments between spaces.
    fn expect(&self, arguments: &str, code: i32, texts: &[&str]) {
        let (found, text) = self.run(env!("CARGO_BIN_EXE_loial"), &arguments.split(' ').collect::<Vec<_>>());
        assert_eq!(found, code, "{arguments}");
        for part in texts {
            assert!(text.contains(part), "{arguments}: {part}");
        }
    }

    fn lake(&self, arguments: &[&str]) -> bool {
        self.run("lake", arguments).0 == 0
    }

    fn commit(&self) {
        let identity = ["-c", "user.name=test", "-c", "user.email=test@example.org", "commit", "-qm", "all"];
        for arguments in [&["init", "-q"][..], &["add", "-A"], &identity] {
            assert_eq!(self.run("git", arguments).0, 0);
        }
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        end(&self.0, &self.settings());
        if !std::thread::panicking() {
            let _ = std::fs::remove_dir_all(&self.0);
            let _ = std::fs::remove_file(self.settings());
        }
    }
}

fn library(name: &str, more: &str) -> String {
    format!("[[lean_lib]]\nname = \"{name}\"\n{more}")
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn libraries_with_the_same_module() {
    let in_folder = |name: &str, folder: &str| library(name, &format!("srcDir = \"{folder}\"\nroots = [\"X\"]\n"));
    let targets = "defaultTargets = [\"One\", \"Two\"]\n";
    let project = Project::new("same", &format!("{targets}{}{}", in_folder("One", "one"), in_folder("Two", "two")));
    project.write(".gitignore", ".lake\n");
    project.write("one/X.lean", "");
    project.write("two/X.lean", "");
    project.commit();
    for (one, two) in [(WRONG, RIGHT), (RIGHT, WRONG)] {
        project.write("one/X.lean", one);
        project.write("two/X.lean", two);
        project.expect("check one/X.lean", i32::from(one == WRONG), &[]);
        project.expect("check two/X.lean", i32::from(two == WRONG), &[]);
        project.expect("check --fresh one/X.lean", i32::from(one == WRONG), &[]);
        project.expect("check", 1, &[]);
        for command in ["build one/X.lean", "build", "build --since HEAD"] {
            project.expect(command, 2, &["is also the name of another file"]);
        }
        // Lake builds only the first of them, so it accepts a false theorem in the other one.
        assert_eq!(project.lake(&["build"]), one == RIGHT);
        assert!(!project.lake(&["build", if one == WRONG { "One" } else { "Two" }]));
    }
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn packages_with_the_same_module() {
    let require = "[[require]]\nname = \"dep\"\npath = \"dep\"\n";
    for (name, targets) in [("one", "[\"P\"]"), ("two", "[\"P\", \"Utils\"]")] {
        let head = format!("defaultTargets = {targets}\n{require}");
        let project = Project::new(name, &format!("{head}{}{}", library("P", ""), library("Utils", "")));
        project.write("dep/lakefile.toml", &format!("name = \"dep\"\n{}{}", library("Dep", ""), library("Utils", "")));
        project.write("Utils.lean", RIGHT);
        project.write("dep/Utils.lean", WRONG);
        project.write("dep/Dep.lean", "import Utils\ntheorem dep : 1 + 1 = 2 := sum\n");
        project.write("P.lean", "import Dep\ntheorem p : 1 + 1 = 2 := dep\n");
        project.expect("build", 2, &["the packages p and dep both have"]);
        project.expect("check P.lean", 1, &["the packages p and dep both have"]);
        assert!(!project.lake(&["build"]));
        project.expect("check Utils.lean", 0, &[]);
    }
}
