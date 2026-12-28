//! Projects of all kinds, as somebody finds them who tries Loial for the first time: what is right has to work, and where
//! Loial can't help, the message has to say what to do. What Lake rejects is never checked.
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
        // The version of Lean is that of the folder above.
        project.expect("check dep/Utils.lean", 1, &["error in sum"]);
    }
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn a_project_of_lake_new() {
    let program = "defaultTargets = [\"p\"]\n[[lean_exe]]\nname = \"p\"\nroot = \"Main\"\n";
    let project = Project::new("new", &format!("{program}{}", library("P", "")));
    project.write("P.lean", "import P.Basic\n");
    project.write("P/Basic.lean", "def hello := \"world\"\n");
    let main = "import P\n\ndef main : IO Unit :=\n  IO.println s!\"Hello, {hello}!\"\n";
    project.write("Main.lean", main);
    project.expect("check Main.lean", 0, &["checked Main.lean"]);
    project.expect("build", 0, &["3 built", "`lake build p` links the program"]);
    assert!(project.lake(&["build", "--no-build", "Main"]));
    assert!(project.lake(&["build"]));
    project.expect("build", 0, &["0 built, 3 up to date"]);
    project.write("Main.lean", &format!("{main}{WRONG}"));
    project.expect("check Main.lean", 1, &["rejected Main.lean", "error in sum"]);
    project.expect("build", 1, &["1 failed"]);
    // Lean finds the compiled file if there is one, but Lake doesn't know that it is needed.
    project.write("Main.lean", main);
    project.write("P/Uses.lean", "import Main\n");
    project.expect("check P/Uses.lean", 1, &["nothing can import the main file of a program"]);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn before_the_first_commit() {
    let project = Project::new("commit", &library("P", ""));
    project.write("P.lean", RIGHT);
    project.expect("check", 2, &["isn't in a Git repository", "loial check FILE"]);
    assert_eq!(project.run("git", &["init", "-q"]).0, 0);
    project.expect("check", 0, &["checked P.lean"]);
    project.write("P/More.lean", WRONG);
    assert_eq!(project.run("git", &["add", "P.lean"]).0, 0);
    project.expect("check", 1, &["checked P.lean", "rejected P/More.lean"]);
    std::fs::remove_file(project.0.join("P.lean")).unwrap();
    project.expect("check", 1, &["rejected P/More.lean"]);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn messages_say_what_to_do() {
    let targets = |target: &str, more: &str| format!("defaultTargets = [\"{target}\"]\n{}", library("P", more));
    let project = Project::new("messages", &targets("P", "globs = [\"P.+\"]\n"));
    project.expect("build", 2, &["there are no Lean files in the default targets: P"]);
    project.expect("bulid", 2, &["there is no command bulid", "loial --help"]);
    project.expect("check --foo", 2, &["unknown option --foo"]);
    project.write("P/A.lean", RIGHT);
    project.expect("build P", 2, &["P is a folder"]);
    project.expect("check P", 2, &["P is a folder"]);
    project.write("lakefile.toml", &format!("name = \"p\"\n{}", targets("Q", "")));
    project.expect("build", 2, &["the default target Q is neither", "`lake build Q`"]);
    // Nothing of this version is downloaded.
    project.write("lean-toolchain", "leanprover/lean4:v4.19.0\n");
    for command in ["build", "check P/A.lean"] {
        project.expect(command, 2, &["uses Lean 4.19.0", "supports only 4.35.0 and 4.36.0"]);
    }
    std::fs::copy(worker_folder().join("lean-toolchain"), project.0.join("lean-toolchain")).unwrap();
    // Lake has made the folder of a package, and then the download was stopped.
    std::fs::create_dir_all(project.0.join(".lake/packages/mathlib")).unwrap();
    let package = json!({"type": "git", "name": "mathlib", "url": "https://example.org", "rev": "0", "configFile":
        "lakefile.lean", "manifestFile": "lake-manifest.json", "inherited": false, "inputRev": "main", "subDir": null});
    let manifest = json!({"version": "1.1.0", "packagesDir": ".lake/packages", "name": "p", "lakeDir": ".lake",
        "packages": [package]});
    project.write("lake-manifest.json", &manifest.to_string());
    for command in ["build", "check P/A.lean"] {
        project.expect(command, 2, &["the package mathlib isn't in", "`lake exe cache get`"]);
    }
    std::fs::remove_file(project.0.join("lakefile.toml")).unwrap();
    project.expect("check P/A.lean", 2, &["is in no Lake project", "Go to the project's folder"]);
}

/// Lean would look for all of its own modules where the project's are.
#[test]
#[ignore = "needs Lean and a built worker"]
fn modules_with_names_like_those_of_lean() {
    for (name, module, import) in [
        ("shadow", "Std.Data.HashMap", "Std.Data.HashSet"),
        ("beside", "Std.Beside", "Std.Data.HashMap"),
        ("lean", "Lean.Beside", "Lean"),
        ("init", "Init.Beside", "Init"),
    ] {
        let lakefile = format!(
            "defaultTargets = [\"P\"]\n{}{}",
            library("P", ""),
            library("Own", &format!("roots = [{module:?}]\n"))
        );
        let project = Project::new(name, &lakefile);
        let file = format!("{}.lean", module.replace('.', "/"));
        project.write(&file, RIGHT);
        project.write("P.lean", &format!("import {module}\nimport {import}\ntheorem p : 1 + 1 = 2 := sum\n"));
        assert!(!project.lake(&["build"]));
        for (command, code) in [("build".to_string(), 2), ("check P.lean".into(), 1), (format!("check {file}"), 1)] {
            project.expect(&command, code, &["name begins like those of Lean's own modules"]);
        }
        // Without it, Lean's own module is meant.
        project.write("P.lean", &format!("import {import}\ntheorem p : 1 + 1 = 2 := by decide\n"));
        project.expect("check P.lean", 0, &["checked P.lean"]);
    }
}

/// Where `x.lean` and `X.lean` are the same file, each name is a module of its own.
#[test]
#[ignore = "needs Lean and a built worker"]
fn names_that_differ_in_upper_and_lower_case() {
    let project = Project::new("case", &format!("defaultTargets = [\"P\"]\n{}{}", library("P", ""), library("X", "")));
    project.write("x.lean", WRONG);
    if !project.0.join("X.lean").exists() {
        return;
    }
    project.write("P.lean", "import X\ntheorem p : 1 + 1 = 3 := sum\n");
    assert!(!project.lake(&["build"]));
    project.expect("build", 1, &["X.lean:1:"]);
    for file in ["P.lean", "x.lean", "X.lean"] {
        project.expect(&format!("check {file}"), 1, &["error in sum"]);
    }
    project.write("x.lean", RIGHT);
    project.write("P.lean", "import x\ntheorem p : 1 + 1 = 2 := sum\n");
    assert!(!project.lake(&["build"]));
    project.expect("build", 2, &["no package has the module x"]);
    project.expect("check P.lean", 1, &["no package has the module x"]);
}
