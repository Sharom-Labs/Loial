//! What a file says also depends on things besides the texts of the project. If one of them changes, nothing old counts.
//!
//! This needs a built worker, and `lean` and `lake` on the path: `cargo test --test other_inputs -- --ignored`.

mod common;

use common::project::{Project, library};
use std::path::{Path, PathBuf};
use std::process::Command;

fn globs(name: &str) -> String {
    library(name, &format!("globs = [\"{name}.+\"]\n"))
}

/// Has a proof that needs one of its parts.
const NEEDS: &str = "theorem two (h : 1 = 2) : 3 = 3 := rfl\n";

#[test]
#[ignore = "needs Lean and a built worker"]
fn arguments_of_the_project() {
    let project = Project::new("arguments", &format!("defaultTargets = [\"P\"]\n{}", globs("P")));
    project.write("P/A.lean", NEEDS);
    project.write("P/B.lean", "import P.A\ntheorem four : 4 = 4 := rfl\n");
    let strict = "lean_arguments = [\"-DwarningAsError=true\"]\n";
    let wrong = |by: &str| {
        eprintln!("{by}");
        project.write("loial.toml", strict);
        project.expect("check P/A.lean", 1, &["linter.unusedVariables"]);
        project.expect("check P/B.lean", 1, &["P.A has errors"]);
        project.expect("build", 1, &["linter.unusedVariables", "1 files wait"]);
        project.expect("build --fresh", 1, &["linter.unusedVariables"]);
        std::fs::remove_file(project.0.join("loial.toml")).unwrap();
        project.expect("check P/A.lean", 0, &["checked"]);
        project.expect("build", 0, &["finished"]);
        project.expect("build", 0, &["2 up to date"]);
    };
    project.expect("build", 0, &["2 built"]);
    wrong("Loial");
    std::fs::remove_dir_all(project.0.join(".lake/build")).unwrap();
    assert_eq!(project.run("lake", &["build"]).0, 0);
    wrong("Lake");
    // Files with the arguments are finished.
    project.write("P/A.lean", "theorem two : 3 = 3 := rfl\n");
    project.write("loial.toml", strict);
    project.expect("build", 0, &["2 built"]);
    project.expect("build", 0, &["2 up to date"]);
    // `lean` gets them, too.
    project.write("P/A.lean", NEEDS);
    let lakefile =
        format!("name = \"p\"\ndefaultTargets = [\"P\"]\nmoreLeanArgs = [\"--memory=8000\"]\n{}", globs("P"));
    project.write("lakefile.toml", &lakefile);
    project.expect("build", 1, &["checked by lean", "linter.unusedVariables"]);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn packages_that_the_manifest_does_not_name() {
    let requires = "[[require]]\nname = \"dep\"\npath = \"dep\"\n";
    let project = Project::new("overrides", &format!("defaultTargets = [\"P\"]\n{}{requires}", globs("P")));
    for (folder, text) in [("dep", "theorem gap : 3 = 4 → 3 = 4 := id\n"), ("dep2", "theorem gap : 3 = 3 := rfl\n")] {
        project.write(&format!("{folder}/lakefile.toml"), &format!("name = \"dep\"\n{}", globs("Dep")));
        project.write(&format!("{folder}/Dep/A.lean"), text);
    }
    project.write("P/A.lean", "import Dep.A\ntheorem uses (h : 3 = 4) : 3 = 4 := gap h\n");
    project.expect("build", 0, &["finished"]);
    project.expect("check P/A.lean", 0, &["checked"]);
    let entry = "{\"type\": \"path\", \"name\": \"dep\", \"dir\": \"dep2\", \"inherited\": false, \"configFile\": \"lakefile\"}";
    let overrides = format!("{{\"version\": \"1.1.0\", \"packages\": [{entry}]}}");
    project.write(".lake/package-overrides.json", &overrides);
    project.expect("check P/A.lean", 1, &["rejected"]);
    project.expect("build", 1, &["P/A.lean:2:"]);
    assert_eq!(project.run("lake", &["build"]).0, 1);
    std::fs::remove_file(project.0.join(".lake/package-overrides.json")).unwrap();
    project.expect("build", 0, &["finished"]);
    // The lakefile of a package has another name than usual.
    let options = "[leanOptions]\nautoImplicit = false\n";
    project.write("dep/other.toml", &format!("name = \"dep\"\n{}", globs("Dep")));
    std::fs::remove_file(project.0.join("dep/lakefile.toml")).unwrap();
    let manifest = std::fs::read_to_string(project.0.join("lake-manifest.json")).unwrap();
    project.write(
        "lake-manifest.json",
        &manifest.replace("\"lakefile\"", "\"other.toml\"").replace("lakefile.toml", "other.toml"),
    );
    project.write("dep/Dep/A.lean", "theorem gap (h : (a : Nat) = 4) : a = 4 := h\n");
    project.expect("build", 0, &["finished"]);
    project.write("dep/other.toml", &format!("name = \"dep\"\n{options}{}", globs("Dep")));
    project.expect("check P/A.lean", 1, &["Dep.A has errors"]);
    project.expect("build", 1, &["dep/Dep/A.lean:1:"]);
    assert_eq!(project.run("lake", &["build"]).0, 1);
}

/// A folder with programs that work like those of `elan`, but take their choice from a file `chosen`, as if it was the
/// default version or an override. Lean itself is the real one.
fn chooser(folder: &Path) -> PathBuf {
    let home = std::env::home_dir().unwrap().join(".elan/toolchains");
    let programs = folder.join("programs");
    std::fs::create_dir_all(&programs).unwrap();
    for name in ["lean", "lake"] {
        let path = programs.join(name);
        let script = format!(
            "#!/bin/sh\nchosen=$(cat {})\nbin={}/leanprover--lean4---$chosen/bin\nPATH=$bin:$PATH exec $bin/{name} \"$@\"\n",
            folder.join("chosen").display(),
            home.display()
        );
        std::fs::write(&path, script).unwrap();
        assert!(Command::new("chmod").arg("+x").arg(&path).status().unwrap().success());
    }
    programs
}

/// Both supported versions have to be installed.
#[test]
#[ignore = "needs Lean and a built worker"]
fn another_version_of_lean() {
    let mut project = Project::new("version", &format!("defaultTargets = [\"P\"]\n{}", globs("P")));
    let settings = std::fs::read_to_string(project.settings()).unwrap();
    // Each version needs its own worker.
    let settings: Vec<&str> = settings.lines().filter(|line| !line.starts_with("program = ")).collect();
    std::fs::write(project.settings(), settings.join("\n")).unwrap();
    // They stay for the next run.
    project.set("XDG_CACHE_HOME", env!("CARGO_TARGET_TMPDIR").into());
    project.write("P/A.lean", "import Lean\nrun_cmd if Lean.version.minor != 35 then throwError \"needs 4.35\"\n");
    let steps = |project: &Project, choose: &dyn Fn(&str)| {
        for round in 0..2 {
            choose("v4.35.0");
            project.expect("build", 0, &["finished"]);
            project.expect("check P/A.lean", 0, &["checked"]);
            choose("v4.36.0");
            if round == 0 {
                project.expect("build", 1, &["needs 4.35"]);
                project.expect("check P/A.lean", 1, &["needs 4.35"]);
            } else {
                project.expect("check --fresh P/A.lean", 1, &["needs 4.35"]);
            }
        }
    };
    let folder = project.0.clone();
    steps(&project, &|version| {
        std::fs::write(folder.join("lean-toolchain"), format!("leanprover/lean4:{version}\n")).unwrap();
    });
    // The same with programs that don't look at that file.
    let programs = chooser(&project.0);
    let path = std::env::join_paths(
        std::iter::once(programs).chain(std::env::split_paths(&std::env::var_os("PATH").unwrap())),
    );
    project.set("PATH", path.unwrap());
    steps(&project, &|version| std::fs::write(folder.join("chosen"), version).unwrap());
}

/// Replays keep a file green whose text doesn't work anymore. Whoever has seen that must not lose sight of it.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_text_that_has_failed() {
    let project = Project::new("failed", &format!("defaultTargets = [\"P\"]\n{}", globs("P")));
    let base = |mark: &str| format!("def f (n : Nat) : Nat := n + 0\n{mark}theorem f_eq (n : Nat) : f n = n := rfl\n");
    let start = |project: &Project| {
        project.write("P/D.lean", &base("@[simp] "));
        project.write("P/U.lean", "import P.D\ntheorem uses (n : Nat) : f n = n := by simp\n");
        project.expect("build --fresh", 0, &["finished"]);
        project.write("P/D.lean", &base(""));
        project.expect("build", 0, &["1 proofs replayed, checked"]);
        project.expect("build", 0, &["2 up to date; 1 proofs replayed by earlier builds"]);
    };
    for fresh in ["build --fresh", "check --fresh P/U.lean"] {
        start(&project);
        project.expect(fresh, 1, &["simp"]);
        for _ in 0..2 {
            project.expect("build", 1, &["P/U.lean:2:"]);
            project.expect("check P/U.lean", 1, &["rejected"]);
        }
        assert_eq!(project.run("lake", &["build"]).0, 1);
        // Another text is something new.
        project.write("P/U.lean", "import P.D\ntheorem uses (n : Nat) : f n = n := by simp [f]\n");
        project.expect("build", 0, &["finished"]);
        project.expect("check P/U.lean", 0, &["checked"]);
    }
}

/// Lake doesn't know that such a file has read another one.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_macro_that_includes_a_file() {
    let project = Project::new("include", &format!("defaultTargets = [\"P\"]\n{}", globs("P")));
    project.write("P/M.lean", "macro \"embed\" : term => `(include_str \"x.txt\")\n");
    project.write("P/N.lean", "import P.M\n");
    project.write("P/B.lean", "import P.N\ntheorem one : embed = \"one\" := by decide\n");
    for by in ["lake", "loial"] {
        project.write("P/x.txt", "one");
        if by == "lake" {
            assert_eq!(project.run("lake", &["build"]).0, 0);
        } else {
            project.expect("build", 0, &["finished"]);
            project.expect("build", 0, &["3 up to date"]);
        }
        project.write("P/x.txt", "two");
        project.expect("check P/B.lean", 1, &["rejected"]);
        project.expect("build", 1, &["P/B.lean:2:"]);
    }
}

/// The project isn't wrong then, so it isn't rejected.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_damaged_compiled_file() {
    let project = Project::new("damaged", &format!("defaultTargets = [\"P\"]\n{}", globs("P")));
    project.write("P/A.lean", "theorem one : 1 = 1 := rfl\n");
    project.write("P/B.lean", "import P.A\ntheorem two : 1 = 1 := one\n");
    project.expect("build", 0, &["2 built"]);
    project.write(".lake/build/lib/lean/P/A.olean", "nonsense");
    project.expect("check P/B.lean", 2, &["not checked", "P/A.olean isn't the file that was built"]);
    std::fs::remove_file(project.0.join(".lake/build/lib/lean/P/A.olean")).unwrap();
    project.expect("build", 0, &["finished"]);
    project.expect("check P/B.lean", 0, &["checked"]);
}
