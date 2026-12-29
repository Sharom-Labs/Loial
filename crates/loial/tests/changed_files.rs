//! `loial build --since COMMIT` and `loial check` without files leave out nothing without a word.
//!
//! This needs a built worker, and `lean` and `lake` on the path: `cargo test --test changed_files -- --ignored`.

mod common;

use common::project::Project;

const LIBRARY: &str = "defaultTargets = [\"P\"]\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n";
const PROVED: &str = "theorem one : 1 = 1 := rfl\n";

fn git(project: &Project, arguments: &[&str]) {
    let identity = ["-c", "user.name=test", "-c", "user.email=test@example.org"];
    assert_eq!(project.run("git", &[&identity[..], arguments].concat()).0, 0);
}

fn commit(project: &Project) {
    git(project, &["add", "-A"]);
    git(project, &["commit", "-qm", "all"]);
}

/// `A` imports `F`, and `Z` nothing.
fn project(name: &str) -> Project {
    let project = Project::new(name, LIBRARY);
    project.write(".gitignore", ".lake*\n");
    project.write("P/F.lean", PROVED);
    project.write("P/A.lean", "import P.F\ntheorem two : 1 = 1 := one\n");
    project.write("P/Z.lean", "theorem three : 1 = 1 := rfl\n");
    git(&project, &["init", "-q"]);
    commit(&project);
    project.expect("build", 0, &["3 built"]);
    project
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn deleted_files() {
    let project = project("deleted");
    project.expect("build --since HEAD", 0, &["0 files"]);
    std::fs::remove_file(project.0.join("P/F.lean")).unwrap();
    project.expect("build --since HEAD", 2, &["P.F, imported by P.A"]);
    project.expect("check", 1, &["rejected P/A.lean", "P.F"]);
    // Something else that has changed doesn't hide it.
    project.write("P/Z.lean", "theorem three : 2 = 2 := rfl\n");
    project.expect("build --since HEAD", 2, &["P.F, imported by P.A"]);
    project.expect("check", 1, &["rejected P/A.lean", "checked P/Z.lean"]);
    // Nothing imports it anymore.
    project.write("P/A.lean", "theorem two : 1 = 1 := rfl\n");
    project.expect("build --since HEAD", 0, &["2 files, 2 built"]);
    project.expect("check", 0, &["checked P/A.lean"]);
    commit(&project);
    std::fs::remove_file(project.0.join("P/A.lean")).unwrap();
    project.expect("build --since HEAD", 0, &["0 files"]);
    project.expect("check", 2, &["only deleted files differ"]);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn renamed_files() {
    let project = project("renamed");
    git(&project, &["mv", "P/F.lean", "P/G.lean"]);
    project.expect("build --since HEAD", 2, &["P.F, imported by P.A"]);
    project.expect("check", 1, &["rejected P/A.lean", "checked P/G.lean"]);
    project.write("P/A.lean", "import P.G\ntheorem two : 1 = 1 := one\n");
    project.expect("build --since HEAD", 0, &["2 files"]);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn files_of_no_library() {
    let project = project("homeless");
    project.write("Scratch/T.lean", "theorem wrong : 1 = 2 := rfl\n");
    project.expect("build --since HEAD", 2, &["Scratch/T.lean: it belongs to no library"]);
    project.expect("check", 1, &["rejected Scratch/T.lean"]);
    project.write("P/Z.lean", "theorem three : 2 = 2 := rfl\n");
    project.expect("build --since HEAD", 2, &["Scratch/T.lean: it belongs to no library", "1 built"]);
    project.expect("build --since HEAD --json", 2, &["\"status\":\"not checked\""]);
    std::fs::remove_file(project.0.join("Scratch/T.lean")).unwrap();
    project.expect("build --since HEAD", 0, &["1 up to date"]);
    // Another project in a folder of this one.
    project.write("other/lakefile.toml", "name = \"other\"\n");
    project.write("other/T.lean", PROVED);
    project.expect("build --since HEAD", 0, &["other/T.lean differs, too, but it belongs to another project"]);
    project.expect("check", 0, &["other/T.lean differs, too, but it belongs to another project"]);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn packages_in_the_project() {
    let project = Project::new("local", &format!("{LIBRARY}[[require]]\nname = \"dep\"\npath = \"dep\"\n"));
    project.write(".gitignore", ".lake\nlake-manifest.json\n");
    project.write("dep/lakefile.toml", "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\nglobs = [\"Dep.+\"]\n");
    project.write("dep/Dep/F.lean", PROVED);
    project.write("P/A.lean", "import Dep.F\ntheorem two : 1 = 1 := one\n");
    git(&project, &["init", "-q"]);
    commit(&project);
    project.expect("build", 0, &["2 built"]);
    project.write("dep/Dep/F.lean", "theorem other : 1 = 1 := rfl\n");
    project.expect("build --since HEAD", 0, &["1 files, 1 built"]);
    project.expect("build --since HEAD --importers", 1, &["P/A.lean"]);
    std::fs::remove_file(project.0.join("dep/Dep/F.lean")).unwrap();
    project.expect("build --since HEAD", 2, &["Dep.F, imported by P.A"]);
    project.expect("check", 1, &["rejected P/A.lean"]);
}

/// Not only Lean files decide what a build says.
#[test]
#[ignore = "needs Lean and a built worker"]
fn files_that_are_not_lean_files() {
    let project = Project::new("others", LIBRARY);
    let lakefile = std::fs::read_to_string(project.0.join("lakefile.toml")).unwrap();
    let with_option = format!("leanOptions = {{ maxRecDepth = 5000 }}\n{lakefile}");
    let decided = "theorem deep : (List.range 300).foldl (· + ·) 0 = 44850 := by decide\n";
    for (name, text) in [
        (".gitignore", ".lake*\n"),
        ("lakefile.toml", &with_option),
        ("README.md", "one"),
        ("P/F.lean", PROVED),
        ("P/D.lean", decided),
        ("P/d.txt", "aaa"),
        ("P/e.txt", "aaa"),
        ("P/C.lean", "def s := include_str \"d.txt\"\nexample : s = \"aaa\" := rfl\n"),
        ("P/M.lean", "macro \"text!\" : term => `(include_str \"e.txt\")\n"),
        ("P/N.lean", "import P.M\nexample : text! = \"aaa\" := rfl\n"),
    ] {
        project.write(name, text);
    }
    git(&project, &["init", "-q"]);
    commit(&project);
    project.expect("build", 0, &["5 built"]);
    let undo = || git(&project, &["checkout", "-q", "."]);

    project.write("README.md", "two");
    project.expect("build --since HEAD", 0, &["README.md differs, but it isn't a Lean file", "up to date"]);
    // Also without what earlier builds know.
    std::fs::rename(project.0.join(".lake"), project.0.join(".lake-before")).unwrap();
    for (file, module) in [("P/d.txt", "P/C.lean"), ("P/e.txt", "P/N.lean")] {
        undo();
        project.write(file, "bbb");
        project.expect("build --since HEAD", 1, &[module]);
    }
    std::fs::remove_dir_all(project.0.join(".lake")).unwrap();
    std::fs::rename(project.0.join(".lake-before"), project.0.join(".lake")).unwrap();
    for (file, module) in [("P/d.txt", "P/C.lean"), ("P/e.txt", "P/N.lean")] {
        undo();
        project.write(file, "bbb");
        project.expect("build --since HEAD", 1, &[module]);
        std::fs::remove_file(project.0.join(file)).unwrap();
        project.expect("build --since HEAD", 1, &[module]);
    }

    undo();
    project.write("lakefile.toml", &lakefile);
    project.expect("build --since HEAD", 1, &["lakefile.toml differs, so all files count as changed", "P/D.lean"]);
    undo();
    project.expect("build", 0, &[]);
    let toolchain = std::fs::read_to_string(project.0.join("lean-toolchain")).unwrap();
    project.write("lean-toolchain", &format!("{toolchain}\n"));
    project.expect("build --since HEAD", 0, &["lean-toolchain differs", "5 files"]);
    undo();
    project.write("loial.toml", "strict = true\n");
    project.expect("build --since HEAD", 0, &["loial.toml differs", "5 files"]);
    std::fs::remove_file(project.0.join("loial.toml")).unwrap();

    // Its files are built with the others, but Git doesn't say what has changed.
    project.write("P/Sub/X.lean", "theorem wrong : 1 = 2 := rfl\n");
    assert_eq!(project.run("git", &["-C", "P/Sub", "init", "-q"]).0, 0);
    git(&project, &["-C", "P/Sub", "add", "-A"]);
    git(&project, &["-C", "P/Sub", "commit", "-qm", "all"]);
    project.expect("build --since HEAD", 0, &["P/Sub", "changes in it weren't considered"]);
}
