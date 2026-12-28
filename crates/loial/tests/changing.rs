//! Files that change while a build runs, and change back. Each record has to be about what Lean has seen.
//!
//! This needs a built worker, and `lean` and `lake` on the path: `cargo test --test changing -- --ignored`.

mod common;

use common::worktrees::{Worktree, Worktrees};
use serde_json::json;
use std::path::Path;
use std::process::{Child, Stdio};
use std::time::{Duration, Instant};

/// A command that says when it runs, and waits until it may go on.
fn pause(folder: &Path, name: &str) -> String {
    let [here, go] = ["here", "go"].map(|kind| folder.join(format!("{name}.{kind}")));
    format!(
        "run_cmd do\n  IO.FS.writeFile {here:?} \"\"\n  for _ in [0:600] do\n    \
         if ← System.FilePath.pathExists {go:?} then return\n    IO.sleep 100\n"
    )
}

fn wait_until(mut condition: impl FnMut() -> bool) {
    let start = Instant::now();
    while !condition() {
        assert!(start.elapsed() < Duration::from_secs(120), "nothing has happened");
        std::thread::sleep(Duration::from_millis(20));
    }
}

fn start(worktree: &Worktree) -> Child {
    let mut command = worktree.command(env!("CARGO_BIN_EXE_loial"));
    command.args(["build", "--strict"]).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap()
}

fn end(build: Child) -> (i32, String) {
    let output = build.wait_with_output().unwrap();
    let text = String::from_utf8([output.stdout, output.stderr].concat()).unwrap();
    eprintln!("{text}");
    (output.status.code().unwrap(), text)
}

const FALSE: &str = "import Small.Slow\ntheorem wrong : 1 = 2 := rfl\n";

#[test]
#[ignore = "needs Lean and a built worker"]
fn a_text_that_changes_back_isnt_finished() {
    // With the argument, Loial leaves the files to `lean`.
    for (name, arguments) in [("worker", ""), ("lean", "moreLeanArgs = [\"--memory=8000\"]\n")] {
        let worktrees = Worktrees::new(&format!("changing-{name}"));
        let add = |name: &str| {
            let worktree = worktrees.add(name, json!({}));
            let lakefile = std::fs::read_to_string(worktree.folder.join("lakefile.toml")).unwrap();
            worktree.write("lakefile.toml", &format!("{lakefile}{arguments}"));
            // Both worktrees wait for the same files, so that they have the same texts.
            worktree.write_module("Slow", &format!("import Lean\n{}", pause(&worktrees.folder, "slow")));
            worktree.write_module("Wrong", FALSE);
            worktree
        };
        let first = add("first");
        let is_there = |name: &str| worktrees.folder.join(name).exists();
        let mut build = start(&first);
        wait_until(|| is_there("slow.here"));
        let right = format!(
            "import Small.Slow\nimport Lean\n{}theorem wrong : 1 = 1 := rfl\n",
            pause(&worktrees.folder, "right")
        );
        first.write_module("Wrong", &right);
        std::fs::write(worktrees.folder.join("slow.go"), "").unwrap();
        // Lean sees this text, or Loial notices the change.
        wait_until(|| is_there("right.here") || build.try_wait().unwrap().is_some());
        first.write_module("Wrong", FALSE);
        std::fs::write(worktrees.folder.join("right.go"), "").unwrap();
        let (code, text) = end(build);
        assert!(code == 2 && text.contains("has changed during the build"), "{text}");
        let (code, text) = end(start(&first));
        assert!(code == 1 && text.contains("Wrong.lean:2"), "{text}");
        // The store has nothing about it either.
        let (code, text) = end(start(&add("second")));
        assert!(code == 1 && text.contains("Wrong.lean:2"), "{text}");
    }
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn an_import_that_another_program_builds_is_noticed() {
    let worktrees = Worktrees::new("rebuilt");
    let worktree = worktrees.add("one", json!({}));
    assert!(worktree.command("lake").arg("build").output().unwrap().status.success());
    worktree.write_module("Slow", &format!("import Lean\nimport Small.Base\n{}", pause(&worktrees.folder, "slow")));
    let build = start(&worktree);
    wait_until(|| worktrees.folder.join("slow.here").exists());
    let record = worktree.folder.join(".lake/build/lib/lean/Small/Base.trace");
    let text = std::fs::read(&record).unwrap();
    std::fs::remove_file(&record).unwrap();
    std::fs::write(&record, text).unwrap();
    std::fs::write(worktrees.folder.join("slow.go"), "").unwrap();
    let (code, text) = end(build);
    assert!(code == 2 && text.contains("another program has built its import Small.Base"), "{text}");
    assert_eq!(end(start(&worktree)).0, 0);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn a_lakefile_that_changes_while_lake_reads_it_doesnt_count() {
    let worktrees = Worktrees::new("lakefile");
    let worktree = worktrees.add("one", json!({}));
    std::fs::remove_file(worktree.folder.join("lakefile.toml")).unwrap();
    let text = format!(
        "import Lake\nopen Lake DSL\n{}package small\n@[default_target] lean_lib Small where\n  globs := #[.submodules `Small]\n",
        pause(&worktrees.folder, "lakefile")
    );
    worktree.write("lakefile.lean", &text);
    let build = start(&worktree);
    wait_until(|| worktrees.folder.join("lakefile.here").exists());
    worktree.write("lakefile.lean", &text.replace("package small", "package other"));
    worktree.write("lakefile.lean", &text);
    std::fs::write(worktrees.folder.join("lakefile.go"), "").unwrap();
    let (code, text) = end(build);
    assert!(code == 2 && text.contains("was changed while Lake was reading it"), "{text}");
    assert_eq!(end(start(&worktree)).0, 0);
}
