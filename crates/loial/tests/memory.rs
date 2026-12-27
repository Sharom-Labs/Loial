//! What workers do when they are idle, or when there isn't enough memory for everybody.
//!
//! This needs a built worker, and `lean` and `lake` on the path: `cargo test --test memory -- --ignored`.

mod common;

use common::worktrees::{FILES, Worktree, Worktrees, read};
use serde_json::json;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

fn children(process: &str) -> Vec<String> {
    let output = Command::new("pgrep").args(["-P", process]).output().unwrap();
    String::from_utf8(output.stdout).unwrap().lines().map(String::from).collect()
}

/// The process that stays for a worktree.
fn resident(worktree: &Worktree) -> String {
    let output = Command::new("ps").args(["-axo", "pid=,command="]).output().unwrap();
    let text = String::from_utf8(output.stdout).unwrap();
    let end = format!("serve {}", worktree.folder.display());
    let line = text.lines().find(|line| line.trim_end().ends_with(&end)).unwrap();
    line.split_whitespace().next().unwrap().into()
}

fn check(worktree: &Worktree, file: &str) -> (i32, String) {
    let output = worktree.command(env!("CARGO_BIN_EXE_loial")).args(["check", file]).output().unwrap();
    let text = String::from_utf8_lossy(&output.stdout).into_owned() + &String::from_utf8_lossy(&output.stderr);
    eprintln!("{text}");
    (output.status.code().unwrap(), text)
}

/// Workers forget only what saves time. So the same processes go on, and all results are what they would have been.
#[test]
#[ignore = "needs Lean and a built worker"]
fn rested_workers_give_the_same_results() {
    let worktrees = Worktrees::new("rest");
    let project = worktrees.add("project", json!({"store": "off", "rest_seconds": 1}));
    let rest = || std::thread::sleep(Duration::from_secs(3));
    assert_eq!(project.build(&[]), (0, 4, 0));
    let file = "Small/Middle.lean";
    let text = FILES[1].1;
    project.write_module("Middle", &format!("{text}\ntheorem more : three + 1 = 4 := by simp [three]\n"));
    assert_eq!(check(&project, file).0, 0);
    assert_eq!(project.build(&[file]), (0, 1, 0));
    let resident = resident(&project);
    let before = children(&resident);
    assert_eq!(before.len(), 2);
    rest();
    // A wrong proof beside proofs that were right before, and then a wrong use of a definition that has changed.
    project.write_module("Middle", &format!("{text}\ntheorem more : three + 1 = 5 := by simp [three]\n"));
    assert_eq!(check(&project, file).0, 1);
    assert_eq!(project.build(&[file]).0, 1);
    rest();
    project.write_module("Base", &FILES[0].1.replace(":= 3", ":= 4"));
    assert_eq!(check(&project, file).0, 1);
    assert_eq!(project.build(&[file]).0, 1);
    rest();
    // Only the worker has this version of `Base` for checks.
    let uses_new = "\ntheorem four : three = 4 := by simp [three]\n";
    project.write_module("Leaf", &format!("import Small.Base\n{uses_new}"));
    assert_eq!(check(&project, "Small/Leaf.lean").0, 0);
    project.write_module("Leaf", FILES[2].1);
    let good = "\ntheorem more : three + 1 = 4 := by simp [three]\n\ntheorem last : three = 3 := three_eq\n";
    project.write_module("Base", FILES[0].1);
    project.write_module("Middle", &format!("{text}{good}"));
    assert_eq!(check(&project, file).0, 0);
    rest();
    assert_eq!(check(&project, file).0, 0);
    assert_eq!(project.build(&[]).0, 0);
    assert_eq!(children(&resident), before);
    project.assert_finished();
    let public = project.compiled("Middle.olean");
    assert_eq!(project.build(&["--fresh", file]).0, 0);
    assert!(project.compiled("Middle.olean") == public);
}

/// With nearly no memory, a build still ends, and makes the same.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_build_without_a_share_checks_one_file_at_once() {
    let worktrees = Worktrees::new("little");
    let add = |name: &str, settings| {
        let project = worktrees.add(name, settings);
        for number in 0..12 {
            let text = format!(
                "import Small.Base\n\ntheorem t{number} : three + {number} = {number} + 3 := by simp [three, Nat.add_comm]\n"
            );
            project.write_module(&format!("Other{number}"), &text);
        }
        project
    };
    let usual = add("usual", json!({"store": "off"}));
    assert_eq!(usual.build(&[]), (0, 16, 0));
    let little = add("little", json!({"store": "off", "all_builds_megabytes": 1}));
    let output = little.build_command(&[]).output().unwrap();
    let (counts, text) = read(&output);
    assert_eq!(counts, (0, 16, 0));
    assert!(text.contains("fewer files at once"));
    for file in ["Middle.olean", "Leaf.olean", "Other7.olean", "Other11.olean"] {
        assert!(usual.compiled(file) == little.compiled(file), "{file}");
    }
}

/// The part of a build that was killed is there for others at once.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_killed_build_leaves_nothing_behind() {
    let worktrees = Worktrees::new("killed");
    let slow = "import Lean\n\nrun_cmd IO.sleep 60000\n";
    let first = worktrees.add("first", json!({"store": "off"}));
    first.write_module("Slow", slow);
    let mut build = first.build_command(&["Small/Slow.lean"]);
    let mut build = build.stdout(Stdio::null()).stderr(Stdio::null()).spawn().unwrap();
    let shares = || std::fs::read_dir(worktrees.shares()).into_iter().flatten().count();
    let start = Instant::now();
    while shares() == 0 {
        assert!(start.elapsed() < Duration::from_secs(60));
        std::thread::sleep(Duration::from_millis(50));
    }
    let process = resident(&first);
    // Until the worker runs, so that it could have inherited something.
    while children(&process).is_empty() {
        std::thread::sleep(Duration::from_millis(50));
    }
    let worker = children(&process).remove(0);
    let second = worktrees.add("second", json!({"store": "off", "all_builds_megabytes": 1000}));
    let limited = second.build_command(&["Small/Base.lean", "Small/Old.lean"]).output().unwrap();
    assert_eq!(read(&limited).0, (0, 3, 0));
    assert_eq!(shares(), 1);
    // The worker may live on for a moment, and it doesn't hold the part either.
    assert!(Command::new("kill").args(["-STOP", &worker]).status().unwrap().success());
    assert!(Command::new("kill").args(["-9", &process]).status().unwrap().success());
    build.wait().unwrap();
    assert_eq!(second.build(&["Small/Leaf.lean"]).0, 0);
    assert_eq!(shares(), 0);
    let _ = Command::new("kill").args(["-9", &worker]).status();
}
