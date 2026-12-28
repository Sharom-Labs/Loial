//! What isn't proved: without `--strict`, it is built and named, and with it, it is an error. Each command decides that for itself.
//!
//! This needs a built worker, and `lean` and `lake` on the path: `cargo test --test strict -- --ignored`.

mod common;

use common::worktrees::{Worktree, Worktrees};
use serde_json::{Value, json};
use std::process::Output;

const LEAF: &str = "Small/Leaf.lean";
const OPEN: &str = "module\n\npublic section\n\n@[expose] def three : Nat := 3\n\ntheorem later : 1 = 2 := sorry\n";

fn text(output: &Output) -> (i32, String) {
    let text = String::from_utf8([&output.stdout[..], &output.stderr].concat()).unwrap();
    eprintln!("{text}");
    (output.status.code().unwrap(), text)
}

fn run(worktree: &Worktree, arguments: &[&str]) -> (i32, String) {
    text(&worktree.command(env!("CARGO_BIN_EXE_loial")).args(arguments).output().unwrap())
}

fn run_json(worktree: &Worktree, arguments: &[&str]) -> (i32, Value) {
    let output = worktree.command(env!("CARGO_BIN_EXE_loial")).args(arguments).arg("--json").output().unwrap();
    text(&output);
    (output.status.code().unwrap(), serde_json::from_slice(&output.stdout).unwrap())
}

/// Builds and checks in both ways, one after the other. The first builds have something to do, and the later ones haven't.
fn expect_both(worktree: &Worktree, name: &str) {
    for _ in 0..2 {
        for command in [&["build"][..], &["build", LEAF], &["check", LEAF]] {
            let (code, text) = run(worktree, command);
            assert!(code == 0 && text.contains(name) && text.contains("--strict"), "{command:?}\n{text}");
            assert!(!text.starts_with("checked") && !text.contains("finished:"), "{command:?}\n{text}");
            let (code, text) = run(worktree, &[command, &["--strict"]].concat());
            assert!(code == 1 && text.contains(name), "{command:?}\n{text}");
        }
    }
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn each_command_decides_whether_sorry_is_an_error() {
    let worktrees = Worktrees::new("strict");
    let worktree = worktrees.add("one", json!({}));
    // It is only in an import of the files that are asked for.
    worktree.write_module("Base", OPEN);
    expect_both(&worktree, "later");
    for (more, code) in [(&[][..], 0), (&["--strict"], 1)] {
        let (found, answer) = run_json(&worktree, &[&["build"], more].concat());
        assert_eq!((found, &answer["ok"], &answer["proved"]), (code, &json!(code == 0), &json!(false)));
        assert_eq!((&answer["strict"], answer["unproved"].as_array().unwrap().len()), (&json!(code == 1), 1));
        let (found, answer) = run_json(&worktree, &[&["check", LEAF], more].concat());
        let file = &answer["files"][0];
        assert_eq!((found, &file["strict"], &file["unproved"][0][0]), (code, &json!(code == 1), &json!("Small.Base")));
        assert_eq!(file["result"], if code == 0 { "accepted" } else { "rejected" });
    }
    // Lake has built it, or it is hidden.
    for hidden in [
        "set_option warn.sorry false\nexample : 1 = 2 := sorry\n",
        "example : 1 = 2 := sorry\n",
        "axiom wish : 1 = 2\n",
    ] {
        worktree.write_module("Base", &OPEN.replace("theorem later : 1 = 2 := sorry\n", hidden));
        assert!(worktree.command("lake").arg("build").output().unwrap().status.success());
        expect_both(&worktree, if hidden.starts_with("axiom") { "wish" } else { "sorry" });
    }
    worktree.write("loial.toml", "allowed_axioms = [\"wish\"]\n");
    assert_eq!(run(&worktree, &["build", "--strict"]).0, 0);
    assert!(run(&worktree, &["build"]).1.contains("finished:"));
    assert!(run(&worktree, &["check", LEAF]).1.starts_with("checked"));
    // An error is one in both ways, whatever else is open.
    worktree.write_module("Base", &format!("{OPEN}theorem wrong : 1 = 2 := rfl\n"));
    for command in [&["build"][..], &["check", LEAF], &["check", "Small/Base.lean"]] {
        assert_eq!(run(&worktree, command).0, 1, "{command:?}");
    }
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn files_that_import_it_are_named() {
    let worktrees = Worktrees::new("importers");
    let worktree = worktrees.add("one", json!({}));
    worktree.write_module("Leaf", "module\n\nimport Small.Middle\n\ntheorem last : 1 = 2 := sorry\n");
    let command = ["check", "--importers", "Small/Middle.lean"];
    let (code, text) = run(&worktree, &command);
    assert!(code == 0 && text.starts_with("checked") && text.contains("Small.Leaf has `sorry` in last"), "{text}");
    let (code, text) = run(&worktree, &[&command[..], &["--strict"]].concat());
    assert!(code == 1 && text.contains("Small.Leaf has `sorry` in last"), "{text}");
}

/// The project's own choice holds for everyone, and only there.
#[test]
#[ignore = "needs Lean and a built worker"]
fn worktrees_with_different_settings_share_a_server() {
    let worktrees = Worktrees::new("choices");
    let settings = json!({"server": {"enabled": true}});
    // With a long path, there would be another place for the server, and the end of this test must not reach any other server.
    let place = std::path::Path::new("/tmp").join(format!("loial-strict-{}", std::process::id()));
    std::fs::create_dir_all(&place).unwrap();
    let [loose, strict] = ["loose", "strict"].map(|name| worktrees.add(name, settings.clone()));
    let commands = |worktree: &Worktree, code: i32| {
        for command in [&["build", LEAF][..], &["check", LEAF], &["build"]] {
            // The same server for both.
            let mut process = worktree.command(env!("CARGO_BIN_EXE_loial"));
            process.env("TMPDIR", &place).env("LOIAL_SETTINGS", &loose.settings);
            let (found, text) = text(&process.args(command).output().unwrap());
            assert_eq!(found, code, "{command:?}\n{text}");
        }
    };
    for worktree in [&loose, &strict] {
        worktree.write_module("Base", OPEN);
    }
    strict.write("loial.toml", "strict = true\n");
    std::thread::scope(|scope| {
        for (worktree, code) in [(&loose, 0), (&strict, 1)] {
            scope.spawn(move || (0..3).for_each(|_| commands(worktree, code)));
        }
    });
    // A change of the setting counts at once.
    strict.write("loial.toml", "strict = false\n");
    loose.write("loial.toml", "strict = true\n");
    commands(&strict, 0);
    commands(&loose, 1);
    let mut stop = loose.command(env!("CARGO_BIN_EXE_loial"));
    let output = stop.env("TMPDIR", &place).args(["stop", "--all"]).output().unwrap();
    assert!(!text(&output).1.contains("no server is running"));
    let _ = std::fs::remove_dir_all(&place);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn both_kinds_and_the_kernel() {
    let worktrees = Worktrees::new("kinds");
    let worktree = worktrees.add("one", json!({}));
    let both = "axiom wish : 1 = 2\ntheorem open_end : 3 = 4 := sorry\n";
    worktree.write_module("Leaf", both);
    expect_both(&worktree, "`sorry` in open_end; additional axioms: wish (wish)");
    let skipped = "set_option debug.skipKernelTC true in\ntheorem skipped : 1 = 1 := rfl\n";
    worktree.write_module("Leaf", skipped);
    expect_both(&worktree, "`debug.skipKernelTC` is used");
}
