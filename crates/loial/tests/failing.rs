//! Proofs that fail, for a user of `build` and `check`: neither may accept them, and both have to show Lean's error, also when
//! the same proof was right before, and when nothing has changed since.
//!
//! This needs a built worker, and `lean` and `lake` on the path: `cargo test --test failing -- --ignored`.

mod common;

use common::project::{Project, library};

/// A tactic with a goal that it proves, and one that it can't.
const TACTICS: [(&str, &str, &str); 7] = [
    ("grind", "a + b = b + a", "a * b = b + a"),
    ("simp_all", "a + 0 = a", "a + 0 = b"),
    ("lia", "a + b = b + a", "a * b = b + a"),
    ("omega", "a + b = b + a", "a * b = b + a"),
    ("simp", "a + 0 = a", "a + 0 = b"),
    ("simpa using missing", "a + 0 = a", "a + 0 = b"),
    ("exact missing", "a + 0 = a", "a + 0 = b"),
];

fn texts(tactic: &str, goal: &str) -> [String; 4] {
    [
        format!("theorem bad (a b : Nat) : {goal} := by {tactic}\n"),
        format!(
            "theorem ok (a b : Nat) : a + b = b + a := by grind\n\ntheorem bad (a b : Nat) : {goal} := by\n  have : a = a := rfl\n  {tactic}\n"
        ),
        format!("module\n\npublic theorem bad (a b : Nat) : {goal} := by {tactic}\n"),
        format!("theorem ok (a : Nat) : a = a := sorry\n\nexample (a b : Nat) : {goal} := by {tactic}\n"),
    ]
}

/// The places of the errors as Lean prints them, and what it says there.
fn errors(project: &Project, file: &str) -> Vec<(String, String)> {
    let (_, text) = project.run("lake", &["env", "lean", file]);
    // Some have a name, as in `error(lean.unknownIdentifier): `.
    let error = |line: &str| {
        let (place, rest) = line.split_once(": error")?;
        Some((place.to_owned(), rest.split_once(": ")?.1.to_owned()))
    };
    text.lines().filter_map(error).collect()
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn failing_proofs_are_never_accepted() {
    let project =
        Project::new("failing", &format!("defaultTargets = [\"P\"]\n{}", library("P", "globs = [\"P.+\"]\n")));
    let name = |tactic: usize, form: usize| format!("P/T{tactic}F{form}.lean");
    // Wrong at once, after the same proof was right and recorded, and a second time.
    for is_wrong in [true, false, true, true] {
        for (number, (tactic, right, wrong)) in TACTICS.iter().enumerate() {
            for (form, text) in texts(tactic, if is_wrong { wrong } else { right }).iter().enumerate() {
                project.write(&name(number, form), text);
            }
        }
        for (number, (tactic, ..)) in TACTICS.iter().enumerate() {
            for form in 0..4 {
                let file = name(number, form);
                let expected = errors(&project, &file);
                assert!(!is_wrong || !expected.is_empty(), "{file}");
                for command in ["build", "check"] {
                    let (code, text) = project.run(env!("CARGO_BIN_EXE_loial"), &[command, &file]);
                    assert_eq!(code, i32::from(!expected.is_empty()), "{command} {file}, {tactic}");
                    for (place, message) in &expected {
                        assert!(text.contains(place) && text.contains(message), "{command} {file}: {message}");
                    }
                }
            }
        }
        let (code, _) = project.run(env!("CARGO_BIN_EXE_loial"), &["build"]);
        assert_eq!(code, 1);
        assert!(!project.lake(&["build", "--no-build"]));
    }
}

/// A `sorry` that isn't in the text looks like the rest of an error that got lost. Both commands have to look again without
/// earlier proofs, and then name it.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_hidden_sorry_is_looked_at_again() {
    let project = Project::new("hidden", &format!("defaultTargets = [\"P\"]\n{}", library("P", "globs = [\"P.+\"]\n")));
    project.write("P/A.lean", "macro \"hidden\" : tactic => `(tactic| sorry)\n");
    for name in ["one", "two"] {
        project.write("P/B.lean", &format!("import P.A\ntheorem {name} : 1 = 2 := by hidden\n"));
        let again = "so everything is checked without earlier proofs";
        project.expect("check P/B.lean", 0, &["`sorry` in a command that doesn't have it", again, name]);
        project.expect("check --strict P/B.lean", 1, &[name]);
        project.expect("build P/B.lean", 0, &["1 files were checked by lean", name]);
        project.expect("build --strict P/B.lean", 1, &[name]);
    }
    project.write("P/B.lean", "theorem one : 1 = 1 := by\n  stop\n  rfl\n");
    let (_, text) = project.run(env!("CARGO_BIN_EXE_loial"), &["check", "P/B.lean"]);
    assert!(!text.contains("without earlier proofs"));
}
