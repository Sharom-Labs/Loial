//! Proofs that fail, for a user of `build` and `check`: neither may accept them, and both have to show Lean's error, also when
//! the same proof was right before, and when nothing has changed since.
//!
//! This needs a built worker, and `lean` and `lake` on the path: `cargo test --test failing -- --ignored`.

mod common;

use common::project::{Project, library};
use loial::recordings::RecordingFile;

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

/// Proofs whose last step needs `h`, after a `simp` that has to go through a long statement.
const COSTLY: [&str; 6] = [
    "simpa using h",
    "simp\n  exact h",
    "simp_all",
    "constructor\n  · simp\n  · simpa using h",
    // The first way fails when it has done all of the work.
    "first\n  | simpa using a\n  | simpa using h",
    "first\n  | (simp; exact a)\n  | (simp; exact h)",
];

fn costly(proof: &str, limit: usize) -> String {
    let parts: Vec<String> = (1..=250).map(|n| format!("f {n} (a + {n} + 0) = f {n} (a + {n})")).collect();
    format!(
        "set_option maxRecDepth 20000 in\nset_option maxHeartbeats {limit} in\ntheorem costly (f : Nat → Nat → Nat) (a : Nat) (h : f 0 a = 1) :\n    \
         ({}) ∧ f 0 (a + 0) = 1 := by\n  {proof}\n",
        parts.join(" ∧\n    ")
    )
}

/// What Loial does besides the proof must not count for `maxHeartbeats`: with a limit that is just enough for Lean, it is enough.
#[test]
#[ignore = "needs Lean and a built worker"]
fn limits_are_those_of_the_proof() {
    let project = Project::new("limits", &format!("defaultTargets = [\"P\"]\n{}", library("P", "globs = [\"P.+\"]\n")));
    let (mut failed, mut changed) = (Vec::new(), 0);
    for (number, proof) in COSTLY.iter().enumerate() {
        let accepts = |limit: usize| {
            project.write("P/Limit.lean", &costly(proof, limit));
            project.run("lake", &["env", "lean", "P/Limit.lean"]).0 == 0
        };
        let (mut too_low, mut enough) = (1, 100_000);
        assert!(!accepts(too_low) && accepts(enough), "{proof}");
        while enough - too_low > 1 + enough / 50 {
            let middle = usize::midpoint(too_low, enough);
            *(if accepts(middle) { &mut enough } else { &mut too_low }) = middle;
        }
        // Other runs can need a little more, as other things are in the caches.
        let limit = enough + enough / 20 + 1;
        for mode in ["proofs", "searches"] {
            let module = format!("Costly{number}{mode}");
            let file = format!("P/{module}.lean");
            let mut expect = |step: &str, command: &str, more: &str| {
                project.write(&file, &format!("{}{more}", costly(proof, limit)));
                let mut arguments: Vec<&str> = command.split(' ').collect();
                arguments.push(&file);
                let (code, text) = project.run(env!("CARGO_BIN_EXE_loial"), &arguments);
                if code != 0 || text.contains("checked by lean") {
                    let error = text.lines().find(|line| line.contains("error")).unwrap_or_default();
                    failed.push(format!("{mode}, {limit}, {step}: {proof:?}: {code} {error}"));
                }
            };
            let build = format!("build --recordings {mode}");
            expect("first build", &build, "");
            expect("replay", &build, "\ntheorem one : 1 = 1 := rfl\n");
            if mode == "searches" {
                let path = project.0.join(format!(".lake/build/loial/recordings/P/{module}.cbor"));
                // Without one, no replacement was faster, and the proof was found too fast to be worth it.
                let Ok(mut recorded) = RecordingFile::read(&path) else { continue };
                changed += 1;
                // Costs as much as the search, and then leaves another goal.
                for recording in &mut recorded.recordings {
                    let effects = recording.text.lines().next().unwrap().to_owned();
                    recording.text = format!("{effects}\n(simp; have := a)");
                }
                recorded.write(&path).unwrap();
                expect("replay that doesn't fit", &build, "\ntheorem two : 2 = 2 := rfl\n");
            }
            expect("check", "check", "");
            expect("check with the earlier proof", "check", "\ntheorem three : 3 = 3 := rfl\n");
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(changed > 0);
}

/// Commands with a limit of `LIMIT` steps. The number of lists of commands that macros put around them is different.
fn at_a_recursion_limit() -> Vec<(&'static str, String)> {
    let deep = format!("{}0{}", "(Nat.succ ".repeat(30), ")".repeat(30));
    let limit = "set_option maxRecDepth LIMIT in\n";
    let by_tactics = "theorem t : (List.range 12).length = 12 := by\n  exact rfl\n";
    vec![
        ("theorem", format!("{limit}{by_tactics}")),
        ("def", format!("{limit}def t : Nat := {deep}\n")),
        ("instance", format!("{limit}instance t : Inhabited Nat := ⟨{deep}⟩\n")),
        ("inductive", format!("{limit}structure S where\n  x : Fin {deep}\n")),
        ("eval", format!("{limit}#eval {deep}\n")),
        ("mutual", format!("{limit}mutual\ndef t : Nat := {deep}\ndef u : Nat := {deep}\nend\n")),
        ("no-macro", format!("set_option maxRecDepth LIMIT\ndef t : Nat := {deep}\n")),
        ("three", format!("open Nat in\n{limit}set_option autoImplicit false in\n{by_tactics}")),
        ("inside", format!("#guard_msgs in\n{limit}def t : Nat := {deep}\n")),
        ("outside", format!("{limit}#guard_msgs in\ndef t : Nat := {deep}\n")),
        ("module", format!("module\n{limit}def t : Nat := {deep}\n")),
        ("module-theorem", format!("module\n{limit}{by_tactics}")),
        (
            "own-macro",
            format!("macro \"two \" n:term : command => `(def s := 1\ndef t : Nat := $n)\n{limit}two {deep}\n"),
        ),
    ]
}

/// A command that needs as many steps as `maxRecDepth` allows is accepted, and with one step less it is rejected.
#[test]
#[ignore = "needs Lean and a built worker"]
fn the_recursion_limit_is_that_of_lean() {
    let project = Project::new("depth", &format!("defaultTargets = [\"P\"]\n{}", library("P", "globs = [\"P.+\"]\n")));
    let mut failed = Vec::new();
    for (name, text) in at_a_recursion_limit() {
        let write = |limit: usize| project.write("P/Depth.lean", &text.replace("LIMIT", &limit.to_string()));
        let accepts = |limit: usize| {
            write(limit);
            project.run("lake", &["env", "lean", "P/Depth.lean"]).0 == 0
        };
        let (mut too_low, mut enough) = (12, 200);
        assert!(!accepts(too_low) && accepts(enough), "{name}");
        while enough - too_low > 1 {
            let middle = usize::midpoint(too_low, enough);
            *(if accepts(middle) { &mut enough } else { &mut too_low }) = middle;
        }
        // The last one finds an earlier version with the same proof.
        for limit in [too_low - 1, too_low, enough, enough + 1, too_low] {
            write(limit);
            for command in ["check", "check --fresh", "build", "build --fresh"] {
                let mut arguments: Vec<&str> = command.split(' ').collect();
                arguments.push("P/Depth.lean");
                let (code, _) = project.run(env!("CARGO_BIN_EXE_loial"), &arguments);
                if code != i32::from(limit < enough) {
                    failed.push(format!("{name}: {command} with {limit}, and Lean needs {enough}: {code}"));
                }
            }
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}
