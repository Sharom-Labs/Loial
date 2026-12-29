//! The kernel isn't asked twice about a proof that it has accepted, if it would see nothing new. Most tests change one thing
//! that it could notice, in a way that Loial's other comparisons don't see: neither the text of the theorem changes, nor
//! what its text or its proof name.

use crate::changes::{
    Lake::{Accepts, Agrees},
    Twins,
};
use crate::common::settings::{has_server, usual_settings};
use serde_json::{Value, json};

/// `either` elaborates one of two commands, depending on the proof of `switch`. Above a theorem whose proof is reused, only
/// texts of proofs can change, so this is how everything else can become different.
const TOOLS: &str = "import Lean.Elab.Command
import Lean.Elab.Tactic.Basic
open Lean Elab

elab \"either \" first:command \" or_else \" second:command \" end_either\" : command => do
  let some (.thmInfo switch) := (← getEnv).find? `switch | throwError \"there is no switch\"
  Command.elabCommand (if switch.value.isAppOf ``id then second else first)

/-- A proof that only the kernel rejects. -/
elab \"forge\" : tactic => do
  (← Tactic.getMainGoal).assign (mkConst ``True.intro)
  Tactic.setGoals []

elab \"wait_for_a_stop\" : tactic => do
  repeat
    Core.checkInterrupted
    IO.sleep 10
";

const GOAL: &str = "def near : Nat := deep\n\ntheorem goal : near = 5 := by decide +kernel";

/// `edit` changes the proof at the top, so that everything below runs again.
fn text(edit: usize, is_second: bool, rest: &str) -> String {
    let switch = if is_second { "id trivial" } else { "trivial" };
    format!(
        "import P.Tools\n\ntheorem top : True := (fun _ : Nat => trivial) {edit}\n\ntheorem switch : True := {switch}\n\n\
         {rest}\n\ntheorem other : 1 + 1 = 2 := by decide\n"
    )
}

fn answer(twins: &Twins, file: &str, options: &[&str]) -> Value {
    let path = format!("P/{file}.lean");
    let (_, output) = twins.check(&[&["--json"], options, &[path.as_str()]].concat());
    let answer: Value = serde_json::from_str(&output).unwrap_or_else(|_| panic!("{output}"));
    answer["files"][0].clone()
}

fn names(answer: &Value, field: &str) -> Vec<String> {
    serde_json::from_value(answer[field].clone()).unwrap()
}

/// The theorems of a file about which the kernel wasn't asked.
fn skipped(twins: &Twins, file: &str) -> Vec<String> {
    let answer = answer(twins, file, &[]);
    assert_eq!(answer["result"], "checked", "{file}: {answer:#}");
    let skipped = names(&answer, "skipped_names");
    assert_eq!(answer["skipped"], skipped.len(), "{answer:#}");
    assert!(skipped.iter().all(|name| names(&answer, "untested_names").contains(name)), "{answer:#}");
    skipped
}

fn has(names: &[String], name: &str) -> bool {
    names.iter().any(|other| other == name)
}

/// Checks a file until the kernel has accepted each reused proof once. The first check runs the texts.
fn settle(twins: &Twins, file: &str, rest: &str) {
    for edit in 0..3 {
        twins.edit(&[(file, &text(edit, false, rest))]);
        let skipped = skipped(twins, file);
        assert_eq!(has(&skipped, "other"), edit == 2, "{file}, edit {edit}: {skipped:?}");
    }
}

fn tools(name: &str) -> Twins {
    Twins::new(name, &[("Tools", TOOLS)])
}

/// What comes out if the switch takes the second command.
enum Then {
    /// Plain Lean rejects it, and so has Loial, with an error in `goal`.
    Rejected,
    /// It is still right, but the kernel has to say so.
    Asked,
}

fn try_each(name: &str, cases: &[(&str, &str, &str, &str, Then)]) {
    let twins = tools(name);
    for (file, first, second, goal, then) in cases {
        let rest = format!("section\n\neither\n{first}\nor_else\n{second}\nend_either\n\n{goal}\n\nend");
        twins.edit(&[(file, &text(0, false, &rest))]);
        if goal.contains("Acc.rec") && !twins.computes_from_proof(file, file) {
            continue;
        }
        settle(&twins, file, &rest);
        assert!(has(&skipped(&twins, file), "goal"), "{file}");
        twins.edit(&[(file, &text(2, true, &rest))]);
        match then {
            Then::Rejected => {
                for _ in 0..2 {
                    assert!(twins.expect(file, &[], 1, Agrees).contains("error in goal"), "{file}");
                }
            }
            Then::Asked => {
                let skipped = skipped(&twins, file);
                assert!(!has(&skipped, "goal") && has(&skipped, "other"), "{file}: {skipped:?}");
                twins.expect(file, &[], 0, Agrees);
            }
        }
        // What was accepted before isn't forgotten, and what was rejected isn't remembered.
        twins.edit(&[(file, &text(4, false, &rest))]);
        twins.expect(file, &[], 0, Agrees);
    }
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn everything_that_a_proof_rests_on_counts() {
    let accessible = "accessible (n : Nat) : Acc (fun _ _ : Nat => False) n";
    let unfolds =
        "noncomputable def deep : Nat :=\n  Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 5) (accessible 0)";
    let shape = "noncomputable def deep : Nat := Shape.rec (motive := fun _ => Nat) 5 6 Shape.round";
    use Then::{Asked, Rejected};
    try_each(
        "rests",
        &[
            ("Value", "def deep : Nat := 5", "def deep : Nat := 6", GOAL, Rejected),
            ("Kind", "def deep : Nat := 5", "opaque deep : Nat := 5", GOAL, Rejected),
            ("Hint", "def deep : Nat := 5", "abbrev deep : Nat := 5", GOAL, Asked),
            (
                "Constructors",
                "inductive Shape where | round | flat",
                "inductive Shape where | flat | round",
                &format!("{shape}\n\n{}", GOAL.replace("def near", "noncomputable def near")),
                Rejected,
            ),
            (
                "Field",
                "structure Box where\n  size : Nat := 5",
                "structure Box where\n  size : Nat := 6",
                &format!("def deep : Nat := ({{}} : Box).size\n\n{GOAL}"),
                Rejected,
            ),
            (
                "Proof",
                &format!("theorem {accessible} :=\n  ⟨_, fun _ h => h.elim⟩"),
                &format!("theorem {accessible} :=\n  Classical.byContradiction fun h => h ⟨_, fun _ h => h.elim⟩"),
                &format!("{unfolds}\n\n{}", GOAL.replace("def near", "noncomputable def near")),
                Rejected,
            ),
            (
                "Axiom",
                &format!("theorem {accessible} :=\n  ⟨_, fun _ h => h.elim⟩"),
                &format!("axiom {accessible}"),
                &format!("{unfolds}\n\n{}", GOAL.replace("def near", "noncomputable def near")),
                Rejected,
            ),
        ],
    );
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn the_statement_and_the_limits_count() {
    use Then::{Asked, Rejected};
    let goal = "theorem goal : 1 + 1 = 2 := by decide";
    try_each(
        "states",
        &[
            (
                "Statement",
                "variable (n : Nat) (h : n = 5)",
                "variable (n : Nat) (h : n = n)",
                "include h\n\ntheorem goal : n = 5 := h",
                Rejected,
            ),
            (
                "Universe",
                "variable {α : Type u}",
                "variable {α : Type v}",
                "theorem goal (x : α) : x = x := by rfl",
                Asked,
            ),
            ("Depth", "set_option maxRecDepth 600", "set_option maxRecDepth 700", goal, Asked),
            ("Heartbeats", "set_option maxHeartbeats 1000", "set_option maxHeartbeats 1001", goal, Asked),
        ],
    );
}

/// The kernel was switched off, so it has accepted nothing.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_proof_that_the_kernel_did_not_see_has_not_passed() {
    let twins = tools("off");
    let option = |value| format!("set_option debug.skipKernelTC {value}");
    let rest =
        format!("either\n{}\nor_else\n{}\nend_either\n\ntheorem goal : 1 = 2 := by forge", option(true), option(false));
    for edit in 0..3 {
        twins.edit(&[("Off", &text(edit, false, &rest))]);
        // Lean accepts it, but that proves nothing.
        assert!(twins.expect("Off", &[], 1, Accepts).contains("`debug.skipKernelTC` is used"));
        let (code, output) = twins.run(&["check", "P/Off.lean"]);
        assert!(code == 0 && output.contains("accepted P/Off.lean") && output.contains("skipKernelTC"), "{output}");
        let answer = answer(&twins, "Off", &[]);
        assert_eq!(answer["result"], "rejected", "{answer:#}");
        let skipped = names(&answer, "skipped_names");
        assert!(!has(&skipped, "goal") && !has(&skipped, "other"), "{skipped:?}");
    }
    twins.edit(&[("Off", &text(2, true, &rest))]);
    assert!(twins.expect("Off", &[], 1, Agrees).contains("error in goal"));
}

/// A wrong proof that the kernel has rejected stays rejected, however often it is asked for.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_rejected_proof_has_not_passed() {
    let twins = tools("rejected");
    let goal = "theorem goal : 1 = 2 := by forge\n\ntheorem uses : 2 = 1 := goal.symm";
    settle(&twins, "Wrong", "theorem goal : 1 = 1 := by rfl\n\ntheorem uses : 2 = 2 := by rfl");
    for edit in 2..6 {
        twins.edit(&[("Wrong", &text(edit, false, goal))]);
        assert!(twins.expect("Wrong", &[], 1, Agrees).contains("error in goal"));
    }
    // An error elsewhere doesn't change what was accepted. The proof of the other theorem is the same as before.
    twins.edit(&[("Wrong", &text(6, false, "theorem goal : 1 = 1 := by rfl\n\ntheorem uses : 2 = 2 := by rfl"))]);
    assert!(has(&skipped(&twins, "Wrong"), "other"));
}

/// Constants of other files are the same only if the files are.
#[test]
#[ignore = "needs Lean and a built worker"]
fn changes_in_imports_ask_the_kernel_again() {
    let accessible = "theorem accessible (n : Nat) : Acc (fun _ _ : Nat => False) n :=";
    let deep =
        "noncomputable def deep : Nat :=\n  Acc.rec (motive := fun _ _ => Nat) (fun _ _ _ => 5) (accessible 0)\n";
    let good = format!("{accessible}\n  ⟨_, fun _ h => h.elim⟩\n\n{deep}");
    let stuck = format!("{accessible}\n  Classical.byContradiction fun h => h ⟨_, fun _ h => h.elim⟩\n\n{deep}");
    // Only the kernel looks at the proof. What the definition says is seen without it, too.
    let value = |value: usize| format!("noncomputable def deep : Nat := {value}\n");
    let changes = [("a proof two files above", good, stuck), ("a definition two files above", value(5), value(6))];
    let theorem = format!("theorem {}", GOAL.split("theorem ").nth(1).unwrap());
    let file = |edit, imports: &str| {
        let text = text(edit, false, &theorem);
        text.replacen("import P.Tools\n", &format!("import P.Tools\n{imports}\n"), 1)
    };
    let near = "import P.Near";
    for (number, (name, good, other)) in changes.iter().enumerate() {
        let twins = tools(&format!("above-{number}"));
        twins.edit(&[
            ("Deep", good),
            ("Near", "import P.Deep\n\nnoncomputable def near : Nat := deep\n"),
            ("Extra", "import P.Near\n"),
            ("Goal", &file(0, near)),
        ]);
        if good.contains("Acc.rec") && !twins.computes_from_proof(name, "Goal") {
            continue;
        }
        let settled = |start: usize| {
            for edit in start..start + 3 {
                twins.edit(&[("Goal", &file(edit, near))]);
                let skipped = skipped(&twins, "Goal");
                assert!(edit < start + 2 || has(&skipped, "goal"), "{name}: {skipped:?}");
            }
        };
        settled(0);
        twins.edit(&[("Deep", other), ("Goal", &file(3, near))]);
        for _ in 0..2 {
            let output = twins.expect("Goal", &[], 1, Agrees);
            assert!(output.contains("error in goal"), "{output}");
        }
        twins.edit(&[("Deep", good), ("Goal", &file(4, near))]);
        assert!(skipped(&twins, "Goal").is_empty());
        settled(5);
        // Another file among the imports, although it changes nothing.
        twins.edit(&[("Goal", &file(9, "import P.Near\nimport P.Extra"))]);
        assert!(skipped(&twins, "Goal").is_empty());
    }
}

/// The project's options and the arguments for Lean.
#[test]
#[ignore = "needs Lean and a built worker"]
fn other_options_of_the_project_ask_the_kernel_again() {
    let twins = tools("options");
    settle(&twins, "Goal", "theorem goal : 1 + 2 = 3 := by decide");
    let lakefile = std::fs::read_to_string(twins.folders[0].join("lakefile.toml")).unwrap();
    twins.edit(&[
        ("lakefile.toml", &format!("{lakefile}leanOptions = {{ maxRecDepth = 700 }}\n")),
        ("Goal", &text(4, false, "theorem goal : 1 + 2 = 3 := by decide")),
    ]);
    assert!(skipped(&twins, "Goal").is_empty());
}

/// Only the process that has asked the kernel knows what it accepted. Nothing on the disk can say so.
#[test]
#[ignore = "needs Lean and a built worker"]
fn another_process_or_project_knows_nothing() {
    let rest = "theorem goal : 1 + 2 = 3 := by decide";
    let twins = tools("process");
    settle(&twins, "Goal", rest);
    let stop = |twins: &Twins| twins.run(&["stop"]);
    let (code, output) = stop(&twins);
    assert_eq!(code, 0, "{output}");
    for edit in 3..6 {
        twins.edit(&[("Goal", &text(edit, false, rest))]);
        assert_eq!(skipped(&twins, "Goal").is_empty(), edit < 5);
    }
    // Everything that Loial and Lake have written for one project, in another one with a wrong proof of the same name.
    let wrong = tools("process-copy");
    let copied =
        std::process::Command::new("cp").arg("-R").arg(twins.folders[0].join(".lake")).arg(&wrong.folders[0]).status();
    assert!(copied.unwrap().success());
    wrong.edit(&[("Goal", &text(5, false, "theorem goal : 1 + 2 = 3 := by forge"))]);
    assert!(wrong.expect("Goal", &[], 1, Agrees).contains("error in goal"));
    wrong.edit(&[("Goal", &text(6, false, rest))]);
    assert!(skipped(&wrong, "Goal").is_empty());
}

/// The kernel has accepted some proofs, but the check has no result, so nothing is noted. A worker that reacts to the stop
/// stays, with what it knew before. One that doesn't is ended, and the next one starts with nothing.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_stopped_check_leaves_nothing_behind() {
    let rest = "theorem goal : 1 + 2 = 3 := by decide";
    for (name, waits, is_new, first_skip) in
        [("stopped", "wait_for_a_stop", false, 3), ("stopped-hard", "sleep 30000", true, 4)]
    {
        let twins = tools(name);
        let slow = format!("{rest}\n\ntheorem slow : True := by\n  {waits}\n  trivial");
        twins.edit(&[("Goal", &text(0, false, rest))]);
        assert!(skipped(&twins, "Goal").is_empty());
        twins.edit(&[("Goal", &text(1, false, &slow))]);
        let (code, output) = twins.check(&["--limit", "3", "P/Goal.lean"]);
        assert!(code == 2 && output.contains("slow"), "{output}");
        for edit in 2..5 {
            twins.edit(&[("Goal", &text(edit, false, rest))]);
            let output = twins.command(&["check", "--json", "-j", "2", "P/Goal.lean"]).output().unwrap();
            let answer: Value = serde_json::from_slice(&output.stdout).unwrap();
            let told = String::from_utf8(output.stderr).unwrap();
            assert_eq!(answer["files"][0]["result"], "checked", "{waits}, edit {edit}: {answer:#}");
            assert_eq!(told.contains("starting a worker"), is_new && edit == 2, "{waits}, edit {edit}: {told}");
            let skipped = names(&answer["files"][0], "skipped_names");
            assert_eq!(has(&skipped, "goal"), edit >= first_skip, "{waits}, edit {edit}: {skipped:?}");
        }
    }
}

/// `--fresh` asks the kernel about everything, and a build takes nothing from checks.
#[test]
#[ignore = "needs Lean and a built worker"]
fn fresh_checks_and_builds_ask_the_kernel() {
    let library = "name = \"p\"\ndefaultTargets = [\"P\"]\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n";
    let twins = Twins::new("fresh", &[("Tools", TOOLS), ("lakefile.toml", library)]);
    let rest = "theorem goal : 1 + 2 = 3 := by decide";
    settle(&twins, "Goal", rest);
    twins.edit(&[("User", "import P.Goal\n\ntheorem user : 1 + 2 = 3 := goal\n")]);
    // What an import left out is also in the answer for the file that imports it.
    assert!(has(&skipped(&twins, "User"), "goal"));
    let output = twins.expect("Goal", &[], 0, Agrees);
    assert!(output.contains("only in an earlier check") || output.contains("not again now"), "{output}");
    for file in ["User", "Goal"] {
        let fresh = answer(&twins, file, &["--fresh"]);
        assert_eq!((&fresh["skipped"], &fresh["untested"]), (&0.into(), &0.into()), "{fresh:#}");
    }
    // Without a server, the worker has now seen the file anew. With one, a fresh check has a process of its own, and the other
    // worker still knows what the kernel has accepted before.
    for edit in 3..5 {
        twins.edit(&[("Goal", &text(edit, false, rest))]);
        assert_eq!(has(&skipped(&twins, "Goal"), "goal"), has_server() || edit == 4);
    }
    let compiled = twins.folders[0].join(".lake/build/lib/lean/P/Goal.olean");
    assert!(!compiled.exists());
    twins.record();
    // Lean has made this file from the text, with the proof where the text has it.
    let bytes = std::fs::read(&compiled).unwrap();
    assert!(!bytes.windows(11).any(|part| part == b"_loialProof"));
    let (code, output) = twins.run(&["build", "-j", "2"]);
    assert!(code == 0, "{output}");
}

/// Another proof of the same statement, and another theorem with the same name, are new to the kernel.
#[test]
#[ignore = "needs Lean and a built worker"]
fn another_proof_has_not_passed() {
    let twins = tools("another");
    let goal = |proof: &str| format!("theorem goal (a b : Nat) : a + b = b + a := {proof}");
    settle(&twins, "Goal", &goal("Nat.add_comm a b"));
    let others = [
        goal("(Nat.add_comm b a).symm"),
        goal("by omega"),
        goal("by omega").replace("a + b = b + a", "a + b + 0 = b + a"),
    ];
    for (number, other) in others.iter().enumerate() {
        for step in 0..3 {
            twins.edit(&[("Goal", &text(3 + 3 * number + step, false, other))]);
            let skipped = skipped(&twins, "Goal");
            assert!(has(&skipped, "goal") == (step == 2) && has(&skipped, "other"), "{other}, {step}: {skipped:?}");
        }
    }
}

/// While a file has errors, proofs can also come from its last version without any. What the kernel has accepted since then
/// can be another theorem with the same name.
#[test]
#[ignore = "needs Lean and a built worker"]
fn an_older_proof_is_not_the_one_that_passed() {
    let twins = tools("older");
    let sum = |proof: &str| format!("theorem goal (a b : Nat) : a + b = b + a := {proof}");
    let levels =
        |levels: &str| format!("theorem goal.{{{levels}}} (α : Type u) (β : Type v) : (α × β) = (α × β) := by rfl");
    let pairs = [
        ("Proof", sum("Nat.add_comm a b"), sum("(Nat.add_comm b a).symm")),
        ("Levels", levels("u, v"), levels("v, u")),
    ];
    for (file, old, new) in pairs {
        let with = |goal: &str, aside: &str| format!("{goal}\n\ntheorem aside : 1 = 1 := {aside}");
        settle(&twins, file, &with(&old, "by rfl"));
        for edit in 3..6 {
            twins.edit(&[(file, &text(edit, false, &with(&new, "missing")))]);
            assert_eq!(answer(&twins, file, &[])["result"], "rejected");
        }
        twins.edit(&[(file, &text(6, false, &with(&old, "by rfl")))]);
        let answer = answer(&twins, file, &[]);
        assert_eq!(answer["result"], "checked", "{answer:#}");
        assert!(has(&names(&answer, "untested_names"), "goal"), "{answer:#}");
        let skipped = names(&answer, "skipped_names");
        assert!(!has(&skipped, "goal") && has(&skipped, "other"), "{file}: {skipped:?}");
    }
}

/// Another worker is another process, also if it has the same content.
#[test]
#[ignore = "needs Lean and a built worker"]
fn another_worker_starts_with_nothing() {
    let twins = tools("worker");
    let rest = "theorem goal : 1 + 2 = 3 := by decide";
    settle(&twins, "Goal", rest);
    twins.expect("Goal", &[], 0, Agrees);
    let copy = twins.settings.with_file_name("other-worker");
    std::fs::copy(crate::worker_path(), &copy).unwrap();
    std::fs::write(&twins.settings, usual_settings(&twins.folders[0], &json!({"worker": {"program": copy}}))).unwrap();
    for edit in 3..6 {
        twins.edit(&[("Goal", &text(edit, false, rest))]);
        let skipped = skipped(&twins, "Goal");
        assert_eq!(skipped.is_empty(), edit < 5, "{skipped:?}");
    }
}

/// Lean can be told to do everything in turn. Then the body of a theorem can do anything to the file, so another one above counts.
#[test]
#[ignore = "needs Lean and a built worker"]
fn without_async_other_bodies_count() {
    let import = "theorem one : 1 ≤ 2 := by decide\n";
    let goal = "import P.A\n\ntheorem top : True := trivial\n\ntheorem goal : 1 ≤ 2 := by exact one\n";
    let twins = Twins::new("in-turn", &[("A", import), ("Goal", goal)]);
    let lakefile = std::fs::read_to_string(twins.folders[0].join("lakefile.toml")).unwrap();
    twins.edit(&[("lakefile.toml", &format!("{lakefile}leanOptions = {{ Elab.async = false }}\n"))]);
    twins.build("P");
    let is_reused = || {
        let answer = answer(&twins, "Goal", &[]);
        assert_eq!(answer["result"], "checked", "{answer:#}");
        has(&names(&answer, "untested_names"), "goal")
    };
    assert!(is_reused());
    twins.edit(&[("A", &import.replace("decide", "omega"))]);
    assert!(is_reused());
    twins.expect("Goal", &[], 0, Agrees);
    twins.edit(&[("Goal", &goal.replace("trivial", "by trivial"))]);
    assert!(!is_reused());
    twins.expect("Goal", &[], 0, Agrees);
}

/// The kernel knows constants such as `Nat.add` by their names. A file without `Init` can define them.
#[test]
#[ignore = "needs Lean and a built worker"]
fn files_without_init_always_ask_the_kernel() {
    let twins = tools("prelude");
    for edit in 0..3 {
        let text = format!(
            "prelude\nimport Init.Core\n\ntheorem top : True := (fun _ : Nat => trivial) {edit}\n\n\
             theorem goal : 1 + 1 = 2 := by rfl\n"
        );
        twins.edit(&[("Goal", &text)]);
        let answer = answer(&twins, "Goal", &[]);
        assert_eq!((&answer["result"], &answer["skipped"]), (&"checked".into(), &0.into()), "{answer:#}");
        assert_eq!(answer["untested"], u64::from(edit > 0), "{answer:#}");
    }
}

/// While its command runs, a reused proof is in a theorem of its own. Nothing may show that afterwards.
#[test]
#[ignore = "needs Lean and a built worker"]
fn code_that_looks_at_proofs_sees_the_same() {
    let twins = tools("same");
    // The switch is a theorem with a reused proof, and `either` looks at it. So do these.
    let rest = "theorem goal (n : Nat) : n + 0 = n := Nat.add_zero n\n\n\
                either def deep : Nat := 5 or_else def deep : Nat := 6 end_either\n\ndef near : Nat := deep\n\n\
                theorem five : near = 5 := by decide\n\n\
                open Lean in\nrun_cmd do\n  let env ← getEnv\n  \
                let some (.thmInfo goal) := env.find? `goal | throwError \"there is no goal\"\n  \
                unless goal.value == .lam `n (mkConst ``Nat) (mkApp (mkConst ``Nat.add_zero) (.bvar 0)) .default do throwError \"it says {goal.value}\"\n  \
                let some (.thmInfo goal) := env.toKernelEnv.find? `goal | throwError \"the kernel has no goal\"\n  \
                unless goal.value == .lam `n (mkConst ``Nat) (mkApp (mkConst ``Nat.add_zero) (.bvar 0)) .default do throwError \"it says {goal.value}\"\n  \
                for name in env.toKernelEnv.constants.map₂.toList.map (·.1) do\n    \
                if (name.toString.splitOn \"loial\").length > 1 then throwError \"{name} is left\"\n\n\
                theorem goal._loialProof : True := trivial";
    settle(&twins, "Same", rest);
    twins.expect("Same", &[], 0, Agrees);
    // With attributes, the usual way is taken.
    let marked =
        "@[simp] theorem goal (n : Nat) : n - 0 = n := by rfl\n\ntheorem uses (n : Nat) : n - 0 = n := by dsimp";
    settle(&twins, "Marked", marked);
    let skipped = skipped(&twins, "Marked");
    assert!(!has(&skipped, "goal") && has(&skipped, "uses"), "{skipped:?}");
    twins.expect("Marked", &[], 0, Agrees);
}
