//! Recordings of a build in files that `loial check` sees for the first time. Lake builds the same texts in another folder.

use crate::changes::Lake::{Agrees, RejectsText};
use crate::changes::Twins;

const LIBRARY: &str = "name = \"p\"\ndefaultTargets = [\"P\"]\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n";

const DEFINED: &str = "module\n\n@[expose] public section\n\ndef width : Nat := 80\n\ndef other : Nat := 1\n";

const HEAD: &str = "module\n\npublic import P.Defined\n\npublic section\n\n";

const PROOFS: [&str; 4] = [
    "theorem size : width = 80 := by\n  decide\n\n",
    "theorem adds (a b : Nat) (h : a < b) : a + 1 ≤ b := by\n  omega\n\n",
    "theorem both (a : Nat) : a + 0 = a ∧ 2 < 5 :=\n  ⟨by simp, by decide⟩\n\n",
    "private theorem hidden : other < width := by\n  decide\n\n",
];

/// A project in which the proofs were built in the file `Old`, which is gone now.
fn split(name: &str) -> Twins {
    let twins = Twins::new(
        name,
        &[("lakefile.toml", LIBRARY), ("Defined", DEFINED), ("Old", &(HEAD.to_string() + &PROOFS.concat()))],
    );
    twins.record();
    twins.folders.iter().for_each(|folder| std::fs::remove_file(folder.join("P/Old.lean")).unwrap());
    // Its recordings stay until the next build, and so do its compiled files.
    twins
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn a_split_file_replays_what_was_built() {
    let twins = split("split");
    let new = format!(
        "module\n\npublic import P.Defined\nimport Init.Data.List.Basic\n\npublic section\n\n{}{}",
        PROOFS[1], PROOFS[2]
    );
    twins.edit(&[("New", &new), ("Rest", &format!("{HEAD}{}{}", PROOFS[0], PROOFS[3]))]);
    let output = twins.expect("New", &[], 0, Agrees);
    assert!(
        output.contains("2 proofs from earlier versions") && output.contains("(--fresh runs them): adds, both"),
        "{output}"
    );
    // The same answer comes from memory.
    assert!(twins.expect("New", &[], 0, Agrees).contains("2 proofs from earlier versions"));
    let output = twins.expect("Rest", &["--full"], 0, Agrees);
    assert!(output.contains("(--fresh runs them): size, hidden"), "{output}");
    // Only the changed proof runs, and it isn't among the others anymore.
    twins.edit(&[("New", &new.replace("omega", "exact h"))]);
    let output = twins.expect("New", &[], 0, Agrees);
    assert!(output.contains("1 proof from earlier versions") && output.contains("them): both"), "{output}");
    twins.edit(&[("New", &new.replace("omega", "exact h.le"))]);
    let output = twins.expect("New", &[], 1, Agrees);
    assert!(output.contains("in adds"), "{output}");
    // Another import, so that nothing of the file can be kept.
    twins.edit(&[("New", &new.replace("List.Basic", "Array.Basic"))]);
    let output = twins.expect("New", &[], 0, Agrees);
    assert!(output.contains("2 proofs from earlier versions"), "{output}");
    let output = twins.expect("New", &["--fresh"], 0, Agrees);
    assert!(!output.contains("earlier versions"), "{output}");
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn replays_of_wrong_texts_are_rejected() {
    let twins = split("wrong");
    let own = |width: &str| HEAD.replace("public import P.Defined\n\n", "") + width;
    let two = PROOFS[2].replace("2 < 5", "7 < 5");
    let cases = [
        // The name means something else, and this can only be seen in its value.
        ("Value", own("def width : Nat := 100\n\n") + PROOFS[0]),
        ("Statement", format!("{HEAD}{}", PROOFS[1].replace("a + 1 ≤ b", "a + 2 ≤ b"))),
        // One block of the theorem is replayed, and the other one is wrong.
        ("Half", format!("{HEAD}{two}")),
        ("Macro", format!("{HEAD}macro_rules | `(tactic| omega) => `(tactic| skip)\n\n{}", PROOFS[1])),
        ("Hypothesis", format!("{HEAD}{}", PROOFS[1].replace("a < b)", "a < b + 1)"))),
        ("Twice", format!("{HEAD}{}{}", PROOFS[1], PROOFS[1])),
        // The others are replayed, and the answer is about the wrong one.
        ("Another", format!("{HEAD}{}theorem wrong : width = 3 := by\n  decide\n\n{}", PROOFS[1], PROOFS[2])),
    ];
    for (name, text) in cases {
        twins.edit(&[(name, &text)]);
        let output = twins.expect(name, &[], 1, Agrees);
        if ["Value", "Half"].contains(&name) {
            // The recording fits what the worker compares, so that only the error after it shows what is wrong.
            let log = std::fs::read_to_string(twins.folders[0].join(".lake/build/loial/checks.jsonl")).unwrap();
            assert!(log.lines().last().unwrap().contains("\"replayed\":1"), "{name}\n{log}");
        }
        assert_eq!(output.contains("in wrong"), name == "Another", "{output}");
        twins.expect(name, &[], 1, Agrees);
        twins.expect(name, &["--fresh"], 1, Agrees);
    }
}

/// The proof is right, and the kernel has checked it, but its text wouldn't find it anymore. The answer says that it wasn't run.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_replayed_text_that_would_fail_is_named() {
    let twins = split("text");
    // The value of a definition that only the goal names isn't a part of the fingerprint. The statement stays true.
    let old =
        "theorem either : width = 90 ∨ 1 = 1 := by\n  fail_if_success exact Or.inl (by decide)\n  exact Or.inr rfl\n";
    twins.edit(&[("Old", &format!("{HEAD}{old}"))]);
    twins.record();
    twins.folders.iter().for_each(|folder| std::fs::remove_file(folder.join("P/Old.lean")).unwrap());
    let new = format!("module\n\n@[expose] public section\n\ndef width : Nat := 90\n\n{old}");
    twins.edit(&[("New", &new)]);
    let output = twins.expect("New", &[], 0, RejectsText);
    assert!(output.contains("(--fresh runs them): either"), "{output}");
    twins.expect("New", &["--fresh"], 1, Agrees);
}
