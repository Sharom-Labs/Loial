//! What a build has replayed says nothing about the text, so `loial check` must not take it for an answer. Lake builds the same texts in
//! another folder.

use crate::changes::Lake::Agrees;
use crate::changes::Twins;

const LIBRARY: &str = "name = \"p\"\ndefaultTargets = [\"P\"]\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n";

const ABOVE: &str = "theorem above (n : Nat) : n = n := rfl\n";

/// The last text stops working with this change, but its proof stays right.
const CASES: [(&str, &str, &str, &str); 2] = [
    (
        "simp",
        "def g (n : Nat) := n - n\n@[simp] theorem s : g 0 = 0 := by simp [g]\ntheorem t : g 0 = 0 := by simp\n",
        "@[simp] theorem",
        "theorem",
    ),
    (
        "instance",
        "class C (n : Nat) : Prop where\n  h : n = n\ninstance s : C 3 := ⟨rfl⟩\n\
         theorem t : C 3 ∧ C 3 := by exact ⟨inferInstance, inferInstance⟩\n",
        "instance s",
        "theorem s",
    ),
];

const ANEW: &str = "built with replayed proofs, so checked anew";

/// Builds with Loial, and says how many proofs were replayed.
fn build(twins: &Twins) -> u64 {
    let (code, output) = twins.run(&["build", "--json", "-j", "2"]);
    assert_eq!(code, 0, "{output}");
    let start = output.find('{').unwrap();
    let answer: serde_json::Value =
        serde_json::Deserializer::from_str(&output[start..]).into_iter().next().unwrap().unwrap();
    answer["replayed"].as_u64().unwrap()
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn recordings_are_not_used() {
    for (name, text, before, after) in CASES {
        for (is_known, lake_fails) in [(true, true), (false, true), (true, false), (false, false)] {
            let good = format!("import P.A\n{text}");
            let folder = format!("recorded-{name}-{is_known}-{lake_fails}");
            let twins = Twins::new(&folder, &[("lakefile.toml", LIBRARY), ("A", ABOVE), ("B", &good)]);
            build(&twins);
            if is_known {
                twins.expect("B", &[], 0, Agrees);
            }
            twins.edit(&[("B", &good.replace(before, after))]);
            // It deletes the compiled file, so that there are only recordings.
            assert!(!lake_fails || !twins.lake(&twins.folders[0], "P.B"));
            let rejected = |options: &[&str]| {
                let output = twins.expect("B", options, 1, Agrees);
                assert!(output.contains("error in t"), "{folder} {options:?}: {output}");
            };
            (0..2).for_each(|_| rejected(&[]));
            // With another import, nothing of the file can be kept.
            twins.edit(&[("A", &ABOVE.replace("rfl", "by simp"))]);
            (0..2).for_each(|_| rejected(&[]));
            rejected(&["--fresh"]);
            twins.edit(&[("A", &ABOVE.replace("rfl", "by exact rfl"))]);
            rejected(&[]);
            twins.edit(&[("B", &good)]);
            twins.expect("B", &[], 0, Agrees);
        }
    }
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn a_build_with_replays_is_no_answer() {
    for (name, text, before, after) in CASES {
        for (is_known, import) in [(true, "import P.A\n"), (false, "import P.A\n"), (true, ""), (false, "")] {
            let good = format!("{import}{text}");
            let twins = Twins::new(
                &format!("replayed-{name}-{is_known}-{}", import.len()),
                &[("lakefile.toml", LIBRARY), ("A", ABOVE), ("B", &good)],
            );
            build(&twins);
            if is_known {
                twins.expect("B", &[], 0, Agrees);
            }
            let wrong = good.replace(before, after);
            twins.edit(&[("B", &wrong)]);
            assert!(build(&twins) > 0, "{name} is no case");
            let output = twins.expect("B", &[], 1, Agrees);
            // The good version is still in memory, and its proofs count. Without a server, each worktree has a process of its own.
            assert_eq!(output.contains(ANEW), !is_known, "{output}");
            twins.expect("B", &[], 1, Agrees);
            twins.edit(&[("B", &format!("{wrong}-- more\n"))]);
            twins.expect("B", &[], 1, Agrees);
        }
    }
}

/// The checked file is right itself, but what imports it was only replayed.
#[test]
#[ignore = "needs Lean and a built worker"]
fn importers_with_replays_are_checked() {
    let a = "def g (n : Nat) := n - n\n@[simp] theorem s : g 0 = 0 := by simp [g]\n";
    let b = "import P.A\ntheorem t : g 0 = 0 := by simp\n";
    let twins = Twins::new("importers", &[("lakefile.toml", LIBRARY), ("A", a), ("B", b)]);
    build(&twins);
    twins.edit(&[("A", &a.replace("@[simp] ", ""))]);
    assert!(build(&twins) > 0);
    twins.expect("A", &[], 0, Agrees);
    let (code, output) = twins.check(&["--importers", "P/A.lean"]);
    assert!(code == 1 && output.contains("P.B"), "{output}");
    assert!(!twins.lake(&twins.folders[1], "P.B"));
}

/// After one full check, proofs are reused as always. The same goes for what Lake has built itself, and not for what nobody
/// knows anything of.
#[test]
#[ignore = "needs Lean and a built worker"]
fn proofs_are_reused_after_one_full_check() {
    let twins = Twins::new("full", &[("lakefile.toml", LIBRARY), ("A", ABOVE), ("B", CASES[0].1)]);
    let edit = |number: usize| {
        twins.edit(&[("B", &CASES[0].1.replace("n - n", &format!("n - n + {number} - {number}")))]);
    };
    let is_reused = || {
        let output = twins.expect("B", &[], 0, Agrees);
        let is_anew = output.contains(ANEW);
        assert!(!(is_anew && output.contains("from earlier versions")), "{output}");
        !is_anew
    };
    let stop = || twins.run(&["stop"]);
    build(&twins);
    // Nothing was replayed.
    assert!(is_reused());
    stop();
    let text = format!("theorem first : 1 = 1 := rfl\n{}", CASES[0].1);
    twins.edit(&[("B", &text)]);
    assert!(build(&twins) > 0);
    assert!(!is_reused());
    twins.edit(&[("B", &text.replace("n - n", "n - n + 0"))]);
    assert!(is_reused());
    // Lake builds it again, and then every text has run.
    twins.edit(&[("B", &format!("{text}-- more\n"))]);
    assert!(twins.lake(&twins.folders[0], "P"));
    stop();
    assert!(is_reused());
    // From Lake's artifact cache, it can be anybody's.
    let record = twins.folders[0].join(".lake/build/lib/lean/P/B.trace");
    let with_cache = |mut command: std::process::Command| {
        command.env("LAKE_ARTIFACT_CACHE", "true").env("LAKE_CACHE_DIR", twins.folders[0].join(".lake/artifacts"));
        crate::read(command.output().unwrap())
    };
    for is_cached in [false, true] {
        let _ = std::fs::remove_dir_all(twins.folders[0].join(".lake/build"));
        let mut lake = std::process::Command::new("lake");
        lake.args(["build", "P"]).current_dir(&twins.folders[0]);
        assert_eq!(with_cache(lake).0, 0);
        assert_eq!(std::fs::read_to_string(&record).unwrap().contains("\"synthetic\": true"), is_cached);
        stop();
        let (code, output) = with_cache(twins.command(&["check", "P/B.lean"]));
        assert!(code == 0 && output.contains(ANEW) == is_cached, "{output}");
        assert_eq!(output.contains("from earlier versions"), !is_cached, "{output}");
    }
    stop();
    // Without the notes, nobody knows how it was built.
    edit(1);
    let (code, output) = twins.run(&["build", "--fresh", "-j", "2"]);
    assert_eq!(code, 0, "{output}");
    stop();
    assert!(is_reused());
    for name in ["files.json", "files.new.jsonl"] {
        let _ = std::fs::remove_file(twins.folders[0].join(".lake/build/loial").join(name));
    }
    stop();
    assert!(!is_reused());
}

/// A proof that has moved to a new file runs there.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_new_file_runs_all_its_texts() {
    let old =
        "theorem either : width = 90 ∨ 1 = 1 := by\n  fail_if_success exact Or.inl (by decide)\n  exact Or.inr rfl\n";
    let defined = |width: usize| format!("def width : Nat := {width}\n");
    let twins = Twins::new("new", &[("lakefile.toml", LIBRARY), ("Old", &(defined(80) + old))]);
    build(&twins);
    twins.folders.iter().for_each(|folder| std::fs::remove_file(folder.join("P/Old.lean")).unwrap());
    twins.edit(&[("New", &(defined(90) + old))]);
    twins.expect("New", &[], 1, Agrees);
    twins.edit(&[("New", &(defined(80) + old))]);
    let output = twins.expect("New", &[], 0, Agrees);
    assert!(!output.contains("earlier versions"), "{output}");
}
