//! Changes after which the text of a proof can stop working, although its statement and the finished proof stay right. A check
//! must not use the earlier proof then. Lake, which starts from nothing in another folder, says what is right.

use crate::changes::Twins;
use serde_json::Value;
use std::process::Command;

type Files<'a> = &'a [(&'a str, &'a str)];

const DEEP: &str = "import P.A\ntheorem t : (List.range 100).foldl (· + ·) 0 = 4950 := by decide\n";
const INDUCTION: &str = "@[elab_as_elim] theorem ind {P : Nat → Prop} (n : Nat) (h : ∀ n, P n) : P n := h n\n";
const INDUCTION_WITHOUT_ATTRIBUTE: &str = "theorem ind {P : Nat → Prop} (n : Nat) (h : ∀ n, P n) : P n := h n\n";

/// The kernel computes `g` by looking into the proof of `other`, and from there into that of `helper`.
const HELPER: &str = "theorem helper (n : Nat) : Acc (· < ·) n := Nat.lt_wfRel.wf.apply n\n";
const STUCK_HELPER: &str = "theorem helper (n : Nat) : Acc (· < ·) n := Classical.choice ⟨Nat.lt_wfRel.wf.apply n⟩\n";
macro_rules! recursion {
    () => {
        "theorem other (n : Nat) : Acc (· < ·) n := helper n\n\
    noncomputable def g (n : Nat) : Nat := Acc.rec (motive := fun _ _ => Nat) (fun x _ ih => match x, ih with\n  \
    | 0, _ => 0\n  | k + 1, ih => ih k (Nat.lt_succ_self k) + 1) (other n)\n"
    };
}
macro_rules! computed {
    () => {
        "theorem t : g 2 = 2 := by decide +kernel\n"
    };
}

/// The name, the files, and what changes. B is the file that is checked, and its text stays the same.
const IMPORTS: &[(&str, Files, Files)] = &[
    (
        "implicit",
        &[
            ("A", "theorem foo (n : Nat) : n + 0 = n := rfl\n"),
            ("B", "import P.A\ntheorem t (k : Nat) : k + 0 = k := foo k\n"),
        ],
        &[("A", "theorem foo {n : Nat} : n + 0 = n := rfl\n")],
    ),
    (
        "macro",
        &[
            ("A", "macro \"mytac\" : tactic => `(tactic| rfl)\n"),
            ("B", "import P.A\ntheorem t (k : Nat) : k + 0 = k := by mytac\n"),
        ],
        &[("A", "macro \"mytac\" : tactic => `(tactic| assumption)\n")],
    ),
    (
        "rules",
        &[
            ("A", "syntax \"myterm\" : term\nmacro_rules | `(myterm) => `(rfl)\n"),
            ("B", "import P.A\ntheorem t (k : Nat) : k + 0 = k := myterm\n"),
        ],
        &[(
            "A",
            "syntax \"myterm\" : term\nmacro_rules | `(myterm) => `(rfl)\nmacro_rules | `(myterm) => `(Nat.zero_le 0)\n",
        )],
    ),
    (
        "precedence",
        &[
            ("A", "def add (a b : Nat) := a + b\ninfixl:65 \" +++ \" => add\n"),
            ("B", "import P.A\ntheorem t : ∃ n, n = 7 := ⟨1 +++ 2 * 3, rfl⟩\n"),
        ],
        &[("A", "def add (a b : Nat) := a + b\ninfixl:75 \" +++ \" => add\n")],
    ),
    (
        "simp-gone",
        &[
            ("A", "def g (n : Nat) := n\n@[simp] theorem foo (n : Nat) : g n = n := rfl\n"),
            ("B", "import P.A\ntheorem t (k : Nat) : g k = k := by simp\n"),
        ],
        &[("A", "def g (n : Nat) := n\ntheorem foo (n : Nat) : g n = n := rfl\n")],
    ),
    (
        "simp-new",
        &[
            ("A", "def g (n : Nat) := n\ndef h (n : Nat) := n\ntheorem foo (n : Nat) : g n = h n := rfl\n"),
            ("B", "import P.A\ntheorem t (k : Nat) (p : g k = 3) : g k + 0 = 3 := by\n  simp\n  rw [p]\n"),
        ],
        &[("A", "def g (n : Nat) := n\ndef h (n : Nat) := n\n@[simp] theorem foo (n : Nat) : g n = h n := rfl\n")],
    ),
    (
        "instance",
        &[
            ("A", "class D (α : Type) where v : Nat\ninstance one : D Nat := ⟨1⟩\n"),
            ("B", "import P.A\ntheorem t : ∃ n : Nat, n = 1 := ⟨D.v Nat, rfl⟩\n"),
        ],
        &[("A", "class D (α : Type) where v : Nat\ninstance one : D Nat := ⟨1⟩\ninstance two : D Nat := ⟨2⟩\n")],
    ),
    (
        "coercion",
        &[
            ("A", "structure W where n : Nat\ninstance : Coe W Nat := ⟨W.n⟩\n"),
            ("B", "import P.A\ntheorem t (w : W) : ∃ m : Nat, m = w.n := ⟨w, rfl⟩\n"),
        ],
        &[("A", "structure W where n : Nat\ninstance : Coe W Nat := ⟨fun w => w.n + 1⟩\n")],
    ),
    (
        "alias",
        &[
            ("A", "theorem X.foo : 1 = 1 := rfl\ntheorem Y.foo : 2 + 2 = 4 := rfl\nexport X (foo)\n"),
            ("B", "import P.A\ntheorem t : 1 = 1 := foo\n"),
        ],
        &[("A", "theorem X.foo : 1 = 1 := rfl\ntheorem Y.foo : 2 + 2 = 4 := rfl\nexport Y (foo)\n")],
    ),
    (
        "renamed",
        &[
            ("A", "theorem foo (n : Nat) : n + 0 = n := rfl\n"),
            ("B", "import P.A\ntheorem t (k : Nat) : k + 0 = k := foo (n := k)\n"),
        ],
        &[("A", "theorem foo (m : Nat) : m + 0 = m := rfl\n")],
    ),
    (
        "nearer",
        &[
            ("A", "theorem bar : 1 = 1 := rfl\n"),
            ("B", "import P.A\nnamespace Foo\ntheorem t : 1 = 1 := bar\nend Foo\n"),
        ],
        &[("A", "theorem bar : 1 = 1 := rfl\ntheorem Foo.bar : 2 + 2 = 4 := rfl\n")],
    ),
    (
        "in-macro",
        &[
            ("A", "theorem foo (n : Nat) : n + 0 = n := rfl\nmacro \"mytac\" : tactic => `(tactic| exact foo _)\n"),
            ("B", "import P.A\ntheorem t (k : Nat) : k + 0 = k := by mytac\n"),
        ],
        &[("A", "theorem foo (n : Nat) : n + 1 ≠ 0 := nofun\nmacro \"mytac\" : tactic => `(tactic| exact foo _)\n")],
    ),
    (
        "irreducible",
        &[("A", "def g (n : Nat) := n\n"), ("B", "import P.A\ntheorem t (k : Nat) : g k = k := by rfl\n")],
        &[("A", "@[irreducible] def g (n : Nat) := n\n")],
    ),
    (
        "eliminator",
        &[
            ("A", INDUCTION),
            (
                "B",
                "import P.A\ntheorem t (k : Nat) : k + 0 = k ∧ k * 1 = k := by\n  \
                 exact ind k (fun n => ⟨rfl, Nat.mul_one n⟩)\n",
            ),
        ],
        &[("A", INDUCTION_WITHOUT_ATTRIBUTE)],
    ),
    (
        "deprecated",
        &[
            ("A", "theorem foo (n : Nat) : n + 0 = n := rfl\n"),
            ("B", "import P.A\nset_option warningAsError true\ntheorem t (k : Nat) : k + 0 = k := foo k\n"),
        ],
        &[("A", "@[deprecated \"other\" (since := \"2026-01-01\")] theorem foo (n : Nat) : n + 0 = n := rfl\n")],
    ),
    (
        "option",
        &[("A", "def a := 1\n"), ("B", DEEP)],
        &[(
            "lakefile.toml",
            "name = \"p\"\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\nleanOptions = { maxRecDepth = 100 }\n",
        )],
    ),
    (
        "arguments",
        &[("A", "def a := 1\n"), ("B", DEEP)],
        &[(
            "lakefile.toml",
            "name = \"p\"\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\nmoreLeanArgs = [\"-DmaxRecDepth=100\"]\n",
        )],
    ),
    (
        "include",
        &[
            ("P/x.txt", "aaa"),
            ("A", "def a := 1\n"),
            ("B", "import P.A\ntheorem t : ∃ s : String, s = \"aaa\" := ⟨include_str \"x.txt\", rfl⟩\n"),
        ],
        &[("P/x.txt", "bbb")],
    ),
    (
        "include-macro",
        &[
            ("P/x.txt", "aaa"),
            ("A", "macro \"content\" : term => `(include_str \"x.txt\")\n"),
            ("B", "import P.A\ntheorem t : ∃ s : String, s = \"aaa\" := ⟨content, rfl⟩\n"),
        ],
        &[("P/x.txt", "bbb")],
    ),
    (
        "recursion",
        &[("C", HELPER), ("A", concat!("import P.C\n", recursion!())), ("B", concat!("import P.A\n", computed!()))],
        &[("C", STUCK_HELPER)],
    ),
    (
        "far",
        &[
            ("C", "macro \"mytac\" : tactic => `(tactic| rfl)\n"),
            ("A", "import P.C\ndef a := 1\n"),
            ("B", "import P.A\ntheorem t (k : Nat) : k + 0 = k := by mytac\n"),
        ],
        &[("C", "macro \"mytac\" : tactic => `(tactic| assumption)\n")],
    ),
    (
        "far-modules",
        &[
            ("C", "module\nmacro \"mytac\" : tactic => `(tactic| rfl)\n"),
            ("A", "module\npublic import P.C\npublic def a := 1\n"),
            ("B", "module\npublic import P.A\npublic theorem t (k : Nat) : k + 0 = k := by mytac\n"),
        ],
        &[("C", "module\nmacro \"mytac\" : tactic => `(tactic| assumption)\n")],
    ),
];

/// After these changes, `loial build` replays the proof, as docs/usage.md says.
const REPLAYED: &[&str] = &["simp-gone", "simp-new"];

impl Twins {
    /// Whether Lake accepts B and whatever it needs if nothing is built yet.
    fn is_right(&self) -> bool {
        let _ = std::fs::remove_dir_all(self.folders[1].join(".lake/build"));
        self.lake(&self.folders[1], "P.B")
    }

    /// The text of the last build is known only from the last commit.
    fn commit(&self) {
        let identity = ["-c", "user.name=test", "-c", "user.email=test@example.org", "commit", "-qm", "all"];
        for arguments in [&["init", "-q"][..], &["add", "P"], &identity] {
            let mut git = Command::new("git");
            assert!(git.args(arguments).current_dir(&self.folders[0]).status().unwrap().success());
        }
    }

    fn answer(&self) -> (i32, Value) {
        let (code, output) = self.check(&["--json", "P/B.lean"]);
        let answer: Value = serde_json::from_str(&output).unwrap_or_else(|_| panic!("{output}"));
        (code, answer["files"][0].clone())
    }
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn a_text_runs_again_after_changes_that_matter_for_it() {
    let (mut failed, mut replayed) = (Vec::new(), Vec::new());
    for (name, files, change) in IMPORTS {
        let twins = Twins::new(&format!("reuse-{name}"), files);
        if *name == "recursion" && !twins.computes_from_proof(name, "B") {
            continue;
        }
        assert!(twins.is_right(), "{name}");
        // Without a version in memory, and with one.
        for is_known in [false, true] {
            for is_built in [false, true] {
                twins.edit(&[("lakefile.toml", crate::changes::LIBRARY)]);
                twins.edit(files);
                twins.build("P");
                if is_known {
                    assert_eq!(twins.answer().0, 0, "{name}");
                } else {
                    twins.run(&["stop"]);
                }
                twins.edit(change);
                if is_built {
                    // B isn't built, as somebody who works on A would do it.
                    twins.build("P.A");
                }
                for time in 0..2 {
                    let code = twins.answer().0;
                    if code != 1 {
                        failed.push(format!("{name}, known {is_known}, built {is_built}, {time}: {code}"));
                    }
                }
            }
        }
        assert!(!twins.is_right(), "{name}");
        twins.edit(&[("lakefile.toml", crate::changes::LIBRARY)]);
        twins.edit(files);
        // What Lake has built has no recordings.
        std::fs::remove_dir_all(twins.folders[0].join(".lake/build")).unwrap();
        assert_eq!(twins.run(&["build", "--strict", "P/B.lean"]).0, 0, "{name}");
        twins.edit(change);
        if twins.run(&["build", "--strict", "P/B.lean"]).0 == 0 {
            replayed.push(*name);
        }
        assert_eq!(twins.run(&["build", "--strict", "--fresh", "P/B.lean"]).0, 1, "{name}");
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert_eq!(replayed, REPLAYED);
}

/// Changes above a theorem in its own file.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_text_runs_again_after_changes_above_it() {
    let g = "def g (n : Nat) := n\n";
    let cases = [
        // An attribute stays, and what it is for says something else.
        (
            "attribute",
            format!(
                "{g}@[simp] theorem foo (n : Nat) : g n = n := rfl\ntheorem t (k : Nat) : g k = k ∨ k = k + 1 := by simp\n"
            ),
            "g n = n :=",
            "g n + 0 = g n :=",
        ),
        (
            "command",
            format!(
                "{g}theorem foo (n : Nat) : g n = n := rfl\nattribute [simp] foo\ntheorem t (k : Nat) : g k = k := by simp\n"
            ),
            "g n = n :=",
            "g n + 0 = g n :=",
        ),
        (
            "macro",
            "theorem foo (n : Nat) : n + 0 = n := rfl\nmacro \"mytac\" : tactic => `(tactic| exact foo _)\n\
             theorem t (k : Nat) : k + 0 = k := by mytac\n"
                .into(),
            "n + 0 = n :=",
            "0 + 0 = 0 ∧ n = n :=",
        ),
        // A new name that is nearer.
        (
            "nearer",
            "theorem bar : 1 = 1 := rfl\n--here\nnamespace Foo\ntheorem t : 1 = 1 := bar\nend Foo\n".into(),
            "--here",
            "theorem Foo.bar : 2 = 2 := rfl",
        ),
        (
            "field",
            "structure S where n : Nat\nstructure T extends S\ntheorem S.bar (_ : S) : 1 = 1 := rfl\n--here\n\
             theorem t (x : T) : 1 = 1 := x.bar\n"
                .into(),
            "--here",
            "theorem T.bar (_ : T) : 2 = 2 := rfl",
        ),
        // A theorem that brings something else into the file, or whose name does.
        (
            "where",
            "theorem foo : True := trivial\nwhere aux : Nat → Nat\n  | 0 => 0\n  | n+1 => aux n\n--here\n\
             def g (n : Nat) := foo.aux n\ntheorem t : g 3 = 0 := by exact rfl\n"
                .into(),
            "--here",
            "  termination_by n => n",
        ),
        (
            "let-rec",
            "theorem foo : True := by\n  let rec aux : Nat → Nat\n  | 0 => 0\n  | n+1 => aux n\n  --here\n  exact trivial\n\
             def g (n : Nat) := foo.aux n\ntheorem t : g 3 = 0 := by exact rfl\n"
                .into(),
            "--here",
            "termination_by n => n",
        ),
        // What looks like a comment is in a string.
        (
            "let-rec-string",
            "theorem foo : True := by\n  have := \" -- \"; let rec aux : Nat → Nat\n  | 0 => 0\n  | n+1 => aux n\n  --here\n  \
             exact trivial\ndef g (n : Nat) := foo.aux n\ntheorem t : g 3 = 0 := by exact rfl\n"
                .into(),
            "--here",
            "termination_by n => n",
        ),
        (
            "macro-rec",
            "macro \"adds \" n:num : tactic => `(tactic| (let rec $(Lean.mkIdent `aux):ident : Nat := $n; exact trivial))\n\
             theorem foo : True := by adds 5\ndef g := foo.aux\ntheorem t : g = 5 := by exact rfl\n"
                .into(),
            "adds 5",
            "adds 6",
        ),
        (
            "macro-new",
            "macro \"adds \" n:num : tactic => `(tactic| (let rec $(Lean.mkIdent `aux):ident : Nat := $n; exact trivial))\n\
             def aux := 4\ntheorem foo : True := by trivial\nnamespace foo\ntheorem t : 4 = 4 := (rfl : aux = 4)\nend foo\n"
                .into(),
            "by trivial",
            "by adds 5",
        ),
        // What it brings is only known when the body is finished, and that takes a while.
        ("macro-open", with_macro("theorem foo", "plain", "open foo", "(rfl : aux = 4)"), "plain\n", "adds\n"),
        ("macro-removed", with_macro("theorem foo", "adds", "", "by have : foo.aux = 5 := rfl; exact rfl"), "adds\n", "plain\n"),
        ("macro-part", with_macro("theorem A.foo", "plain", "namespace A\nopen foo", "(rfl : aux = 4)"), "plain\n", "adds\n"),
        ("macro-run", with_macro("theorem foo", "plain", "open foo", "(rfl : aux = 4)"), "plain\n", "runs\n"),
        ("macro-run-removed", with_macro("theorem foo", "runs", "", "by have : foo.aux = 5 := rfl; exact rfl"), "runs\n", "plain\n"),
        // Without the background, it can have any name.
        ("macro-other", with_macro("set_option Elab.async false\ntheorem foo", "plain", "", "(rfl : aux = 4)"), "plain\n", "other\n"),
        (
            "namespace",
            "theorem X.foo : True := trivial\ntheorem t : 1 = 1 := by\n  open X in exact rfl\n".into(),
            "X.foo",
            "Y.foo",
        ),
        ("recursion", [HELPER, recursion!(), computed!()].concat(), HELPER, STUCK_HELPER),
        (
            "dot",
            "inductive I : Nat → Prop | a : I 1\ntheorem I.b : I 1 := .a\n--here\ntheorem t : I 1 := .b\n".into(),
            "theorem I.b",
            "theorem I.c",
        ),
    ];
    let mut failed = Vec::new();
    for (name, text, before, after) in cases {
        let (first, second) = (text.clone(), text.replacen(before, after, 1));
        let twins = Twins::new(&format!("above-{name}"), &[("B", &first)]);
        if name == "recursion" && !twins.computes_from_proof(name, "B") {
            continue;
        }
        assert!(twins.is_right(), "{name}");
        twins.build("P");
        twins.commit();
        for is_known in [false, true] {
            if is_known {
                twins.edit(&[("B", &first)]);
                assert_eq!(twins.answer().0, 0, "{name}");
            }
            twins.edit(&[("B", &second)]);
            let (code, right) = (twins.answer().0, twins.is_right());
            assert!(!right, "{name} is no case");
            if code != 1 {
                failed.push(format!("{name}, known {is_known}: {code}"));
            }
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

/// Where only a proof in an import has changed, or a theorem that the text doesn't name, the earlier proof is still used.
#[test]
#[ignore = "needs Lean and a built worker"]
fn proofs_are_reused_after_harmless_changes() {
    let used = |twins: &Twins| {
        let (code, answer) = twins.answer();
        assert_eq!(code, 0, "{answer:#}");
        let names: Vec<String> = serde_json::from_value(answer["untested_names"].clone()).unwrap();
        // Those of the import are there, too.
        names.into_iter().filter(|name| ["s", "t"].contains(&name.as_str())).collect::<Vec<_>>()
    };
    let a = "theorem one : 1 ≤ 2 := by decide\ntheorem other : 2 ≤ 3 := by decide\ndef v : Fin 3 := ⟨1, other⟩\n";
    let b = "import P.A\ntheorem s : 1 ≤ 2 := by exact one\ntheorem t : v.val = 1 := by decide\n";
    let twins = Twins::new("harmless", &[("A", a), ("B", b)]);
    twins.build("P");
    // Another proof of a theorem that the text names.
    twins.edit(&[("A", &a.replacen("by decide", "by omega", 1))]);
    assert_eq!(used(&twins), ["s", "t"]);
    twins.run(&["stop"]);
    // A definition contains the theorem with another proof.
    twins.edit(&[("A", &a.replace("2 ≤ 3 := by decide", "2 ≤ 3 := by omega"))]);
    assert_eq!(used(&twins), ["s"]);
    twins.run(&["stop"]);
    // The old version of A is gone.
    twins.edit(&[("A", &a.replacen("by decide", "by omega", 1))]);
    twins.build("P.A");
    assert_eq!(used(&twins), [""; 0]);
    twins.run(&["stop"]);
    // A new theorem, which a search could find.
    twins.edit(&[("A", a)]);
    twins.build("P");
    twins.edit(&[("A", &format!("{a}theorem more : 1 = 1 := rfl\n"))]);
    assert_eq!(used(&twins), [""; 0]);
    // In the file itself, a theorem without an attribute that nothing names says something else.
    let b = b.replace("theorem s", "theorem above : 1 = 1 := by decide\ntheorem s");
    twins.edit(&[("A", a), ("B", &b)]);
    twins.build("P");
    twins.commit();
    twins.edit(&[("B", &b.replace("1 = 1", "2 = 2"))]);
    twins.run(&["stop"]);
    assert_eq!(used(&twins), ["s", "t"]);
    // Another proof of a theorem in the file that the text names, which adds nothing else.
    let b = "theorem above : 1 ≤ 2 := by decide\ntheorem s : 1 ≤ 2 := by exact above\n";
    twins.edit(&[("B", b)]);
    twins.build("P");
    twins.commit();
    twins.edit(&[("B", &b.replace("decide", "omega"))]);
    twins.run(&["stop"]);
    assert_eq!(used(&twins), ["s"]);
    // The same with other declarations above it, and with words such as `where` in comments. They don't count as something that the theorem adds.
    let b = format!(
        "theorem first : 1 = 1 := rfl\ndef second := 2\n/-- True where one is less. -/\n{}",
        b.replace("theorem s", "/-- See above, where rec is explained. -/\ntheorem s")
            .replace("exact above", "exact above -- run_tac")
    );
    twins.edit(&[("B", &b)]);
    twins.build("P");
    twins.commit();
    twins.edit(&[("B", &b.replace("decide", "omega"))]);
    assert_eq!(used(&twins), ["s"]);
    twins.edit(&[("B", &b.replace("decide", "exact Nat.le_succ 1"))]);
    twins.run(&["stop"]);
    assert_eq!(used(&twins), ["s"]);
}

/// A file with a slow `theorem`, whose proof ends with a tactic: `plain`, or one that adds `foo.aux` or something else.
fn with_macro(theorem: &str, tactic: &str, between: &str, proof: &str) -> String {
    format!(
        "import Lean\nopen Lean Elab Tactic Meta\nset_option maxRecDepth 10000\n\
         def add (name : Name) : TacticM Unit := do\n  \
         addDecl <| .defnDecl <| ← mkDefinitionValInferringUnsafe name [] (mkConst ``Nat) (mkNatLit 5) .abbrev\n\
         macro \"plain\" : tactic => `(tactic| trivial)\n\
         macro \"adds\" : tactic => `(tactic| (let rec $(mkIdent `aux):ident : Nat := 5; trivial))\n\
         elab \"runs\" : tactic => do\n  add ((← Term.getDeclName?).get! ++ `aux)\n  evalTactic (← `(tactic| trivial))\n\
         macro \"other\" : tactic => `(tactic| (run_tac add `X.aux; trivial))\n\
         def aux := 4\nnamespace A.foo\nend A.foo\nnamespace foo\nend foo\nnamespace X\nend X\n\
         {theorem} : True := by\n  have : ∀ x y : Fin 60, x + y = y + x := by decide\n  {tactic}\n\
         {between}\nopen X\n\
         theorem t : 4 = 4 := {proof}\n"
    )
}

/// What a proof's text adds to the file is missing if the finished proof takes its place, so then the text always runs.
#[test]
#[ignore = "needs Lean and a built worker"]
fn helpers_with_a_name_stay() {
    let slow = "have : ∀ x y : Fin 60, x + y = y + x := by decide";
    let function = "Nat → Nat\n    | 0 => 1\n    | n+1 => h n";
    let mut failed = Vec::new();
    for (name, text) in [
        (
            "function",
            format!(
                "theorem foo : True := by\n  let rec h : {function}\n  {slow}\n  exact trivial\ndef g (n : Nat) := foo.h n\n"
            ),
        ),
        (
            "theorem",
            format!(
                "theorem foo : 1 = 1 := by\n  let rec h (n : Nat) : n = n := rfl\n  {slow}\n  exact h 1\n\
                 theorem g (n : Nat) : n = n := foo.h n\n"
            ),
        ),
        (
            "unused",
            format!(
                "theorem foo : 1 = 1 := by\n  let rec h (n : Nat) : n = n := rfl\n  {slow}\n  exact rfl\n\
                 theorem g (n : Nat) : n = n := foo.h n\n"
            ),
        ),
        (
            "where",
            format!(
                "theorem foo : True := by\n  {slow}\n  trivial\nwhere h : {function}\ndef g (n : Nat) := foo.h n\n"
            ),
        ),
        (
            "term",
            format!(
                "theorem foo : 1 = 1 := by\n  {slow}\n  exact (let rec h (n : Nat) : n = n := rfl; rfl)\n\
                 theorem g (n : Nat) : n = n := foo.h n\n"
            ),
        ),
    ] {
        let text = |up: &str| format!("set_option maxRecDepth 10000\ntheorem up : 1 = 1 := {up}\n{text}");
        let twins = Twins::new(&format!("helpers-{name}"), &[("B", &text("rfl"))]);
        assert!(twins.is_right(), "{name}");
        for (step, up, command) in [
            ("first check", "rfl", "check"),
            ("known", "by rfl", "check"),
            ("first build", "rfl", "build"),
            ("replay", "by rfl", "build"),
            ("built", "by exact rfl", "check"),
        ] {
            twins.edit(&[("B", &text(up))]);
            let (code, output) = twins.run(&[command, "--strict", "P/B.lean"]);
            if code != 0 {
                failed.push(format!("{name}, {step}: {output}"));
            }
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}
