//! What only some versions of Lean have. Lake says what is right, in a worktree of its own.
//!
//! This needs a built worker, and `lean` and `lake` on the path: `cargo test --test versions -- --ignored`.

mod common;

use common::worktrees::{Worktree, Worktrees};
use serde_json::json;

/// 38 for Lean 4.38.0.
fn minor_version(worktree: &Worktree) -> u32 {
    let toolchain = std::fs::read_to_string(worktree.folder.join("lean-toolchain")).unwrap();
    toolchain.rsplit(":v4.").next().unwrap().split('.').next().unwrap().parse().unwrap()
}

struct Pair {
    loial: Worktree,
    lake: Worktree,
}

impl Pair {
    fn new(worktrees: &Worktrees) -> Pair {
        Pair { loial: worktrees.add("loial", json!({})), lake: worktrees.add("lake", json!({})) }
    }

    fn write(&self, name: &str, text: &str) {
        self.loial.write_module(name, text);
        self.lake.write_module(name, text);
    }

    fn write_file(&self, name: &str, text: &str) {
        self.loial.write(name, text);
        self.lake.write(name, text);
    }

    /// What `program` prints, and whether it is content.
    fn run(worktree: &Worktree, program: &str, arguments: &[&str]) -> (bool, String) {
        let output = worktree.command(program).args(arguments).output().unwrap();
        let text = String::from_utf8([output.stdout, output.stderr].concat()).unwrap();
        eprintln!("{program} {arguments:?}: {:?}\n{text}", output.status);
        (output.status.success(), text)
    }

    /// Checks and builds. Loial and Lake have to agree, and to find what is expected.
    fn expect(&self, module: &str, is_right: bool) {
        let loial = env!("CARGO_BIN_EXE_loial");
        let (lake_accepts, lake_text) = Pair::run(&self.lake, "lake", &["build", &format!("Small.{module}")]);
        assert_eq!(lake_accepts, is_right, "{lake_text}");
        let file = format!("Small/{module}.lean");
        assert_eq!(Pair::run(&self.loial, loial, &["check", &file]).0, is_right);
        assert_eq!(Pair::run(&self.loial, loial, &["build", &file]).0, is_right);
        if is_right {
            assert!(Pair::run(&self.loial, "lake", &["build", "--no-build", &format!("Small.{module}")]).0);
        }
    }
}

/// Since 4.38, bytes are a kind of literal. Two of them must never look the same, not even in a proof that is only replayed.
#[test]
#[ignore = "needs Lean and a built worker"]
fn literals_with_bytes() {
    let worktrees = Worktrees::new("bytes");
    let pair = Pair::new(&worktrees);
    if minor_version(&pair.loial) < 38 {
        return;
    }
    let base = |bytes: &str| format!("module\n\npublic section\n\n@[expose] def data : ByteArray := b\"{bytes}\"\n");
    let leaf = |more: &str| {
        format!(
            "module\n\nimport Small.Base\n\ntheorem same : data = b\"ab\" := by\n  unfold data\n  rfl\n\n\
             theorem both : b\"a\\x00\" = b\"a\\x00\" ∧ data.size = data.size := by\n  constructor <;> rfl\n{more}"
        )
    };
    pair.write("Base", &base("ab"));
    pair.write("Leaf", &leaf(""));
    pair.expect("Leaf", true);
    // The proofs are replayed.
    pair.write("Leaf", &leaf("\ntheorem more : True := trivial\n"));
    pair.expect("Leaf", true);
    for other in ["ac", "abc", "a", "ab\\x00"] {
        pair.write("Base", &base(other));
        pair.expect("Leaf", false);
    }
    pair.write("Base", &base("ab"));
    pair.expect("Leaf", true);
}

/// Since 4.38, `native_decide` needs an option. A proof that was made with it doesn't count without it.
#[test]
#[ignore = "needs Lean and a built worker"]
fn native_proofs_need_the_option() {
    let worktrees = Worktrees::new("native");
    let pair = Pair::new(&worktrees);
    if minor_version(&pair.loial) < 38 {
        return;
    }
    let text = |before: &str, more: &str| {
        format!(
            "module\n\npublic section\n\n{before}theorem machine : 10 * 10 = 100 := by native_decide\n\n\
             {before}theorem inside : 10 * 10 = 100 ∧ True := by\n  have : 10 * 10 = 100 := by native_decide\n  \
             exact ⟨this, trivial⟩\n{more}"
        )
    };
    let option = "set_option trustEvalAsAxioms true in\n";
    pair.write("Base", &text(option, ""));
    pair.expect("Base", true);
    pair.write("Base", &text("", ""));
    pair.expect("Base", false);
    pair.write("Base", &text(option, "\ntheorem more : True := trivial\n"));
    pair.expect("Base", true);
    pair.write("Base", &text("", "\ntheorem more : True := trivial\n"));
    pair.expect("Base", false);
    let lakefile = std::fs::read_to_string(pair.loial.folder.join("lakefile.toml")).unwrap();
    pair.write_file("lakefile.toml", &lakefile.replace("[leanOptions]\n", "[leanOptions]\ntrustEvalAsAxioms = true\n"));
    pair.expect("Base", true);
    pair.write_file("lakefile.toml", &lakefile);
    pair.expect("Base", false);
}

/// Since 4.38, files with `module` ask for the proofs of their imports only when they need them. A process that stays must not
/// answer for an earlier version of an import, also not of one that the file itself doesn't see.
#[test]
#[ignore = "needs Lean and a built worker"]
fn axioms_of_imports_are_printed_anew() {
    let worktrees = Worktrees::new("printed");
    let pair = Pair::new(&worktrees);
    let middle = std::fs::read_to_string(pair.loial.folder.join("Small/Middle.lean")).unwrap();
    let middle = middle.replace("public import Small.Base\n", "public import Small.Base\nimport Small.Hidden\n");
    let proofs = [
        ("rfl", "'uses' does not depend on any axioms"),
        ("(Classical.em (1 = 1)).elim id fun h => (h rfl).elim", "Classical.choice"),
        ("sorry", "'uses' depends on axioms: [sorryAx]"),
        ("rfl", "'uses' does not depend on any axioms"),
    ];
    let steps = proofs.iter().map(|step| (true, step)).chain(proofs.iter().map(|step| (false, step)));
    for (number, (is_hidden, (proof, expected))) in steps.enumerate() {
        let (hidden, seen) = if is_hidden { (*proof, "(fun _ => rfl) hidden") } else { ("rfl", *proof) };
        pair.write("Hidden", &format!("module\n\npublic theorem hidden : 1 = 1 := {hidden}\n"));
        let seen = seen.replace("1 = 1", "three = 3");
        pair.write("Middle", &middle.replace("three = 3 := by rfl", &format!("three = 3 := {seen}")));
        // Another text, because a change of a proof alone isn't a reason to build the importer again.
        let leaf =
            "module\n\npublic import Small.Middle\n\npublic theorem uses : three = 3 := three_eq\n#print axioms uses\n";
        pair.write("Leaf", &format!("{leaf}-- {number}\n"));
        let (_, text) = Pair::run(&pair.lake, "lake", &["build", "Small.Leaf"]);
        let printed = |text: &str| text.lines().find(|line| line.contains("'uses'")).map(String::from);
        let by_lake = printed(&text);
        assert!(by_lake.as_ref().is_some_and(|line| line.contains(expected)), "{text}");
        pair.expect("Leaf", true);
        // The messages that Loial has kept for Lake.
        let (_, text) = Pair::run(&pair.loial, "lake", &["build", "Small.Leaf"]);
        assert_eq!(printed(&text), by_lake);
    }
}

/// Since 4.38, a library can forbid that its files run their own code. Another library in the same project can still do it.
#[test]
#[ignore = "needs Lean and a built worker"]
fn restricted_libraries() {
    let worktrees = Worktrees::new("restricted");
    let pair = Pair::new(&worktrees);
    if minor_version(&pair.loial) < 38 {
        return;
    }
    let library = |name: &str, option: &str| {
        format!("[[lean_lib]]\nname = \"{name}\"\nroots = [\"Small.{name}\"]\n[lean_lib.leanOptions]\n{option}\n")
    };
    let libraries = [library("Base", "meta.restrict = true"), library("Free", "")].concat();
    pair.write_file("lakefile.toml", &format!("name = \"small\"\ndefaultTargets = [\"Base\", \"Free\"]\n{libraries}"));
    let evaluates = "module\n\ndef two : Nat := 2\n#eval two\n";
    let proves = "module\n\ntheorem two : 1 + 1 = 2 := by simp\n";
    for (base, free) in [(proves, evaluates), (evaluates, evaluates), (proves, evaluates)] {
        pair.write("Base", base);
        pair.write("Free", free);
        pair.expect("Base", base == proves);
        pair.expect("Free", true);
        pair.expect("Base", base == proves);
        assert_eq!(Pair::run(&pair.lake, "lake", &["build"]).0, base == proves);
        assert_eq!(Pair::run(&pair.loial, env!("CARGO_BIN_EXE_loial"), &["build"]).0, base == proves);
    }
}

/// With this option, Lake compiles the code of a module on its own. Loial doesn't, so it says that Lake has to build it.
#[test]
#[ignore = "needs Lean and a built worker"]
fn libraries_that_postpone_code() {
    let worktrees = Worktrees::new("postponed");
    let pair = Pair::new(&worktrees);
    let lakefile = std::fs::read_to_string(pair.loial.folder.join("lakefile.toml")).unwrap();
    pair.write_file(
        "lakefile.toml",
        &lakefile.replace("[leanOptions]\n", "[leanOptions]\ncompiler.postponeCompile = true\n"),
    );
    let (is_accepted, text) = Pair::run(&pair.loial, env!("CARGO_BIN_EXE_loial"), &["build"]);
    assert!(!is_accepted && text.contains("compiler.postponeCompile"), "{text}");
}

/// The numbers of modules in a state that has grown differ from their places in the order of imports. Everything that Lean looks
/// up by such a number has to be found: declarations, instances, attributes, syntax, and names that two modules declare.
#[test]
#[ignore = "needs Lean and a built worker"]
fn states_that_grow_in_another_order() {
    let worktrees = Worktrees::new("grown");
    let pair = Pair::new(&worktrees);
    let part = |number: usize| {
        format!(
            "module\n\npublic section\n\n@[expose] def value{number} : Nat := {number}\n\
             @[simp] theorem value{number}_eq : value{number} = {number} := rfl\n\
             class Kind{number} (α : Type) where\n  kind : Nat\n\
             instance : Kind{number} Nat := ⟨{number}⟩\n\
             syntax \"value{number}!\" : term\nmacro_rules | `(value{number}!) => `(value{number})\n"
        )
    };
    let uses = |numbers: &[usize]| {
        let imports: String = numbers.iter().map(|number| format!("import Small.Part{number}\n")).collect();
        let theorems: String = numbers
            .iter()
            .map(|number| {
                format!(
                    "theorem uses{number} : value{number}! + 0 = {number} := by simp\n\
                     theorem kind{number} : Kind{number}.kind Nat = {number} := rfl\n"
                )
            })
            .collect();
        format!("module\n\n{imports}\n{theorems}")
    };
    for number in 0..4 {
        pair.write(&format!("Part{number}"), &part(number));
    }
    for numbers in [&[2][..], &[2, 0], &[0, 1, 2], &[3, 1], &[1, 3, 0, 2], &[0, 1, 2, 3]] {
        pair.write("Leaf", &uses(numbers));
        pair.expect("Leaf", true);
    }
    // Two modules with the same declaration can't be imported together, in whatever order they came.
    pair.write("Part3", &part(1));
    pair.write("Leaf", &uses(&[1]));
    pair.expect("Leaf", true);
    for numbers in [[3, 1], [1, 3]] {
        let text = uses(&numbers).split("theorem").next().unwrap().to_string();
        pair.write("Leaf", &text);
        pair.expect("Leaf", false);
    }
}
