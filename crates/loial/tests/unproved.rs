//! What isn't proved is found wherever it is, whoever has built the file, and whatever is done to hide it. Lean itself says what is
//! right: for each declaration, on which axioms it rests.
//!
//! This needs a built worker, and `lean` and `lake` on the path: `cargo test --test unproved -- --ignored`.

mod common;

use common::worktrees::{Worktree, Worktrees};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

/// A name of the case, the file, and what is reported: part of the name of a declaration, or `EXAMPLE`. Empty if all is proved.
struct Case(String, String, &'static str);

/// Nothing is left of an example, so only a message says what it rests on.
const EXAMPLE: &str = "example";

/// What a file says, and what is reported.
const TEXTS: [(&str, &str); 22] = [
    ("theorem open_end : 1 = 2 := sorry", "open_end"),
    ("theorem open_end : 1 = 2 := by\n  have h : 2 = 3 := by sorry\n  omega", "open_end"),
    ("def open_end : Nat := sorry", "open_end"),
    ("@[expose] def open_end : Nat := sorry", "open_end"),
    ("instance open_end : Inhabited Empty := ⟨sorry⟩", "open_end"),
    ("instance : Inhabited Empty := ⟨sorry⟩", "nstInhabitedEmpty"),
    ("private theorem open_end : 1 = 2 := sorry", "open_end"),
    ("private def open_end : Nat := sorry\ntheorem proved : 1 = 1 := rfl", "open_end"),
    ("example : 1 = 2 := sorry", EXAMPLE),
    ("theorem _hidden : 1 = 2 := sorry", "_hidden"),
    ("structure Box where\n  content : Nat := sorry", "Box"),
    ("def open_end (n : Nat) : Nat := if n = 0 then 0 else open_end (n / 2)\ndecreasing_by sorry", "open_end"),
    ("theorem outer : 1 = 2 := inner where\n  inner : 1 = 2 := sorry", "inner"),
    ("opaque open_end : Nat := sorry", "open_end"),
    ("axiom wish : 1 = 2", "wish"),
    ("private axiom wish : 1 = 2", "wish"),
    ("private axiom wish : 1 = 2\nprivate theorem uses : 1 = 2 := wish", "wish"),
    ("theorem machine : 10 * 10 = 100 := by native_decide", "machine"),
    ("private theorem machine : 10 * 10 = 100 := by native_decide", "machine"),
    ("theorem proved (p : Prop) : p ∨ ¬p := Classical.em p", ""),
    ("/-- sorryAx, sorry -/\ndef proved : String := \"sorryAx Lean sorry\"", ""),
    ("unsafe def quick (n : Nat) : Bool := unsafeCast n", ""),
];

/// The same for files that need Lean's own modules.
const TEXTS_WITH_LEAN: [(&str, &str); 5] = [
    ("macro \"by_macro\" : command => `(theorem $(mkIdent `made) : 1 = 2 := sorry)\nby_macro", "made"),
    ("macro \"by_macro\" : command => `(theorem made : 1 = 2 := sorry)\nby_macro", "made"),
    ("macro \"by_macro\" : command => `(example : 1 = 2 := sorry)\nby_macro", EXAMPLE),
    ("#guard_msgs (drop error) in\ntheorem failed : 1 = 2 := by decide", "failed"),
    (
        "elab \"lenient \" c:command : command => do\n  Elab.Command.elabCommand c\n  \
         modify fun state => { state with messages := state.messages.errorsToWarnings }\n\
         set_option Elab.async false in\nlenient theorem failed : 1 = 2 := by decide",
        "failed",
    ),
];

/// All texts in all kinds of files, with all ways to switch the warning off in a file.
fn cases() -> Vec<Case> {
    let mut cases = Vec::new();
    let texts = TEXTS.iter().map(|text| (text, "")).chain(TEXTS_WITH_LEAN.iter().map(|text| (text, "Lean")));
    for (number, ((text, expected), import)) in texts.enumerate() {
        for (kind, start) in [("Plain", ""), ("Module", "module\n"), ("Public", "module\n")] {
            for (quiet, option) in
                [("", ""), ("Quiet", "set_option warn.sorry false\n"), ("Odd", "set_option warn.«sorry» false\n")]
            {
                let import = match (import, kind) {
                    ("", _) => String::new(),
                    (import, "Plain") => format!("import {import}\nopen Lean\n"),
                    (import, _) => format!("public meta import {import}\nopen Lean\n"),
                };
                // All files are imported together, so no name can be there twice.
                let name = format!("C{number}{kind}{quiet}");
                let section = if kind == "Public" { "public section\n" } else { "" };
                let text = format!("{start}{import}{section}{option}namespace {name}\n{text}\nend {name}\n");
                cases.push(Case(name, text, expected));
            }
        }
    }
    cases
}

/// Prints for each declaration of each of these modules the axioms that it rests on, beyond the usual ones. All modules are imported
/// at once, because what a process has imported stays in its memory.
const ORACLE: &str = r#"
import Lean.Elab.Frontend
import Lean.Util.CollectAxioms
open Lean
def main (names : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := names.toArray.map (·.toName)
  let env ← importModules (modules.map ({ module := · })) {} (level := .private)
  for name in modules do
    let some index := env.getModuleIdx? name | throw <| IO.userError name.toString
    let mut found : Array Json := #[]
    for constant in env.header.moduleData[index]!.constNames do
      let some info := env.find? constant | throw <| IO.userError constant.toString
      let (axioms, _) ← (collectAxioms constant : CoreM (Array Name)).toIO { fileName := "", fileMap := default } { env }
      let axioms := axioms.filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
      unless axioms.isEmpty || info.isUnsafe do
        found := found.push (toJson (constant.toString, axioms.map toString))
    IO.println (toJson (name.toString, found)).compress
"#;

/// What Lean says about the declarations of some modules.
fn axioms(worktree: &Worktree, modules: &[String]) -> BTreeMap<String, Vec<(String, Vec<String>)>> {
    worktree.write("oracle.lean", ORACLE);
    let output = worktree.command("lake").args(["env", "lean", "--run", "oracle.lean"]).args(modules).output().unwrap();
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success(), "{}: {text}{}", output.status, String::from_utf8_lossy(&output.stderr));
    let line = |line: &str| {
        let (module, found): (String, Vec<(String, Vec<String>)>) = serde_json::from_str(line).unwrap();
        (module, found)
    };
    let found: BTreeMap<_, _> = text.lines().map(line).collect();
    assert_eq!(found.len(), modules.len());
    found
}

fn run(worktree: &Worktree, arguments: &[&str]) -> (i32, Value) {
    let output = worktree.command(env!("CARGO_BIN_EXE_loial")).args(arguments).arg("--json").output().unwrap();
    let answer = serde_json::from_slice(&output.stdout);
    (output.status.code().unwrap(), answer.unwrap_or_else(|_| panic!("{}", String::from_utf8_lossy(&output.stderr))))
}

/// What a build reports for each module.
fn built(worktree: &Worktree, arguments: &[&str]) -> BTreeMap<String, String> {
    let (code, answer) = run(worktree, &[&["build", "--strict"], arguments].concat());
    let mut found = BTreeMap::new();
    for entry in answer["unproved"].as_array().unwrap_or_else(|| panic!("{answer}")) {
        let file = entry[0].as_str().unwrap();
        let module = file.rsplit('/').next().unwrap().strip_suffix(".lean").unwrap();
        assert!(found.insert(module.to_string(), entry[1].as_str().unwrap().to_string()).is_none(), "{module} twice");
    }
    assert_eq!(answer["unfinished"], json!([]), "{answer}");
    assert_eq!(code, i32::from(!found.is_empty()));
    found
}

fn expect(cases: &[Case], found: &BTreeMap<String, String>, way: &str) {
    let mut wrong = Vec::new();
    for Case(name, text, expected) in cases {
        let is_right = match (found.get(name), *expected) {
            (None, expected) => expected.is_empty(),
            (Some(_), "") => false,
            (Some(reason), EXAMPLE) => reason.contains("`sorry`"),
            (Some(reason), expected) => reason.contains(expected),
        };
        if !is_right {
            wrong.push(format!("{way}, {name}: {:?}\n{text}", found.get(name)));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn nothing_hides_it() {
    let worktrees = Worktrees::new("unproved");
    let cases = cases();
    let add = |name: &str| {
        let worktree = worktrees.add(name, json!({}));
        // Since 4.38, `native_decide` is an error without this option.
        let lakefile = std::fs::read_to_string(worktree.folder.join("lakefile.toml")).unwrap();
        let options = "[leanOptions]\nweak.trustEvalAsAxioms = true\n";
        worktree.write("lakefile.toml", &lakefile.replace("[leanOptions]\n", options));
        for Case(name, text, _) in &cases {
            worktree.write_module(name, text);
        }
        worktree
    };
    let first = add("first");
    expect(&cases, &built(&first, &[]), "build");
    // Lean agrees with what is expected here.
    let modules: Vec<String> = cases.iter().map(|case| format!("Small.{}", case.0)).collect();
    let axioms = axioms(&first, &modules);
    for (Case(_, text, expected), module) in cases.iter().zip(&modules) {
        let found = &axioms[module];
        let is_named = found.iter().any(|(name, _)| name.contains(expected));
        assert!(
            if [EXAMPLE, ""].contains(expected) { found.is_empty() } else { is_named },
            "{module}: {found:?}\n{text}"
        );
    }
    expect(&cases, &built(&first, &[]), "nothing to do");
    // Without what the build has written down.
    std::fs::remove_file(first.folder.join(".lake/build/loial/findings.json")).unwrap();
    std::fs::remove_dir_all(worktrees.store()).unwrap();
    expect(&cases, &built(&first, &[]), "looking again");
    let second = add("second");
    expect(&cases, &built(&second, &[]), "an empty store");
    let third = add("third");
    expect(&cases, &built(&third, &[]), "from the store");

    let lake = add("lake");
    let output = lake.command("lake").arg("build").output().unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stdout));
    expect(&cases, &built(&lake, &[]), "built by Lake");
    let checked = add("checked");
    let files: Vec<String> = cases.iter().map(|case| format!("Small/{}.lean", case.0)).collect();
    let files: Vec<&str> = files.iter().map(String::as_str).collect();
    for way in ["check", "nothing to check"] {
        let (code, answer) = run(&checked, &[&["check", "--strict"], &files[..]].concat());
        let mut found = BTreeMap::new();
        for (case, file) in cases.iter().zip(answer["files"].as_array().unwrap()) {
            if file["result"] != "checked" {
                assert_eq!(file["result"], "rejected", "{file}");
                found.insert(case.0.clone(), file["unproved"].to_string() + &file["reason"].to_string());
            }
        }
        // For an example, there is a line instead of a name.
        expect(&cases, &found, way);
        assert_eq!(code, 1);
    }
}

/// The warning can be off for all files, too.
#[test]
#[ignore = "needs Lean and a built worker"]
fn settings_dont_hide_it() {
    let worktrees = Worktrees::new("quiet");
    let named = |file: &str| Case(file.into(), String::new(), "open_end");
    let cases = [named("Theorem"), named("Private"), Case("Example".into(), String::new(), EXAMPLE)];
    let library =
        "name = \"small\"\ndefaultTargets = [\"Small\"]\n[[lean_lib]]\nname = \"Small\"\nglobs = [\"Small.+\"]\n";
    for (way, lakefile, settings) in [
        ("options", format!("leanOptions = {{ warn.sorry = false }}\n{library}"), ""),
        ("weak options", format!("leanOptions = {{ weak.warn.sorry = false }}\n{library}"), ""),
        ("arguments", format!("{library}moreLeanArgs = [\"-Dwarn.sorry=false\"]\n"), ""),
        ("weak arguments", format!("{library}weakLeanArgs = [\"-Dwarn.sorry=false\"]\n"), ""),
        ("lean_arguments", library.to_string(), "lean_arguments = [\"-Dwarn.sorry=false\"]\n"),
    ] {
        let worktree = worktrees.add(&way.replace(' ', "-"), json!({}));
        worktree.write("lakefile.toml", &lakefile);
        worktree.write("loial.toml", settings);
        worktree.write_module("Theorem", "module\npublic section\ntheorem open_end : 1 = 2 := sorry\n");
        worktree.write_module("Private", "module\nprivate theorem open_end : 1 = 2 := sorry\n");
        worktree.write_module("Example", "module\nexample : 1 = 2 := sorry\n");
        for by in ["Loial", "nobody", "Lake", "nobody"] {
            if by == "Lake" {
                std::fs::remove_dir_all(worktree.folder.join(".lake/build")).unwrap();
                assert!(worktree.command("lake").arg("build").output().unwrap().status.success());
            }
            expect(&cases, &built(&worktree, &[]), &format!("{way}, built by {by}"));
        }
        for case in &cases {
            let (code, answer) = run(&worktree, &["check", "--strict", &format!("Small/{}.lean", case.0)]);
            assert_eq!(code, 1, "{way}: {answer}");
        }
    }
}

/// `lean` checks a file that needs an unknown `initialize` of an import, and one in which a worker sees a `sorry` that isn't in the
/// text. Where the warning is off, `lean` says nothing.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_sorry_without_a_name_is_named_where_lean_checks() {
    let worktrees = Worktrees::new("silent");
    let worktree = worktrees.add("one", json!({}));
    let quiet_macro = "macro \"ex\" : command => `(set_option warn.sorry false in example : 1 = 2 := sorry)\nex\n";
    let option_before = "macro \"ex\" : command => `(example : 1 = 2 := sorry)\nset_option warn.sorry false\nex\n";
    let initializer = "import Lean\ninitialize counter : IO.Ref Nat ← IO.mkRef 0\n";
    let files = [
        ("Macro", quiet_macro.to_string(), EXAMPLE),
        ("Before", option_before.to_string(), EXAMPLE),
        ("After", format!("{quiet_macro}theorem last : True := trivial\n"), EXAMPLE),
        ("State", initializer.to_string(), ""),
        ("Direct", "import Small.State\nset_option warn.sorry false in\nexample : 1 = 2 := sorry\n".into(), EXAMPLE),
        ("Behind", format!("import Small.State\n{quiet_macro}"), EXAMPLE),
        (
            "Stop",
            "import Small.State\nset_option warn.«sorry» false\nexample : 1 = 2 := by\n  stop\n  rfl\n".into(),
            EXAMPLE,
        ),
        (
            "Theorem",
            "import Small.State\nset_option warn.sorry false\ntheorem open_end : 1 = 2 := sorry\n".into(),
            "open_end",
        ),
        ("Loud", "import Small.State\nexample : 1 = 2 := sorry\n".into(), EXAMPLE),
        ("Good", "import Small.State\ntheorem good : 1 = 1 := rfl\n".into(), ""),
        ("Empty", "import Lean\ntheorem empty : True := trivial\n".into(), ""),
    ];
    let cases: Vec<Case> = files.into_iter().map(|(name, text, expected)| Case(name.into(), text, expected)).collect();
    for Case(name, text, _) in &cases {
        worktree.write_module(name, text);
    }
    expect(&cases, &built(&worktree, &[]), "the first build");
    expect(&cases, &built(&worktree, &[]), "nothing to do");
    // One file at a time, in a worker that has seen others.
    for _ in 0..2 {
        std::fs::remove_dir_all(worktree.folder.join(".lake/build/lib")).unwrap();
        for case in &cases {
            let found = built(&worktree, &[&format!("Small/{}.lean", case.0)]);
            let alone = [Case(case.0.clone(), case.1.clone(), case.2)];
            expect(&alone, &found, "one file");
            let is_named = found.contains_key(&case.0);
            assert_eq!(is_named, !case.2.is_empty(), "{}", case.0);
        }
    }
    for case in &cases {
        let (code, answer) = run(&worktree, &["check", "--strict", &format!("Small/{}.lean", case.0)]);
        assert_eq!(code, i32::from(!case.2.is_empty()), "{}: {answer}", case.0);
    }
}

const LOOPS: usize = 9;

/// `loial check` and `loial build` say the same about something that comes from a package, and as much as `#print axioms`.
#[test]
#[ignore = "needs Lean and a built worker"]
fn packages_count_where_they_are_used() {
    let worktrees = Worktrees::new("packages");
    let worktree = worktrees.add("one", json!({}));
    let dep = worktrees.folder.join("dep");
    std::fs::create_dir_all(dep.join("Dep")).unwrap();
    std::fs::copy(worktree.folder.join("lean-toolchain"), dep.join("lean-toolchain")).unwrap();
    let lakefile = "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\nglobs = [\"Dep.+\"]\nallowImportAll = true\n";
    std::fs::write(dep.join("lakefile.toml"), lakefile).unwrap();
    let base_with = |cheat: &str, right: &str| {
        let text =
            format!("module\npublic section\nset_option warn.sorry false\n{cheat}\ntheorem gap : 3 = 4 := sorry\n");
        std::fs::write(dep.join("Dep/Base.lean"), format!("{text}theorem right : 1 = 1 := {right}\n")).unwrap();
        // Without an axiom and without `sorry` in the file, at first.
        let hidden = if right == "rfl" { "omega" } else { "sorry" };
        let text = format!(
            "module\nset_option warn.sorry false\npublic theorem quiet (n : Nat) (_ : n < 3) : n < 4 := by {hidden}\n"
        );
        std::fs::write(dep.join("Dep/Quiet.lean"), text).unwrap();
    };
    let base = |cheat: &str| base_with(cheat, "rfl");
    base("axiom cheat : 1 = 2");
    // What only passes it on.
    let more = "module\npublic import Dep.Base\npublic section\ntheorem further : 1 = 2 := cheat\n";
    std::fs::write(dep.join("Dep/More.lean"), more).unwrap();
    // Without `module`, and with declarations that others don't see.
    std::fs::write(dep.join("Dep/Old.lean"), "import Dep.More\ntheorem old : 1 = 2 := further\n").unwrap();
    let inner = "module\nset_option warn.sorry false\nprivate theorem hidden : 1 = 2 := sorry\ntheorem inner : 1 = 2 := hidden\n\
        public theorem shown : 3 = 4 := by have := hidden; omega\npublic theorem clean : 1 = 1 := rfl\nprivate axiom trick : 5 = 6\n";
    std::fs::write(dep.join("Dep/Inner.lean"), inner).unwrap();
    // It passes on what `Dep.Inner` hides, and hides it again.
    let opens = "module\nimport all Dep.Inner\nprivate theorem opened : 1 = 2 := inner\n";
    std::fs::write(dep.join("Dep/Opens.lean"), opens).unwrap();
    // Declarations that use each other. Only one of each circle names `sorry`.
    let mut loops =
        "module\nset_option warn.sorry false\nprivate abbrev P : Prop := (⟨0, sorry⟩ : Fin 1) = 0\n".to_string();
    for number in 0..LOOPS {
        loops += &match number % 3 {
            0 => format!("private inductive Loop{number}\n  | one : P → Loop{number}\n  | two : Loop{number}\n"),
            1 => format!("private structure Loop{number} where\n  two ::\n  holds : P\n"),
            _ => format!(
                "mutual\nprivate inductive Loop{number}\n  | one : Other{number} → Loop{number}\n  | two : Loop{number}\n\
                 private inductive Other{number}\n  | back : Loop{number} → Other{number}\n  | last : P → Other{number}\nend\n"
            ),
        };
    }
    std::fs::write(dep.join("Dep/Loops.lean"), loops).unwrap();
    let own = std::fs::read_to_string(worktree.folder.join("lakefile.toml")).unwrap();
    worktree.write(
        "lakefile.toml",
        &format!("{own}[[require]]\nname = \"dep\"\ngit = {:?}\nrev = \"main\"\n", dep.display().to_string()),
    );
    let files = [
        ("Exported", "module\nimport Dep.More\npublic section\ntheorem uses : 1 = 2 := further\n", "uses"),
        ("Private", "module\nimport Dep.Base\nprivate theorem uses : 3 = 4 := gap\n", "uses"),
        (
            "Function",
            "module\nimport Dep.Base\ndef uses_in_type : Fin 1 := ⟨3 - 3, by have := gap; omega⟩\n",
            "uses_in_type",
        ),
        ("Plain", "import Dep.More\ntheorem uses_plain : 1 = 2 := further\n", "uses_plain"),
        ("PlainOld", "import Dep.Old\ntheorem uses_old : 1 = 2 := old\n", "uses_old"),
        ("PrivateShown", "module\nimport Dep.Inner\nprivate theorem uses : 3 = 4 := shown\n", "uses"),
        ("PrivateClean", "module\nimport Dep.Inner\nprivate theorem uses : 1 = 1 := clean\n", ""),
        ("PlainShown", "import Dep.Inner\ntheorem uses_shown : 3 = 4 := shown\n", "uses_shown"),
        ("AllInner", "module\nimport all Dep.Inner\nprivate theorem uses : 1 = 2 := hidden\n", "uses"),
        ("AllOpens", "module\nimport all Dep.Opens\nprivate theorem uses : 1 = 2 := opened\n", "uses"),
        ("Proved", "import Dep.More\ntheorem fine : 1 = 1 := right\n", ""),
        ("Quiet", "module\nimport Dep.Quiet\ntheorem uses_quiet : 2 < 4 := quiet 2 (by decide)\n", ""),
        ("Above", "import Small.Proved\nimport Small.Plain\ntheorem proved : 2 = 2 := rfl\n", ""),
    ];
    let mut cases = Vec::new();
    for (name, text, expected) in files {
        worktree.write_module(name, text);
        cases.push(Case(name.into(), text.into(), expected));
    }
    // A file without `module` gets the private declarations of all files below it, and an elaborator can name them.
    for (name, import, start, secret, statement) in [
        ("Secret", "Dep.Inner", "", "hidden", "1 = 2"),
        ("SecretAxiom", "Dep.Inner", "", "trick", "5 = 6"),
        ("SecretPrivate", "Dep.Inner", "private ", "hidden", "1 = 2"),
        ("SecretFar", "Dep.Opens", "private ", "trick", "5 = 6"),
    ] {
        let text = format!(
            "import Lean\nimport {import}\nopen Lean Elab Term\nelab \"secretly{name}\" : term => \
             return .const (mkPrivateNameCore `Dep.Inner `{secret}) []\n\
             {start}theorem uses{name} : {statement} := secretly{name}\n"
        );
        worktree.write_module(name, &text);
        cases.push(Case(name.into(), text, "uses"));
    }
    for number in 0..LOOPS {
        let name = format!("Loop{number}");
        let text = format!("module\nimport all Dep.Loops\nprivate def uses{number} := @Loop{number}.two\n");
        worktree.write_module(&name, &text);
        cases.push(Case(name, text, "uses"));
    }
    let publish = || {
        let identity = ["-c", "user.name=test", "-c", "user.email=test@example.org"];
        for arguments in [&["init", "-q", "-b", "main"][..], &["add", "-A"], &["commit", "-qm", "all"]] {
            let mut git = worktree.command("git");
            assert!(git.current_dir(&dep).args(identity).args(arguments).output().unwrap().status.success());
        }
        assert!(worktree.command("lake").args(["update", "dep"]).output().unwrap().status.success());
    };
    publish();
    let build = |way: &str| {
        assert!(worktree.command("lake").args(["build", "Dep"]).output().unwrap().status.success());
        for again in ["", ", again"] {
            expect(&cases, &built(&worktree, &[]), &format!("{way}{again}"));
        }
    };
    build("build");
    // What is known of the package names the harmless part of each circle, too.
    let known = std::fs::read_to_string(worktree.folder.join(".lake/build/loial/findings.json")).unwrap();
    for number in 0..LOOPS {
        for name in [format!("\"Loop{number}\"]"), format!("\"Loop{number}\",\"two\"]")] {
            assert!(known.contains(&name), "{name}");
        }
    }
    let modules: Vec<String> = cases.iter().map(|case| format!("Small.{}", case.0)).collect();
    let said = axioms(&worktree, &modules);
    let rests: BTreeSet<&str> =
        said.iter().filter(|(_, found)| !found.is_empty()).map(|(name, _)| &name[6..]).collect();
    assert_eq!(rests, cases.iter().filter(|case| !case.2.is_empty()).map(|case| &*case.0).collect());
    let check = |expected: &[(&str, i32)]| {
        for (name, code) in expected {
            let (found, answer) = run(&worktree, &["check", "--strict", &format!("Small/{name}.lean")]);
            assert_eq!(found, *code, "{name}: {answer}");
        }
    };
    // An import with it counts for `check`, too.
    let all: Vec<(&str, i32)> =
        cases.iter().map(|case| (&*case.0, i32::from(!case.2.is_empty() || case.0 == "Above"))).collect();
    // A check takes what Lean has written down about the package. Before 4.38, that can be wrong for the harmless part of a circle.
    let all: Vec<(&str, i32)> = all.into_iter().filter(|(name, _)| !name.starts_with("Loop")).collect();
    check(&all);
    std::fs::remove_dir_all(worktree.folder.join(".lake/build")).unwrap();
    assert!(worktree.command("lake").arg("build").output().unwrap().status.success());
    build("built by Lake");
    check(&all);
    // Only the proof changes, so the compiled files of the project stay as they are.
    base("theorem cheat : 1 = 2 := by first | decide | sorry");
    publish();
    build("another proof in the package");
    // What others see of `Dep.Quiet` stays the same, too: only the last part of its compiled file changes.
    base_with("theorem cheat : 1 = 2 := by first | decide | sorry", "by exact sorry");
    publish();
    for case in &mut cases {
        match &*case.0 {
            "Quiet" => case.2 = "uses_quiet",
            "Proved" => case.2 = "fine",
            _ => {}
        }
    }
    assert!(worktree.command("lake").args(["build", "Dep"]).output().unwrap().status.success());
    expect(&cases, &built(&worktree, &[]), "a hidden proof in the package");
    for name in ["Quiet", "Proved"] {
        let (code, answer) = run(&worktree, &["check", "--strict", &format!("Small/{name}.lean")]);
        assert_eq!(code, 1, "{name}: {answer}");
    }
}
