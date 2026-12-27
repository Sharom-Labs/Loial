//! The files that all worktrees share: what a worktree takes from there has to be what it would build itself.
//!
//! This needs a built worker, and `lean` and `lake` on the path: `cargo test --test store -- --ignored`.

mod common;

use common::{worker_folder, worker_path};
use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const FILES: [(&str, &str); 4] = [
    ("Base", "module\n\npublic section\n\n@[expose] def three : Nat := 3\n"),
    (
        "Middle",
        "module\n\npublic import Small.Base\n\npublic section\n\ntheorem three_eq : three = 3 := by rfl\n\n\
         theorem nested (n : Nat) (h : n < n) : False := by\n  simp only [Nat.lt_irrefl] at h\n",
    ),
    ("Leaf", "module\n\nimport Small.Middle\n\ntheorem uses : three + 0 = 3 := by\n  simp [three_eq]\n"),
    ("Old", "import Small.Middle\n\ntheorem old (a b : Nat) (h : a < b) (unused : a = a) : a ≤ b := by omega\n"),
];

/// Worktrees of one project with a store of their own.
struct Worktrees {
    folder: PathBuf,
}

struct Worktree {
    folder: PathBuf,
    settings: PathBuf,
}

impl Worktrees {
    fn new(name: &str) -> Worktrees {
        let folder = std::env::temp_dir().join(format!("loial-store-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder).unwrap();
        Worktrees { folder: folder.canonicalize().unwrap() }
    }

    fn store(&self) -> PathBuf {
        self.folder.join("store")
    }

    /// `settings` are added to those that all have.
    fn add(&self, name: &str, settings: Value) -> Worktree {
        let folder = self.folder.join(name);
        std::fs::create_dir_all(folder.join("Small")).unwrap();
        let worktree = Worktree { settings: folder.with_extension("json"), folder };
        let mut all = json!({"worker": worker_path(), "store_folder": self.store()});
        for (name, value) in settings.as_object().unwrap() {
            all[name] = value.clone();
        }
        std::fs::write(&worktree.settings, all.to_string()).unwrap();
        let toolchain = std::fs::read_to_string(worker_folder().join("lean-toolchain")).unwrap();
        worktree.write("lean-toolchain", &toolchain);
        worktree.write(
            "lakefile.toml",
            "name = \"small\"\ndefaultTargets = [\"Small\"]\n[leanOptions]\nweak.linter.unusedVariables = true\n\
             [[lean_lib]]\nname = \"Small\"\nglobs = [\"Small.+\"]\n",
        );
        for (name, text) in FILES {
            worktree.write_module(name, text);
        }
        worktree
    }

    fn entries(&self) -> Vec<PathBuf> {
        let folders =
            |folder: PathBuf| std::fs::read_dir(folder).into_iter().flatten().map(|entry| entry.unwrap().path());
        folders(self.store().join("entries")).flat_map(folders).collect()
    }

    /// The entry of a module.
    fn entry(&self, module: &str) -> PathBuf {
        let name = format!("\"module\":\"Small.{module}\"");
        let is_this =
            |entry: &PathBuf| std::fs::read_to_string(entry.join("entry")).is_ok_and(|text| text.contains(&name));
        let mut found = self.entries().into_iter().filter(is_this);
        let entry = found.next().unwrap();
        assert!(found.next().is_none(), "{module} has two entries");
        entry
    }

    /// Nothing is left of what was only on the way there.
    fn assert_tidy(&self) {
        assert_eq!(std::fs::read_dir(self.store().join("new")).unwrap().count(), 0);
    }
}

impl Drop for Worktrees {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            let _ = std::fs::remove_dir_all(&self.folder);
        }
    }
}

impl Worktree {
    fn write(&self, name: &str, text: &str) {
        std::fs::write(self.folder.join(name), text).unwrap();
    }

    fn write_module(&self, name: &str, text: &str) {
        self.write(&format!("Small/{name}.lean"), text);
    }

    fn command(&self, program: &str) -> Command {
        let mut command = Command::new(program);
        // Another cache could answer for Lake.
        command.env("LAKE_CACHE_DIR", self.folder.join(".lake/artifacts")).env_remove("LAKE_ARTIFACT_CACHE");
        command.env("LOIAL_SETTINGS", &self.settings).env("LOIAL_JOBS", "2").env_remove("LOIAL_STORE");
        command.current_dir(&self.folder);
        command
    }

    fn build_command(&self, arguments: &[&str]) -> Command {
        let mut command = self.command(env!("CARGO_BIN_EXE_loial"));
        command.args(["build", "--json"]).args(arguments);
        command
    }

    /// The exit code, the number of files that were built, and the number of those from the store.
    fn build(&self, arguments: &[&str]) -> (i32, u64, u64) {
        read(&self.build_command(arguments).output().unwrap()).0
    }

    fn compiled(&self, file: &str) -> Vec<u8> {
        std::fs::read(self.folder.join(".lake/build/lib/lean/Small").join(file)).unwrap()
    }

    /// Lake finds nothing to do, and Lean can read the files.
    fn assert_finished(&self) {
        let output = self.command("lake").args(["build", "--no-build"]).output().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stdout));
        let text = "import Small.Leaf\nimport Small.Old\n#check @old\n#print axioms three_eq\n";
        self.write("use.lean", text);
        let output = self.command("lake").args(["env", "lean", "use.lean"]).output().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stdout));
    }
}

impl Drop for Worktree {
    fn drop(&mut self) {
        let _ = self.command(env!("CARGO_BIN_EXE_loial")).arg("stop").output();
    }
}

fn read(output: &Output) -> ((i32, u64, u64), String) {
    let text = String::from_utf8_lossy(&output.stdout).into_owned() + &String::from_utf8_lossy(&output.stderr);
    eprintln!("{text}");
    let answer: Value = serde_json::from_slice(&output.stdout).unwrap();
    let number = |field: &str| answer[field].as_u64().unwrap();
    ((output.status.code().unwrap(), number("built"), number("fromStore")), text)
}

fn all_files(folder: &Path, found: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(folder).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() { all_files(&path, found) } else { found.push(path) }
    }
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn another_worktree_takes_finished_files() {
    let worktrees = Worktrees::new("take");
    let (first, second) = (worktrees.add("first", json!({})), worktrees.add("second", json!({})));
    assert_eq!(first.build(&[]), (0, 4, 0));
    let output = second.build_command(&[]).output().unwrap();
    let (counts, text) = read(&output);
    assert_eq!(counts, (0, 0, 4));
    // Nothing is checked, so no file needs a worker.
    assert!(text.contains("\"checkedByLean\":0"));
    second.assert_finished();
    worktrees.assert_tidy();
    // Everything is the same, also the records that Lake reads, except for the folder in them.
    let mut files = Vec::new();
    all_files(&first.folder.join(".lake/build/lib"), &mut files);
    all_files(&first.folder.join(".lake/build/ir"), &mut files);
    all_files(&first.folder.join(".lake/build/loial/recordings"), &mut files);
    assert!(files.len() > 40);
    for file in files {
        let other = second.folder.join(file.strip_prefix(&first.folder).unwrap());
        let (one, other) = (std::fs::read(&file).unwrap(), std::fs::read(other).unwrap());
        let is_record = file.extension().is_some_and(|extension| extension == "trace");
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).replace("/first/", "/second/");
        assert!(if is_record { text(&one) == text(&other) } else { one == other }, "{} differs", file.display());
    }
    assert_eq!(second.build(&[]), (0, 0, 0));
    // The worktrees are independent from now on, and the recordings came along.
    let before = first.compiled("Leaf.olean");
    let leaf = FILES[2].1.replace("theorem uses", "theorem more : three = 3 := by simp [three]\n\ntheorem uses");
    second.write_module("Leaf", &leaf);
    let answer = second.build_command(&["Small/Leaf.lean"]).output().unwrap();
    let (counts, text) = read(&answer);
    assert_eq!(counts, (0, 1, 0));
    assert!(text.contains("\"replayed\":1"));
    assert!(first.compiled("Leaf.olean") == before);
    // The first one can take it back, also in a process that stays.
    first.write_module("Leaf", &leaf);
    assert_eq!(first.build(&["Small/Leaf.lean"]), (0, 0, 1));
    first.assert_finished();
}

/// For landings: everything is checked in this worktree, and the others get it.
#[test]
#[ignore = "needs Lean and a built worker"]
fn some_builds_take_nothing() {
    let worktrees = Worktrees::new("modes");
    let first = worktrees.add("first", json!({}));
    assert_eq!(first.build(&[]), (0, 4, 0));
    let count = worktrees.entries().len();
    let fresh = worktrees.add("fresh", json!({}));
    assert_eq!(fresh.build(&["--fresh"]), (0, 4, 0));
    let writes = worktrees.add("writes", json!({"store": "write"}));
    assert_eq!(writes.build(&[]), (0, 4, 0));
    let landing = worktrees.add("landing", json!({"store_only_write": [worktrees.folder.join("landing")]}));
    let mut command = landing.build_command(&[]);
    assert_eq!(read(&command.env("LOIAL_STORE", "on").output().unwrap()).0, (0, 4, 0));
    assert_eq!(worktrees.entries().len(), count);
    // What it adds is there for others.
    let base = FILES[0].1.replace(":= 3", ":= 3\n\ndef four : Nat := 4");
    landing.write_module("Base", &base);
    assert_eq!(landing.build(&[]), (0, 4, 0));
    first.write_module("Base", &base);
    assert_eq!(first.build(&["Small/Middle.lean"]), (0, 0, 2));
    let off = worktrees.add("off", json!({}));
    // The process that stays was started without the variable.
    assert_eq!(off.build(&["Small/Base.lean"]), (0, 0, 1));
    let mut command = off.build_command(&["Small/Middle.lean"]);
    assert_eq!(read(&command.env("LOIAL_STORE", "off").output().unwrap()).0, (0, 1, 0));
    let mut command = off.build_command(&[]);
    let output = command.env("LOIAL_STORE", "none").output().unwrap();
    assert_eq!(output.status.code(), Some(2), "{}", String::from_utf8_lossy(&output.stderr));
}

/// Whatever is wrong with an entry, the file is checked, and the entry is replaced.
#[test]
#[ignore = "needs Lean and a built worker"]
fn damaged_entries_are_noticed() {
    let worktrees = Worktrees::new("damage");
    let first = worktrees.add("first", json!({}));
    assert_eq!(first.build(&[]), (0, 4, 0));
    let expected = first.compiled("Middle.olean");
    let flip = |path: &Path| {
        let mut content = std::fs::read(path).unwrap();
        let middle = content.len() / 2;
        content[middle] ^= 1;
        std::fs::write(path, content).unwrap();
    };
    let shorten = |path: &Path| {
        let content = std::fs::read(path).unwrap();
        std::fs::write(path, &content[..content.len() / 2]).unwrap();
    };
    let exchange = |path: &Path| {
        // Complete and undamaged, but of another file.
        let other = std::fs::read(worktrees.entry("Old").join(path.file_name().unwrap())).unwrap();
        std::fs::write(path, other).unwrap();
    };
    let remove = |path: &Path| std::fs::remove_file(path).unwrap();
    let empty = |path: &Path| std::fs::write(path, "").unwrap();
    #[allow(clippy::type_complexity)]
    let damages: [(&str, &dyn Fn(&Path)); 14] = [
        ("M.olean", &flip),
        ("M.olean", &shorten),
        ("M.olean", &exchange),
        ("M.olean", &remove),
        ("M.olean.private", &flip),
        ("M.olean.server", &empty),
        ("M.ir", &remove),
        ("M.ilean", &flip),
        ("M.c", &flip),
        ("M.cbor", &flip),
        ("entry", &flip),
        ("entry", &shorten),
        ("entry", &exchange),
        ("entry", &empty),
    ];
    for (number, (file, damage)) in damages.into_iter().enumerate() {
        damage(&worktrees.entry("Middle").join(file));
        let other = worktrees.add(&format!("other{number}"), json!({}));
        let (counts, text) = read(&other.build_command(&[]).output().unwrap());
        assert_eq!(counts, (0, 1, 3), "{file}, {number}");
        assert!(text.contains("isn't usable"), "{file}, {number}");
        assert!(other.compiled("Middle.olean") == expected);
        other.assert_finished();
        worktrees.assert_tidy();
        // The entry is a good one again.
        let last = worktrees.add(&format!("last{number}"), json!({}));
        assert_eq!(last.build(&[]), (0, 0, 4), "{file}, {number}");
    }
    // A build that was killed on its way leaves something that nobody finds.
    let entry = worktrees.entry("Middle");
    std::fs::rename(&entry, worktrees.store().join("new/1-0")).unwrap();
    let after = worktrees.add("after", json!({}));
    assert_eq!(after.build(&[]), (0, 1, 3));
    // An entry without its description stands for nothing, but doesn't stay in the way.
    std::fs::remove_file(worktrees.entry("Middle").join("entry")).unwrap();
    assert_eq!(worktrees.add("without", json!({})).build(&[]), (0, 1, 3));
    assert_eq!(worktrees.add("again", json!({})).build(&[]), (0, 0, 4));
}

/// What isn't in Lake's key, but can change what a build makes or accepts.
#[test]
#[ignore = "needs Lean and a built worker"]
fn other_circumstances_have_other_entries() {
    let worktrees = Worktrees::new("key");
    assert_eq!(worktrees.add("first", json!({})).build(&[]), (0, 4, 0));
    let copy = worktrees.folder.join("another-worker");
    std::fs::copy(worker_path(), &copy).unwrap();
    assert_eq!(worktrees.add("worker", json!({"worker": copy})).build(&[]), (0, 4, 0));
    let project = worktrees.add("arguments", json!({}));
    project.write("loial.json", "{\"arguments\": [\"-DmaxHeartbeats=100000\"]}");
    assert_eq!(project.build(&[]), (0, 4, 0));
    let project = worktrees.add("weak", json!({}));
    let lakefile = std::fs::read_to_string(project.folder.join("lakefile.toml")).unwrap();
    project.write("lakefile.toml", &(lakefile.clone() + "weakLeanArgs = [\"-DmaxHeartbeats=100000\"]\n"));
    assert_eq!(project.build(&[]), (0, 4, 0));
    let project = worktrees.add("options", json!({}));
    project.write("lakefile.toml", &lakefile.replace("unusedVariables = true", "unusedVariables = false"));
    assert_eq!(project.build(&[]), (0, 4, 0));
    assert_eq!(worktrees.add("searches", json!({})).build(&["--recordings", "searches"]), (0, 4, 0));
    // The same text under another name is another file.
    let project = worktrees.add("name", json!({}));
    project.write_module("Second", FILES[0].1);
    assert_eq!(project.build(&["Small/Second.lean", "Small/Base.lean"]), (0, 1, 1));
}

/// Lake's key doesn't say which other files were read.
#[test]
#[ignore = "needs Lean and a built worker"]
fn files_that_read_others_are_not_shared() {
    let worktrees = Worktrees::new("read");
    let reads =
        "import Lean\nmacro \"content\" : term => `(include_str \"note.txt\")\n\ndef one := include_str \"note.txt\"\n";
    // The text of this one doesn't show that it reads something.
    let hidden = "import Small.Reads\n\ndef two := content\n\ntheorem two_eq : two = \"first\" := by decide +kernel\n";
    let add = |name: &str| {
        let worktree = worktrees.add(name, json!({}));
        worktree.write_module("Reads", reads);
        worktree.write_module("Hidden", hidden);
        worktree.write("Small/note.txt", name);
        worktree
    };
    let (first, second) = (add("first"), add("second"));
    assert_eq!(first.build(&["Small/Hidden.lean"]), (0, 2, 0));
    assert_eq!(second.build(&["Small/Hidden.lean"]), (1, 1, 0));
    second.write_module("Hidden", &hidden.replace("\"first\"", "\"second\""));
    assert_eq!(second.build(&["Small/Hidden.lean"]), (0, 1, 0));
    assert!(worktrees.entries().is_empty());
}

/// An entry says that Lean has built the file, and nothing about axioms. Each worktree decides about these itself.
#[test]
#[ignore = "needs Lean and a built worker"]
fn what_isnt_proved_is_refused_in_each_worktree() {
    let worktrees = Worktrees::new("sorry");
    let add = |name: &str| {
        let worktree = worktrees.add(name, json!({}));
        worktree.write_module("Leaf", "theorem wrong : 1 = 2 := sorry\n");
        worktree.write_module("Old", "axiom trusted : 1 = 2\n\ntheorem also : 2 = 1 := trusted.symm\n");
        worktree
    };
    let (first, second, third) = (add("first"), add("second"), add("third"));
    assert_eq!(first.build(&["Small/Leaf.lean"]), (1, 1, 0));
    assert_eq!(second.build(&["Small/Leaf.lean"]), (1, 0, 1));
    first.write("loial.json", "{\"axioms\": [\"trusted\"]}");
    assert_eq!(first.build(&["Small/Old.lean"]), (0, 1, 0));
    assert_eq!(third.build(&["Small/Old.lean"]), (1, 0, 1));
    // A file with an error is in no store.
    second.write_module("Middle", "theorem wrong : 1 = 2 := rfl\n");
    third.write_module("Middle", "theorem wrong : 1 = 2 := rfl\n");
    assert_eq!(second.build(&["Small/Middle.lean"]), (1, 0, 0));
    assert_eq!(third.build(&["Small/Middle.lean"]), (1, 0, 0));
}

/// A replayed proof has no helpers such as `nested._simp_1_1`, and an entry says so.
#[test]
#[ignore = "needs Lean and a built worker"]
fn replays_in_the_store_are_known_as_such() {
    let worktrees = Worktrees::new("replays");
    let middle = FILES[1].1.replace("module\n\npublic import", "import").replace("public section\n\n", "");
    let base = format!("{}\ndef more : Nat := 1\n", FILES[0].1);
    let first = worktrees.add("first", json!({}));
    first.write_module("Middle", &middle);
    assert_eq!(first.build(&["Small/Middle.lean"]), (0, 2, 0));
    first.write_module("Base", &base);
    let (counts, text) = read(&first.build_command(&["Small/Middle.lean"]).output().unwrap());
    assert_eq!(counts, (0, 2, 0));
    assert!(!text.contains("\"replayed\":0"));
    let second = worktrees.add("second", json!({}));
    second.write_module("Middle", &middle);
    second.write_module("Base", &base);
    assert_eq!(second.build(&["Small/Middle.lean"]), (0, 0, 2));
    second.write_module("Leaf", "import Small.Middle\n\ntheorem nested._simp_1_1 : True := trivial\n");
    let (counts, text) = read(&second.build_command(&["Small/Leaf.lean"]).output().unwrap());
    assert_eq!((counts.0, counts.2), (1, 0));
    assert!(text.contains("has already been declared"));
    assert!(!second.command("lake").args(["build", "Small.Leaf"]).output().unwrap().status.success());
    // `--fresh` doesn't leave a replayed file from the store as it is either.
    let third = worktrees.add("third", json!({}));
    third.write_module("Middle", &middle);
    third.write_module("Base", &base);
    assert_eq!(third.build(&["Small/Middle.lean"]), (0, 0, 2));
    assert_eq!(third.build(&["--fresh", "Small/Middle.lean"]).1, 1);
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn several_builds_can_use_the_store_at_once() {
    let worktrees = Worktrees::new("together");
    for round in 0..3 {
        let all: Vec<Worktree> = (0..3).map(|number| worktrees.add(&format!("{round}{number}"), json!({}))).collect();
        for worktree in &all {
            let more = format!("{}\n@[expose] def round : Nat := {round}\n", FILES[0].1);
            worktree.write_module("Base", &more);
        }
        let start = |worktree: &Worktree| {
            let mut command = worktree.build_command(&[]);
            command.stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped()).spawn().unwrap()
        };
        let running: Vec<_> = all.iter().map(start).collect();
        for process in running {
            let ((code, built, taken), text) = read(&process.wait_with_output().unwrap());
            assert_eq!((code, built + taken), (0, 4));
            assert!(!text.contains("isn't usable"));
        }
        all.iter().for_each(Worktree::assert_finished);
        assert_eq!(worktrees.entries().len(), 4 * (round + 1));
        worktrees.assert_tidy();
    }
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn the_store_keeps_its_limit() {
    let worktrees = Worktrees::new("limit");
    assert_eq!(worktrees.add("first", json!({"store_megabytes": 0})).build(&[]), (0, 4, 0));
    assert!(worktrees.entries().is_empty());
    worktrees.assert_tidy();
    assert_eq!(worktrees.add("second", json!({})).build(&[]), (0, 4, 0));
    assert_eq!(worktrees.entries().len(), 4);
}
