//! The files that all worktrees share: what a worktree takes from there has to be what it would build itself.
//!
//! This needs a built worker, and `lean` and `lake` on the path: `cargo test --test store -- --ignored`.

mod common;

use common::worker_path;
use common::worktrees::{FILES, Worktree, Worktrees, read};
use loial::build::{Asker, BuildRequest, Kept, Targets, build};
use loial::experiment::Recorded;
use loial::install::EarlierWorkers;
use loial::machine_settings::MachineSettings;
use loial::notes::read_notes;
use loial::settings::Settings;
use loial::store::StoreMode;
use serde_json::json;
use std::path::{Path, PathBuf};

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
    let writes = worktrees.add("writes", json!({"store": {"mode": "write_only"}}));
    assert_eq!(writes.build(&[]), (0, 4, 0));
    let landing =
        worktrees.add("landing", json!({"store": {"write_only_worktrees": [worktrees.folder.join("landing")]}}));
    let mut command = landing.build_command(&[]);
    assert_eq!(read(&command.env("LOIAL_STORE", "on").output().unwrap()).0, (0, 4, 0));
    assert_eq!(worktrees.entries().len(), count);
    // What it adds is there for others.
    let base = FILES[0].1.replace(":= 3", ":= 3\n\ndef four : Nat := 4");
    landing.write_module("Base", &base);
    assert_eq!(landing.build(&[]), (0, 4, 0));
    first.write_module("Base", &base);
    assert_eq!(first.build(&["Small/Middle.lean"]), (0, 0, 2));
    // The process that stays builds chosen files, and gets the mode with each request.
    for arguments in [&["Small/Base.lean"][..], &["Small/Base.lean", "--fresh"]] {
        let landing = worktrees.add(&format!("landing{}", arguments.len()), json!({}));
        let mut command = landing.build_command(arguments);
        let mode = if arguments.len() == 1 { "write_only" } else { "on" };
        assert_eq!(read(&command.env("LOIAL_STORE", mode).output().unwrap()).0, (0, 1, 0));
    }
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
    assert_eq!(worktrees.add("worker", json!({"worker": {"program": copy}})).build(&[]), (0, 4, 0));
    let project = worktrees.add("arguments", json!({}));
    project.write("loial.toml", "lean_arguments = [\"-DmaxHeartbeats=100000\"]");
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

/// Files that an earlier version of the worker has checked count only if somebody has decided that for the current version, and
/// they never become files that the current one has checked.
#[test]
#[ignore = "needs Lean and a built worker"]
fn entries_of_named_earlier_workers_count() {
    let worktrees = Worktrees::new("earlier");
    // A chosen worker has its path in its version, so each copy is a version of its own.
    let worker = |name: &str| {
        let copy = worktrees.folder.join(name);
        std::fs::copy(worker_path(), &copy).unwrap();
        copy
    };
    let old = worker("old");
    // This process is no `loial` that could start a server.
    let file = worktrees.add("settings", json!({"server": {"enabled": false}})).settings.clone();
    let machine = MachineSettings::from_file(Some(file), true).unwrap();
    let settings = Settings::with_machine(&worktrees.folder, Some("2"), &machine).unwrap();
    let version = |path: &Path| Settings { worker: Some(path.into()), ..settings.clone() }.worker_version();
    // How many files were built, how many came from the store, and which versions have checked them, by the notes and the log.
    let build_with = |name: &str, worker: &Path, earlier_workers: EarlierWorkers| {
        let worktree = worktrees.add(name, json!({"worker": {"program": worker}}));
        let settings = Settings {
            worker: Some(worker.into()),
            store: StoreMode::On,
            store_folder: Some(worktrees.store()),
            usage_folder: Some(worktrees.shares()),
            earlier_workers,
            ..settings.clone()
        };
        let request = BuildRequest {
            root: worktree.folder.clone(),
            targets: Targets::Default,
            importers: false,
            recordings: Recorded::choose(None).unwrap(),
            recordings_from: None,
            fresh: false,
            settings,
        };
        let asker = Asker { say: &|line| eprintln!("{line}"), stop_reason: &|| None };
        let summary = build(&request, &mut Kept::default(), &asker).unwrap();
        assert!(summary.unfinished.is_empty());
        let notes: Vec<String> = read_notes(&worktree.folder).into_values().map(|note| note.checked_by).collect();
        assert_eq!(notes.len(), 4);
        let log = std::fs::read_to_string(worktree.folder.join(".lake/build/loial/log.jsonl")).unwrap();
        let entries = log.lines().map(|line| serde_json::from_str::<serde_json::Value>(line).unwrap());
        let taken: Vec<String> = entries.filter_map(|entry| entry["checkedBy"].as_str().map(String::from)).collect();
        (summary.built, summary.from_store, notes, taken)
    };
    let all_by = |worker: &Path| vec![version(worker); 4];
    let decided = |decided_for: &Path, earlier: &Path| EarlierWorkers {
        decided_for: version(decided_for),
        versions: vec![version(earlier)],
    };
    let none = EarlierWorkers::default;
    assert_eq!(build_with("first", &old, none()), (4, 0, all_by(&old), vec![]));
    // The list names the version.
    let new = worker("new");
    assert_eq!(build_with("listed", &new, decided(&new, &old)), (0, 4, all_by(&old), all_by(&old)));
    // That has made no entries for the new version, and without a list, there is none to take.
    assert_eq!(worktrees.entries().len(), 4);
    assert_eq!(build_with("unlisted", &new, none()), (4, 0, all_by(&new), vec![]));
    assert_eq!(worktrees.entries().len(), 8);
    // An entry of the current version is taken first.
    assert_eq!(build_with("both", &new, decided(&new, &old)), (0, 4, all_by(&new), all_by(&new)));
    // The list names another version, or it was decided for another one.
    let newer = worker("newer");
    assert_eq!(build_with("other", &newer, decided(&newer, &worker("unknown"))), (4, 0, all_by(&newer), vec![]));
    let newest = worker("newest");
    assert_eq!(build_with("later", &newest, decided(&new, &old)), (4, 0, all_by(&newest), vec![]));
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
    first.write("loial.toml", "allowed_axioms = [\"trusted\"]");
    assert_eq!(first.build(&["Small/Old.lean"]), (0, 1, 0));
    assert_eq!(third.build(&["Small/Old.lean"]), (1, 0, 1));
    // A file with an error is in no store.
    second.write_module("Middle", "theorem wrong : 1 = 2 := rfl\n");
    third.write_module("Middle", "theorem wrong : 1 = 2 := rfl\n");
    assert_eq!(second.build(&["Small/Middle.lean"]), (1, 0, 0));
    assert_eq!(third.build(&["Small/Middle.lean"]), (1, 0, 0));
}

/// What was found out about axioms once isn't looked for again, but only if the text that says so isn't damaged.
#[test]
#[ignore = "needs Lean and a built worker"]
fn worktrees_share_what_they_know_about_axioms() {
    let worktrees = Worktrees::new("findings");
    let add = |name: &str| {
        let worktree = worktrees.add(name, json!({}));
        worktree.write_module("Leaf", "theorem wrong : 1 = 2 := sorry\n");
        worktree
    };
    let (first, second, third) = (add("first"), add("second"), add("third"));
    assert_eq!(first.build(&["Small/Leaf.lean"]), (1, 1, 0));
    let entries = std::fs::read_dir(worktrees.store()).unwrap().map(|entry| entry.unwrap().path());
    let shared = entries.filter(|path| path.extension().is_some_and(|extension| extension == "json"));
    let shared: Vec<PathBuf> = shared.collect();
    assert_eq!(shared.len(), 1);
    let text = std::fs::read_to_string(&shared[0]).unwrap();
    assert!(text.contains("sorryAx"));
    assert_eq!(second.build(&["Small/Leaf.lean"]), (1, 0, 1));
    assert_eq!(std::fs::read_to_string(&shared[0]).unwrap(), text);
    // Without the right checksum, it says nothing.
    let (hash, known) = text.split_once('\n').unwrap();
    let mut known: serde_json::Value = serde_json::from_str(known).unwrap();
    known.as_object_mut().unwrap().values_mut().for_each(|found| *found = json!([]));
    std::fs::write(&shared[0], format!("{hash}\n{known}")).unwrap();
    assert_eq!(third.build(&["Small/Leaf.lean"]), (1, 0, 1));
    assert_eq!(std::fs::read_to_string(&shared[0]).unwrap(), text);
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
    assert_eq!(worktrees.add("first", json!({"store": {"max_size": "0GB"}})).build(&[]), (0, 4, 0));
    assert!(worktrees.entries().is_empty());
    worktrees.assert_tidy();
    assert_eq!(worktrees.add("second", json!({})).build(&[]), (0, 4, 0));
    assert_eq!(worktrees.entries().len(), 4);
}
