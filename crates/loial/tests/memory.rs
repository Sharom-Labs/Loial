//! Whether everything that Loial runs together gives memory back, and still finishes its work with very little.

mod common;

use common::server::{Folder, pgrep, servers};
use common::settings::settings;
use loial::usage::usage_of;
use serde_json::{Value, json};
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const PROGRAM: &str = env!("CARGO_BIN_EXE_loial");

fn new(name: &str, more: Value) -> Folder {
    let folder = Folder::new(name);
    set(&folder, &more);
    folder
}

fn set(folder: &Folder, more: &Value) {
    let mut all = json!({"server": {"enabled": true}, "limits": {"cores": 3}});
    for (table, entries) in more.as_object().unwrap() {
        entries.as_object().unwrap().iter().for_each(|(key, value)| all[table][key] = value.clone());
    }
    std::fs::write(folder.0.join("settings.toml"), settings(&folder.0.join("builds"), &all)).unwrap();
}

/// The workers of the only server.
fn workers() -> Vec<u32> {
    let [server] = servers(PROGRAM)[..] else { panic!("not one server: {:?}", servers(PROGRAM)) };
    pgrep(&["-P", &server.to_string()])
}

fn wait_for(what: &str, seconds: u64, condition: impl Fn() -> bool) {
    let start = Instant::now();
    while !condition() {
        assert!(start.elapsed() < Duration::from_secs(seconds), "{what}");
        std::thread::sleep(Duration::from_millis(100));
    }
}

/// Runs a command to its end, and returns its exit code and what it has written.
fn run(folder: &Folder, root: &Path, arguments: &[&str]) -> (i32, String) {
    let output = |name: &str| std::fs::File::create(folder.0.join(name)).unwrap();
    let mut command: Command = folder.loial(root, arguments);
    let code = command.stdout(output("out")).stderr(output("err")).status().unwrap().code().unwrap();
    let read = |name: &str| std::fs::read_to_string(folder.0.join(name)).unwrap();
    (code, read("out") + &read("err"))
}

/// No limit can be too small for a job: it says so, and goes on.
#[test]
#[ignore = "needs Lean and a built worker"]
fn everything_finishes_with_far_too_little_memory() {
    let folder = new("little", json!({"limits": {"memory": "50MB"}}));
    let root = folder.add("one", 4);
    let (code, output) = run(&folder, &root, &["build", "-j", "3"]);
    assert_eq!(code, 0, "{output}");
    // Which one depends on time: the first is only said if the memory is measured while one file runs, and these are done quickly.
    let says = ["a single file needs more memory than the limit", "MB of memory are left for this build"];
    assert!(says.iter().any(|text| output.contains(text)), "{output}");
    let file = root.join("P/F1.lean");
    let text = std::fs::read_to_string(&file).unwrap();
    for (addition, expected) in
        [("theorem new : 1 + 1 = 2 := by simp\n", 0), ("theorem new : 1 + 1 = 3 := by simp\n", 1), ("", 0)]
    {
        std::fs::write(&file, format!("{text}{addition}")).unwrap();
        let (code, output) = run(&folder, &root, &["check", "P/F1.lean"]);
        assert_eq!(code, expected, "{output}");
    }
    let (code, output) = run(&folder, &root, &["build", "P/F1.lean", "P/F2.lean"]);
    assert_eq!(code, 0, "{output}");
    // Nothing runs, and nothing idle fits the limit.
    wait_for("the idle workers are still there", 20, || workers().is_empty());
}

/// What is idle gives way when a build needs the memory, and not before.
#[test]
#[ignore = "needs Lean and a built worker"]
fn idle_workers_give_way_to_a_build() {
    let folder = new("idle", json!({"limits": {"memory": "2GB"}}));
    let (one, two) = (folder.add("one", 1), folder.add("two", 1));
    assert_eq!(run(&folder, &one, &["check", "P/F0.lean"]).0, 0);
    std::thread::sleep(Duration::from_secs(5));
    let [worker] = workers()[..] else { panic!("{:?}", workers()) };
    // Another build says that it uses nearly everything, as a process of its own does.
    let mut share = loial::share::Share::claim(&folder.0.join("builds"), 2000 << 20).unwrap();
    share.limit(1990 << 20);
    wait_for("the idle worker is still there", 20, || workers().is_empty());
    wait_for("the ended worker is never collected", 5, || usage_of(worker).is_err());
    // A check works nevertheless.
    assert_eq!(run(&folder, &two, &["check", "P/F0.lean"]).0, 0);
    drop(share);
    assert_eq!(run(&folder, &one, &["check", "P/F0.lean"]).0, 0);
    std::thread::sleep(Duration::from_secs(5));
    assert_eq!(workers().len(), 1);
}

/// Two builds and checks under pressure still give the right answers.
#[test]
#[ignore = "needs Lean and a built worker"]
fn work_goes_on_while_the_system_is_short_of_memory() {
    for level in ["some", "high"] {
        let folder = new(level, json!({}));
        let (one, two) = (folder.add("one", 4), folder.add("two", 1));
        let mut build = folder.loial(&one, &["build"]).env("LOIAL_TEST_PRESSURE", level).spawn().unwrap();
        let check = folder.loial(&two, &["check", "P/F0.lean"]).env("LOIAL_TEST_PRESSURE", level).status().unwrap();
        assert!(check.success(), "{level}");
        assert!(build.wait().unwrap().success(), "{level}");
        if level == "high" {
            wait_for("the idle worker is still there", 60, || workers().is_empty());
        }
    }
}

/// Without any command, a server ends when its program is replaced, and when nobody has asked for the time in the settings.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_server_ends_by_itself() {
    let folder = new("end", json!({"server": {"stop_after_idle": "1min"}}));
    let root = folder.add("one", 1);
    let program = folder.0.join("loial");
    let start = |text: &str| {
        // A new file, as an installation makes it.
        let new = folder.0.join("new");
        std::fs::copy(PROGRAM, &new).unwrap();
        std::fs::rename(&new, &program).unwrap();
        let mut command = Command::new(&program);
        command.args(["check", "P/F0.lean"]).current_dir(&root).env("TMPDIR", &folder.0);
        command.env("LOIAL_SETTINGS", folder.0.join("settings.toml")).env_remove("LOIAL_SERVER");
        assert!(command.output().unwrap().status.success(), "{text}");
        assert_eq!(servers(program.to_str().unwrap()).len(), 1, "{text}");
    };
    start("first");
    std::thread::sleep(Duration::from_secs(5));
    assert_eq!(servers(program.to_str().unwrap()).len(), 1, "it has ended too early");
    std::fs::copy(PROGRAM, folder.0.join("new")).unwrap();
    std::fs::rename(folder.0.join("new"), &program).unwrap();
    wait_for("the old program still runs", 10, || servers(program.to_str().unwrap()).is_empty());
    start("second");
    let since = Instant::now();
    wait_for("it is still there after its idle time", 90, || servers(program.to_str().unwrap()).is_empty());
    assert!(since.elapsed() > Duration::from_secs(55), "{:?}", since.elapsed());
}

/// Neither a command nor the server guesses what was meant.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_mistake_in_the_settings_is_told_by_the_next_command() {
    let folder = new("wrong", json!({}));
    let root = folder.add("one", 1);
    let check = || {
        let output = folder.loial(&root, &["check", "P/F0.lean"]).stdout(Stdio::piped()).output().unwrap();
        (output.status.code(), String::from_utf8(output.stdout).unwrap())
    };
    assert_eq!(check().0, Some(0));
    let first = servers(PROGRAM);
    assert_eq!(first.len(), 1);
    for wrong in [json!({"limits": {"core": 2}}), json!({"limits": {"memory": 12}}), json!({"limit": {"cores": 2}})] {
        set(&folder, &wrong);
        // The server looks at the file each second.
        std::thread::sleep(Duration::from_secs(2));
        let (code, output) = check();
        assert!(code == Some(2) && output.contains("settings.toml, line "), "{output}");
        assert!(output.contains("goes on with the earlier settings"), "{output}");
        assert_eq!(servers(PROGRAM), first);
    }
    set(&folder, &json!({"limits": {"cores": 2}}));
    let (code, output) = check();
    assert_eq!(code, Some(0), "{output}");
    assert_eq!(servers(PROGRAM), first);
    let output = folder.loial(&root, &["settings"]).stdout(Stdio::piped()).output().unwrap();
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.lines().any(|line| line.starts_with("cores = 2 ") && line.contains("(from the file)")), "{text}");
}
