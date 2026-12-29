//! Commands do their work also if the server can't be used, and say so. It needs a built worker, `lean`, and `lake`.

mod common;

use common::server::{Folder, pgrep, servers};
use common::settings::settings;
use serde_json::json;
use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const PROGRAM: &str = env!("CARGO_BIN_EXE_loial");

fn new(name: &str) -> Folder {
    let folder = Folder::new(name);
    let more = json!({"server": {"enabled": true}, "limits": {"cores": 2}});
    std::fs::write(folder.0.join("settings.toml"), settings(&folder.0.join("builds"), &more)).unwrap();
    folder
}

/// The exit code, the answer, and what was said on the way.
fn read(command: &mut Command) -> (i32, String, String) {
    let output = command.stdout(Stdio::piped()).stderr(Stdio::piped()).output().unwrap();
    let text = |bytes| String::from_utf8(bytes).unwrap();
    (output.status.code().unwrap(), text(output.stdout), text(output.stderr))
}

fn send(process: u32, signal: i32) {
    // SAFETY: this only sends a signal to a process that a test has started.
    assert_eq!(unsafe { libc::kill(process as i32, signal) }, 0);
}

fn server() -> u32 {
    let [server] = servers(PROGRAM)[..] else { panic!("not one server: {:?}", servers(PROGRAM)) };
    server
}

const RIGHT: &str = "module\n\ntheorem small : 1 + 1 = 2 := by decide\n";
const WRONG: &str = "module\n\ntheorem small : 1 + 1 = 3 := by decide\n";

/// Checks and builds come to the right results, with one line about the server for each.
fn expect_all(folder: &Folder, root: &Path) {
    let run = |text: &str, arguments: &[&str], code: i32| {
        std::fs::write(root.join("P/F0.lean"), text).unwrap();
        let (found, output, said) = read(&mut folder.loial(root, arguments));
        assert_eq!(found, code, "{arguments:?}\n{output}\n{said}");
        assert_eq!(said.matches("the server can't be used").count(), 1, "{arguments:?}\n{said}");
    };
    for (text, code) in [(RIGHT, 0), (WRONG, 1)] {
        run(text, &["check", "P/F0.lean"], code);
        run(text, &["build", "P/F0.lean"], code);
        run(text, &["build"], code);
    }
    assert!(servers(PROGRAM).is_empty());
    let left = std::fs::read_dir(&folder.0).unwrap().flatten().map(|entry| entry.file_name());
    let left: Vec<_> = left.filter(|name| name.to_string_lossy().starts_with("loial-alone")).collect();
    assert!(left.is_empty(), "{left:?}");
}

/// Somebody else has a folder with this name, or can read it.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_place_for_sockets_that_isnt_private_isnt_used() {
    let folder = new("public");
    let root = folder.add("one", 1);
    // SAFETY: this only reads a number of the process.
    let place = folder.0.join(format!("loial-{}", unsafe { libc::getuid() }));
    std::fs::DirBuilder::new().mode(0o755).create(&place).unwrap();
    std::fs::set_permissions(&place, std::fs::Permissions::from_mode(0o755)).unwrap();
    expect_all(&folder, &root);
    // A fresh check would have had a process of its own.
    std::fs::write(root.join("P/F0.lean"), RIGHT).unwrap();
    let (code, output, said) = read(&mut folder.loial(&root, &["check", "--fresh", "P/F0.lean"]));
    assert!(code == 0 && said.contains("the background process can't be used"), "{output}\n{said}");
}

/// The program that is to become the server ends at once.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_server_that_cant_start_is_no_reason_to_wait() {
    let folder = new("locked");
    let root = folder.add("one", 1);
    // SAFETY: this only reads a number of the process.
    let place = folder.0.join(format!("loial-{}", unsafe { libc::getuid() }));
    std::fs::DirBuilder::new().mode(0o500).create(&place).unwrap();
    let start = Instant::now();
    expect_all(&folder, &root);
    eprintln!("six commands took {:.1?}", start.elapsed());
    std::fs::set_permissions(&place, std::fs::Permissions::from_mode(0o700)).unwrap();
}

/// A server that stands still doesn't answer, and one that is killed ends in the middle.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_server_that_fails_is_replaced_by_the_command() {
    let folder = new("fails");
    let root = folder.add("one", 2);
    std::fs::write(root.join("P/F0.lean"), RIGHT).unwrap();
    let (code, _, said) = read(&mut folder.loial(&root, &["check", "P/F0.lean"]));
    assert!(code == 0 && said.contains("started a server"), "{said}");
    let first = server();
    let (code, _, said) = read(&mut folder.loial(&root, &["check", "P/F0.lean"]));
    assert!(code == 0 && !said.contains("server"), "{said}");
    send(first, libc::SIGSTOP);
    let start = Instant::now();
    let (code, _, said) = read(&mut folder.loial(&root, &["check", "P/F0.lean"]));
    assert!(code == 0 && said.contains("can't be used") && said.contains("doesn't answer"), "{said}");
    eprintln!("beside a server that stands still: {:.1?}", start.elapsed());
    std::fs::write(root.join("P/F0.lean"), WRONG).unwrap();
    assert_eq!(read(&mut folder.loial(&root, &["check", "P/F0.lean"])).0, 1);
    send(first, libc::SIGCONT);
    std::fs::write(root.join("P/F0.lean"), RIGHT).unwrap();
    assert_eq!(read(&mut folder.loial(&root, &["check", "P/F0.lean"])).0, 0);
    assert_eq!(server(), first);

    for arguments in [["check", "P/F1.lean"], ["build", "P/F1.lean"]] {
        let mut command = folder.loial(&root, &arguments);
        let child = command.stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        // The whole check can take only a second.
        std::thread::sleep(Duration::from_millis(400));
        send(server(), libc::SIGKILL);
        let output = child.wait_with_output().unwrap();
        let said = String::from_utf8(output.stderr).unwrap();
        assert!(output.status.success() && said.contains("ended before its answer"), "{arguments:?}\n{said}");
        // The next command starts a new one.
        std::fs::write(root.join("P/F0.lean"), RIGHT).unwrap();
        assert_eq!(read(&mut folder.loial(&root, &["check", "P/F0.lean"])).0, 0);
        assert_ne!(server(), first);
    }
}

/// Versions without a common server had a process for each folder, which holds much memory.
#[test]
#[ignore = "needs Lean and a built worker"]
fn the_server_replaces_processes_of_other_versions() {
    let folder = new("older");
    let root = folder.add("one", 1);
    std::fs::write(root.join("P/F0.lean"), RIGHT).unwrap();
    let other = folder.0.join("loial");
    std::fs::copy(PROGRAM, &other).unwrap();
    let mut command = Command::new(&other);
    command.args(["check", "P/F0.lean"]).current_dir(&root).env("TMPDIR", &folder.0);
    command.env("LOIAL_SETTINGS", folder.0.join("settings.toml")).env("LOIAL_SERVER", "off");
    assert_eq!(read(&mut command).0, 0);
    let olds = || pgrep(&["-f", &format!("^{} serve", other.display())]);
    assert_eq!(olds().len(), 1);
    assert_eq!(read(&mut folder.loial(&root, &["check", "P/F0.lean"])).0, 0);
    let start = Instant::now();
    while !olds().is_empty() {
        assert!(start.elapsed() < Duration::from_secs(10), "the old process is still there");
        std::thread::sleep(Duration::from_millis(50));
    }
    server();
}

/// Containers often have no home folder. The worker is given here, because Loial builds one below it.
#[test]
#[ignore = "needs Lean and a built worker"]
fn no_home_folder_is_needed() {
    let folder = new("homeless");
    let root = folder.add("one", 1);
    std::fs::write(root.join("P/F0.lean"), RIGHT).unwrap();
    // Without a home folder, `elan` finds no Lean.
    let output = Command::new("lean").arg("--print-prefix").current_dir(&root).output().unwrap();
    let lean = String::from_utf8(output.stdout).unwrap().trim().to_string() + "/bin";
    let path =
        std::env::join_paths([lean.into()].into_iter().chain(std::env::split_paths(&std::env::var("PATH").unwrap())));
    let path = path.unwrap();
    for arguments in [&["check", "P/F0.lean"][..], &["build"]] {
        let mut command = folder.loial(&root, arguments);
        let (code, output, said) = read(command.env_remove("HOME").env_remove("XDG_CACHE_HOME").env("PATH", &path));
        assert!(code == 0 && !said.contains("can't be used"), "{output}\n{said}");
    }
    assert!(folder.loial(&root, &["stop", "--all"]).status().unwrap().success());
}
