//! Whether two builds and a check together keep to the limit of the server.
//!
//! This counts the threads of the processes from outside, as the system sees them. It needs a built worker, `lean`, and `lake`.

mod common;

use common::{worker_folder, worker_path};
use loial::usage::{busy_threads, usage_of};
use serde_json::json;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

const CORES: usize = 3;

/// Proofs in pieces that keep a core busy for a while, and that Lean can check side by side.
fn slow_file(seed: usize) -> String {
    let mut text = String::from("module\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n");
    for number in 0..6 {
        let parts: Vec<String> = (0..6)
            .map(|piece| 800 + seed + 10 * number + piece)
            .map(|size| format!("(List.range {size}).length = {size}"))
            .collect();
        text.push_str(&format!("theorem t{number} : {} := by\n  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩\n", parts.join(" ∧ ")));
        text.push_str(&"  · decide\n".repeat(parts.len()));
    }
    text
}

struct Folder(PathBuf);

impl Folder {
    fn add(&self, name: &str, files: usize) -> PathBuf {
        let root = self.0.join(name);
        std::fs::create_dir_all(root.join("P")).unwrap();
        std::fs::copy(worker_folder().join("lean-toolchain"), root.join("lean-toolchain")).unwrap();
        let library = "name = \"p\"\ndefaultTargets = [\"P\"]\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n";
        std::fs::write(root.join("lakefile.toml"), library).unwrap();
        for number in 0..files {
            std::fs::write(root.join(format!("P/F{number}.lean")), slow_file(number)).unwrap();
        }
        root
    }

    fn loial(&self, root: &Path, arguments: &[&str]) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_loial"));
        command.args(arguments).current_dir(root).env("TMPDIR", &self.0);
        command.env("LOIAL_SETTINGS", self.0.join("settings.json")).env_remove("LOIAL_JOBS").env_remove("LOIAL_SERVER");
        command.stdout(Stdio::null()).stderr(Stdio::null());
        command
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = self.loial(&self.0, &["stop", "--all"]).status();
        if !std::thread::panicking() {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
}

fn pgrep(arguments: &[&str]) -> Vec<u32> {
    let output = Command::new("pgrep").args(arguments).output().unwrap();
    String::from_utf8(output.stdout).unwrap().lines().filter_map(|id| id.parse().ok()).collect()
}

/// Everything that works for these commands: they, the server, and their workers.
fn processes(commands: &[u32]) -> Vec<u32> {
    let mut all = commands.to_vec();
    all.extend(pgrep(&["-f", &format!("^{} serve$", env!("CARGO_BIN_EXE_loial"))]));
    let parents: Vec<String> = all.iter().map(u32::to_string).collect();
    all.extend(pgrep(&["-P", &parents.join(",")]));
    all
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn two_builds_and_a_check_keep_to_one_limit() {
    let folder = Path::new("/tmp").join(format!("loial-limit-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let folder = Folder(folder.canonicalize().unwrap());
    let settings = json!({
        "worker": worker_path(), "store": "off", "share_folder": folder.0.join("builds"), "server": "on",
        "cores": CORES,
    });
    std::fs::write(folder.0.join("settings.json"), settings.to_string()).unwrap();
    let (one, two, three) = (folder.add("one", 10), folder.add("two", 10), folder.add("three", 1));
    let mut commands: Vec<(&str, Child)> = Vec::new();
    for (name, root) in [("one", &one), ("two", &two)] {
        commands.push((name, folder.loial(root, &["build", "-j", "4"]).spawn().unwrap()));
    }
    let start = Instant::now();
    let mut counts: Vec<(Duration, usize, usize)> = Vec::new();
    // What each process has used, also those that have ended.
    let mut used: HashMap<u32, Duration> = HashMap::new();
    let mut used_by_then: Vec<(Duration, Duration)> = Vec::new();
    let mut known = Vec::new();
    let mut last_look = None;
    let mut check: Option<(Duration, Option<Duration>)> = None;
    loop {
        let now = start.elapsed();
        assert!(now < Duration::from_secs(300), "it takes too long");
        if last_look.is_none_or(|last: Instant| last.elapsed() > Duration::from_millis(300)) {
            last_look = Some(Instant::now());
            known = processes(&commands.iter().map(|(_, child)| child.id()).collect::<Vec<_>>());
            used.extend(known.iter().filter_map(|&id| Some((id, usage_of(id).ok()?.processor_time))));
            used_by_then.push((now, used.values().sum()));
        }
        let busy = known.iter().filter_map(|&id| busy_threads(id).ok()).sum();
        let mut running = 0;
        for (name, child) in &mut commands {
            match child.try_wait().unwrap() {
                None => running += 1,
                Some(status) => {
                    assert!(status.success(), "{name}");
                    if let Some((_, end)) = &mut check
                        && *name == "three"
                    {
                        end.get_or_insert(now);
                    }
                }
            }
        }
        counts.push((now, busy, running));
        if running == 0 {
            break;
        }
        if check.is_none() && now > Duration::from_secs(15) {
            check = Some((now, None));
            commands.push(("three", folder.loial(&three, &["check", "-j", "4", "P/F0.lean"]).spawn().unwrap()));
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    let average = |from: Duration, to: Duration| {
        let within: Vec<usize> =
            counts.iter().filter(|(time, _, _)| (from..to).contains(time)).map(|(_, busy, _)| *busy).collect();
        within.iter().sum::<usize>() as f64 / within.len().max(1) as f64
    };
    // Someone who starts may make the others stop first, and the counting itself takes a moment of a thread. So this looks at
    // longer periods.
    let period = Duration::from_secs(5);
    let end = counts.iter().rfind(|(_, _, running)| *running >= 2).unwrap().0;
    let starts: Vec<Duration> = (0..).map(Duration::from_secs).take_while(|from| *from + period < end).collect();
    let periods: Vec<f64> = starts.iter().map(|&from| average(from, from + period)).collect();
    let cores = |&from: &Duration| {
        let (first, before) = used_by_then.iter().find(|(time, _)| *time >= from)?;
        let (last, after) = used_by_then.iter().find(|(time, _)| *time >= from + period)?;
        Some((*after - *before).as_secs_f64() / (*last - *first).as_secs_f64())
    };
    let cores: Vec<f64> = starts.iter().filter_map(cores).collect();
    let above = counts.iter().filter(|(_, busy, _)| *busy > CORES).count() as f64 / counts.len() as f64;
    let (from, to) = check.unwrap();
    eprintln!("busy threads over 5 s: {periods:.1?}\ncores over 5 s: {cores:.1?}");
    eprintln!("{:.1} % of the counts are above {CORES}; the check ran from {from:.1?} to {to:.1?}", above * 100.0);
    assert!(end > from + period, "the builds have ended too early");
    let most = |values: &[f64]| values.iter().copied().fold(0.0, f64::max);
    assert!(most(&periods) <= CORES as f64 + 1.0, "{periods:.2?}");
    assert!(most(&cores) <= CORES as f64 + 0.3, "{cores:.2?}");
    let whole = average(period, end);
    assert!(whole >= CORES as f64 * 0.8, "only {whole:.2} threads: {periods:.2?}");
}

/// Without the server, a build goes on by itself, and the next command starts a new one.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_build_outlives_the_server() {
    let folder = Path::new("/tmp").join(format!("loial-alone-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let folder = Folder(folder.canonicalize().unwrap());
    let settings = json!({
        "worker": worker_path(), "store": "off", "share_folder": folder.0.join("builds"), "server": "on", "cores": 2,
    });
    std::fs::write(folder.0.join("settings.json"), settings.to_string()).unwrap();
    let root = folder.add("one", 3);
    let server = || pgrep(&["-f", &format!("^{} serve$", env!("CARGO_BIN_EXE_loial"))]);
    let mut build = folder.loial(&root, &["build", "-j", "2"]).spawn().unwrap();
    std::thread::sleep(Duration::from_secs(5));
    assert!(build.try_wait().unwrap().is_none(), "the build has ended too early");
    let [first] = server()[..] else { panic!("{:?}", server()) };
    // SAFETY: this only sends a signal to a process that this test has started.
    assert_eq!(unsafe { libc::kill(first as i32, libc::SIGKILL) }, 0);
    assert!(build.wait().unwrap().success());
    assert!(server().is_empty());
    assert!(folder.loial(&root, &["check", "P/F0.lean"]).status().unwrap().success());
    assert_eq!(server().len(), 1);
    // The switch leads back to a process for this folder alone.
    assert!(folder.loial(&root, &["stop", "--all"]).status().unwrap().success());
    let alone =
        |arguments: &[&str]| folder.loial(&root, arguments).env("LOIAL_SERVER", "off").status().unwrap().success();
    assert!(alone(&["check", "P/F0.lean"]));
    assert!(server().is_empty());
    assert!(alone(&["stop"]));
}

/// A server of another version takes over, for the answers and for the account of cores.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_new_version_replaces_the_server() {
    let folder = Path::new("/tmp").join(format!("loial-newer-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let folder = Folder(folder.canonicalize().unwrap());
    let settings = json!({"worker": worker_path(), "store": "off", "server": "on", "cores": 2});
    std::fs::write(folder.0.join("settings.json"), settings.to_string()).unwrap();
    let root = folder.add("one", 1);
    let other = folder.0.join("loial");
    std::fs::copy(env!("CARGO_BIN_EXE_loial"), &other).unwrap();
    let servers = |program: &str| pgrep(&["-f", &format!("^{program} serve$")]).len();
    let (old, new) = (env!("CARGO_BIN_EXE_loial"), other.to_str().unwrap());
    assert!(folder.loial(&root, &["check", "P/F0.lean"]).status().unwrap().success());
    assert_eq!((servers(old), servers(new)), (1, 0));
    let mut command = Command::new(&other);
    command.args(["check", "P/F0.lean"]).current_dir(&root).env("TMPDIR", &folder.0);
    command.env("LOIAL_SETTINGS", folder.0.join("settings.json")).env_remove("LOIAL_JOBS").env_remove("LOIAL_SERVER");
    assert!(command.output().unwrap().status.success());
    let start = Instant::now();
    while servers(old) > 0 {
        assert!(start.elapsed() < Duration::from_secs(10), "the old server is still there");
        std::thread::sleep(Duration::from_millis(50));
    }
    assert_eq!(servers(new), 1);
}
