//! Whether a real worker always goes on, whatever its threads wait for.
//!
//! The worker has to be built first: `lake build` in `worker`. Then: `cargo test --release -- --ignored`.

mod common;

use common::{worker_folder, worker_path};
use loial::worker::Worker;
use serde_json::{Value, json};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const LOAD_LIMIT: Duration = Duration::from_secs(120);
/// Shorter than the time after which waiting threads of the worker go on by themselves.
const SOON: Duration = Duration::from_secs(15);

struct Fixture {
    worker: Worker,
    root: PathBuf,
}

impl Fixture {
    /// A worker with two threads in its pool.
    fn new(name: &str) -> Fixture {
        let root = std::env::temp_dir().join(format!("loial-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&root).unwrap();
        let mut worker = Worker::start(command()).unwrap();
        worker
            .ask(&json!({"command": "load", "setup": setup("A"), "isModule": true, "files": []}), LOAD_LIMIT)
            .unwrap();
        Fixture { worker, root }
    }

    fn check(&mut self, number: u64) {
        self.worker.send(&check(&self.root, number)).unwrap();
    }

    fn tell(&mut self, busy: u64, limit: u64) {
        self.worker.send(&json!({"command": "busy", "busy": busy, "limit": limit})).unwrap();
    }

    /// Until this many files are finished.
    fn wait_for(&mut self, files: usize, limit: Duration) -> Duration {
        let start = Instant::now();
        for _ in 0..files {
            let answer = self.worker.receive(limit.saturating_sub(start.elapsed())).unwrap();
            assert_eq!(answer.value["ok"], true, "{}", answer.value);
        }
        start.elapsed()
    }

    /// Lets all threads of the pool wait for a place, and then asks for more files.
    fn fill_pool(&mut self) {
        self.check(0);
        self.wait_for(1, LOAD_LIMIT);
        self.tell(1000, 2);
        (1..4).for_each(|number| self.check(number));
        assert!(self.worker.receive(Duration::from_secs(2)).is_err(), "nothing has waited for a place");
        (4..6).for_each(|number| self.check(number));
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.root);
    }
}

/// A worker with two threads in its pool.
fn command() -> Command {
    let prefix = Command::new("lean").arg("--print-prefix").current_dir(worker_folder()).output().unwrap();
    let mut command = Command::new(worker_path());
    command.env("LEAN_NUM_THREADS", "2").env("LEAN_SYSROOT", String::from_utf8(prefix.stdout).unwrap().trim());
    command
}

/// Asks for a check of a file with many theorems.
fn check(root: &Path, number: u64) -> Value {
    let path = |extension: &str| root.join(format!("A{number}.{extension}"));
    let theorems = (0..40).map(|theorem| format!("theorem t{theorem} (n : Nat) : n + 0 = n := by\n  simp\n"));
    let text = format!("module\n{}", theorems.collect::<String>());
    std::fs::write(path("lean"), &text).unwrap();
    json!({
        "command": "check", "id": number, "source": path("lean"), "text": text, "setup": setup(&format!("A{number}")),
        "olean": path("olean"), "ilean": path("ilean"), "c": path("c"), "recordings": [],
    })
}

fn setup(name: &str) -> Value {
    json!({"name": name, "isModule": true, "options": {}, "plugins": [], "dynlibs": [], "importArts": {}})
}

/// Once, the thread that read the lines waited for the pool to look at the next file, and all threads of the pool waited
/// for a line that was never read.
#[test]
#[ignore = "needs the built worker"]
fn places_are_heard_of_while_all_threads_wait() {
    let mut fixture = Fixture::new("heard");
    fixture.fill_pool();
    std::thread::sleep(Duration::from_secs(1));
    fixture.tell(0, 1000);
    fixture.wait_for(5, SOON);
}

/// More threads can wait than the driver knows of, because it counts a place twice if a thread is slow to take it. Here it
/// knows of none.
#[test]
#[ignore = "needs the built worker"]
fn threads_that_the_driver_has_not_counted_go_on() {
    let mut fixture = Fixture::new("uncounted");
    fixture.fill_pool();
    fixture.worker.limit_threads(2);
    fixture.wait_for(5, SOON);
}

#[test]
#[ignore = "needs the built worker"]
fn threads_go_on_without_a_driver() {
    let mut fixture = Fixture::new("alone");
    fixture.fill_pool();
    // Once for all of them, and not once for each theorem.
    let time = fixture.wait_for(5, Duration::from_secs(60));
    assert!(time > Duration::from_secs(10), "they didn't wait: {time:?}");
}

/// A stopped check ends, and one that was asked for later doesn't.
#[test]
#[ignore = "needs the built worker"]
fn a_stop_counts_for_the_requests_before_it() {
    let mut fixture = Fixture::new("stop");
    let path = fixture.root.join("A.lean");
    let text =
        "module\ntheorem slow : (List.range 3000).length = 3000 := by\n  set_option maxRecDepth 1000000 in decide\n";
    std::fs::write(&path, text).unwrap();
    let request = |id: u64, text: &str| {
        json!({
            "command": "quick", "id": id, "folder": fixture.root, "name": "A", "file": path, "text": text, "package": null, "options": {},
            "arguments": ["-DmaxHeartbeats=0"], "sources": [], "compiled": null, "compiledText": null, "changedImports": [], "readsFiles": false,
            "fresh": false, "distrusted": [], "recordings": [], "origins": [], "packageOrigins": [],
            "limitMilliseconds": 60000, "key": format!("made:{id}"),
            "olean": fixture.root.join(format!("M{id}.olean")),
        })
    };
    let requests =
        [request(1, text), request(2, text), request(3, "module\ntheorem quick : 1 + 1 = 2 := by\n  simp\n")];
    let stop = json!({"command": "stop"});
    for line in [&requests[0], &stop, &requests[1], &stop, &requests[2]] {
        fixture.worker.send(line).unwrap();
    }
    for (id, is_stopped) in [(1, true), (2, true), (3, false)] {
        let answer = fixture.worker.receive(SOON).unwrap();
        assert_eq!((answer.id(), answer.value["stopped"] == true), (Some(id), is_stopped), "{}", answer.value);
    }
}

/// If two modules had the same number, a state could count as one with other modules.
#[test]
#[ignore = "needs the built worker"]
fn modules_have_numbers_of_their_own() {
    let mut worker = Worker::start(command()).unwrap();
    for _ in 0..20 {
        let answer = worker.ask(&json!({"command": "test numbers"}), SOON).unwrap();
        assert_eq!(answer.value["numbers"], 2000, "{}", answer.value);
    }
}

/// If Loial is killed, nobody stops its worker. Lean's usual end of a program waits for tasks, and in the middle of an import
/// it once waited forever.
#[test]
#[ignore = "needs the built worker"]
fn a_worker_ends_with_its_input() {
    let root = std::env::temp_dir().join(format!("loial-end-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    for milliseconds in [0, 100, 300, 1000] {
        let mut command = command();
        command.env("LOIAL_ANSWERS", root.join("answers")).stdin(Stdio::piped()).stdout(Stdio::null());
        std::fs::write(root.join("answers"), "").unwrap();
        let mut worker = command.spawn().unwrap();
        let mut input = worker.stdin.take().unwrap();
        let load = json!({"command": "load", "setup": setup("A"), "isModule": true, "files": []});
        writeln!(input, "{load}").unwrap();
        (0..6).for_each(|number| writeln!(input, "{}", check(&root, number)).unwrap());
        std::thread::sleep(Duration::from_millis(milliseconds));
        drop(input);
        let start = Instant::now();
        while worker.try_wait().unwrap().is_none() {
            if start.elapsed() > SOON {
                worker.kill().unwrap();
                panic!("the worker goes on after {milliseconds} ms");
            }
            std::thread::sleep(Duration::from_millis(20));
        }
    }
    std::fs::remove_dir_all(&root).unwrap();
}
