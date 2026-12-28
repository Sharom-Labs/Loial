//! Whether a real worker keeps to the limit of `--jobs`.
//!
//! The worker has to be built first: `lake build` in `worker`. Then: `cargo test --release -- --ignored`.

mod common;

use common::{worker_folder, worker_path};
use loial::experiment::{Configuration, Experiment, Method};
use loial::usage::{busy_threads, usage_of};
use loial::worker::Worker;
use serde_json::json;
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

/// Proofs in pieces that keep a core busy for a while, and that Lean can check side by side.
fn slow_file() -> String {
    let mut text = String::from("module\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n");
    for number in 0..10 {
        let parts: Vec<String> = (0..6)
            .map(|piece| 900 + 10 * number + piece)
            .map(|size| format!("(List.range {size}).length = {size}"))
            .collect();
        text.push_str(&format!("theorem t{number} : {} := by\n  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩\n", parts.join(" ∧ ")));
        text.push_str(&"  · decide\n".repeat(parts.len()));
    }
    text
}

/// The tests measure all processes that this one has started, so only one of them runs at a time.
static ALONE: Mutex<()> = Mutex::new(());

/// What the processes that this test has started have used until some moment.
#[derive(Clone, Copy, Debug)]
struct Sample {
    seconds: f64,
    processor_seconds: f64,
    /// The number of threads that were running or ready to run, summed up over time.
    ready_seconds: f64,
}

/// Ends `sample`, also if the test fails before. Otherwise, it would wait for the samples forever.
struct EndOfSamples<'done>(&'done AtomicBool);

impl Drop for EndOfSamples<'_> {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Relaxed);
    }
}

/// Looks again and again until `done`.
fn sample(done: &AtomicBool) -> Vec<Sample> {
    let start = Instant::now();
    let (mut samples, mut ready_seconds) = (Vec::new(), 0.0);
    while !done.load(Ordering::Relaxed) {
        let children = Command::new("pgrep").args(["-P", &std::process::id().to_string()]).output().unwrap();
        let children = String::from_utf8(children.stdout).unwrap();
        let children: Vec<u32> = children.lines().filter_map(|id| id.parse().ok()).collect();
        // `pgrep` itself has ended by now.
        let used: Duration =
            children.iter().filter_map(|&id| usage_of(id).ok()).map(|usage| usage.processor_time).sum();
        let seconds = start.elapsed().as_secs_f64();
        samples.push(Sample { seconds, processor_seconds: used.as_secs_f64(), ready_seconds });
        let mut last = start.elapsed();
        while start.elapsed().as_secs_f64() < seconds + 0.5 {
            std::thread::sleep(Duration::from_millis(10));
            let ready: usize = children.iter().filter_map(|&id| busy_threads(id).ok()).sum();
            let now = start.elapsed();
            ready_seconds += ready as f64 * (now - last).as_secs_f64();
            last = now;
        }
    }
    samples
}

/// The averages of `value` over all periods of 5 seconds.
fn averages(samples: &[Sample], value: impl Fn(&Sample) -> f64) -> Vec<f64> {
    let from = |(place, first): (usize, &Sample)| {
        let last = samples[place..].iter().find(|sample| sample.seconds >= first.seconds + 5.0)?;
        // The worker has ended if less was used later.
        (last.processor_seconds >= first.processor_seconds)
            .then(|| (value(last) - value(first)) / (last.seconds - first.seconds))
    };
    samples.iter().enumerate().filter_map(from).collect()
}

/// Loial may not use more cores than it was told, and it shouldn't hold back more threads than necessary. On a machine with
/// other work, it gets fewer cores, and that isn't its fault. So the first is about processor time, and the second about
/// threads that have something to do, whether or not the system has a core for them.
fn assert_near(jobs: usize, samples: &[Sample]) {
    let most = |averages: &[f64]| averages.iter().copied().fold(0.0, f64::max);
    let used = averages(samples, |sample| sample.processor_seconds);
    let ready = averages(samples, |sample| sample.ready_seconds);
    let (most_used, most_ready) = (most(&used), most(&ready));
    eprintln!("-j {jobs}: at most {most_used:.2} cores and {most_ready:.2} threads over 5 s, {} periods", used.len());
    assert!(used.len() >= 5, "{samples:?}");
    assert!(most_used <= jobs as f64 + 0.3, "-j {jobs}, but {most_used:.2} cores: {used:?}");
    assert!(most_ready >= jobs as f64 * 0.75, "-j {jobs}, but only {most_ready:.2} threads were ready: {ready:?}");
}

#[test]
#[ignore = "needs the built worker"]
fn a_worker_keeps_to_the_number_of_jobs() {
    // If the other test has failed, this one can run nevertheless.
    let _alone = ALONE.lock().unwrap_or_else(|failed| failed.into_inner());
    let worker_folder = worker_folder();
    let prefix = Command::new("lean").arg("--print-prefix").current_dir(&worker_folder).output().unwrap();
    let prefix = String::from_utf8(prefix.stdout).unwrap().trim().to_string();
    let root = std::env::temp_dir().join(format!("loial-busy-{}", std::process::id()));
    let modules: Vec<String> = (0..12).map(|number| format!("Slow{number}")).collect();
    std::fs::create_dir_all(&root).unwrap();
    for module in &modules {
        let setup =
            json!({"name": module, "isModule": true, "options": {}, "plugins": [], "dynlibs": [], "importArts": {}});
        std::fs::write(root.join(format!("{module}.setup.json")), setup.to_string()).unwrap();
        std::fs::write(root.join(format!("{module}.lean")), slow_file()).unwrap();
    }
    for jobs in [2, 4] {
        let settings = json!({
            "directory": root, "lean": format!("{prefix}/bin/lean"),
            "worker": worker_path(),
            "source_roots": [".", format!("{prefix}/src/lean")], "setup_root": ".", "lean_path": "", "arguments": [],
            "libraries": [], "jobs": jobs, "time_limit_seconds": 300, "modules": modules,
            "output": format!("output{jobs}"),
        });
        let path = root.join("experiment.json");
        std::fs::write(&path, settings.to_string()).unwrap();
        let configuration = Configuration::read(&path, Some(&jobs.to_string()), None).unwrap();
        let done = AtomicBool::new(false);
        let samples = std::thread::scope(|scope| {
            let sampler = scope.spawn(|| sample(&done));
            let end = EndOfSamples(&done);
            Experiment::run(&configuration, "run", Method::Loial).unwrap();
            drop(end);
            sampler.join().unwrap()
        });
        let results = std::fs::read_to_string(configuration.output.join("run/results.jsonl")).unwrap();
        assert!(!results.contains("fallback") && !results.contains(r#""ok":false"#), "{results}");
        assert_near(jobs, &samples);
    }
    std::fs::remove_dir_all(&root).unwrap();
}

/// Lean's pool sometimes has more busy threads than it should. That is hard to bring about, so here the pool is twice as large
/// as the limit, and always has too many.
#[test]
#[ignore = "needs the built worker"]
fn a_worker_keeps_below_the_size_of_its_pool() {
    // If the other test has failed, this one can run nevertheless.
    let _alone = ALONE.lock().unwrap_or_else(|failed| failed.into_inner());
    let worker_folder = worker_folder();
    let root = std::env::temp_dir().join(format!("loial-pool-{}", std::process::id()));
    std::fs::create_dir_all(&root).unwrap();
    let mut command = Command::new(worker_path());
    let prefix = Command::new("lean").arg("--print-prefix").current_dir(&worker_folder).output().unwrap();
    command.env("LEAN_NUM_THREADS", "4").env("LEAN_SYSROOT", String::from_utf8(prefix.stdout).unwrap().trim());
    let mut worker = Worker::start(command).unwrap();
    worker.limit_threads(2);
    let setup = |name: &str| json!({"name": name, "isModule": true, "options": {}, "plugins": [], "dynlibs": [], "importArts": {}});
    let limit = Duration::from_secs(300);
    worker.ask(&json!({"command": "load", "setup": setup("Slow"), "isModule": true, "files": []}), limit).unwrap();
    let done = AtomicBool::new(false);
    let samples = std::thread::scope(|scope| {
        let sampler = scope.spawn(|| sample(&done));
        let end = EndOfSamples(&done);
        for number in 0..8 {
            let path = |extension: &str| root.join(format!("Slow{number}.{extension}"));
            std::fs::write(path("lean"), slow_file()).unwrap();
            let request = json!({
                "command": "check", "id": number, "source": path("lean"), "text": slow_file(), "setup": setup(&format!("Slow{number}")),
                "olean": path("olean"), "ilean": path("ilean"), "c": path("c"), "recordings": [],
            });
            worker.send(&request).unwrap();
        }
        for _ in 0..8 {
            let answer = worker.receive(limit).unwrap();
            assert_eq!(answer.value["ok"], true, "{}", answer.value);
        }
        drop(end);
        sampler.join().unwrap()
    });
    assert_near(2, &samples);
    std::fs::remove_dir_all(&root).unwrap();
}
