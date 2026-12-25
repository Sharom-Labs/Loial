//! Whether a real worker keeps to the limit of `--jobs`.
//!
//! The worker has to be built first: `lake build` in `worker`. Then: `cargo test --release -- --ignored`.

use loial::experiment::{Configuration, Experiment, Method};
use loial::usage::busy_threads;
use serde_json::json;
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

/// Theorems that keep a core busy for a while, and that Lean can check side by side.
fn slow_file() -> String {
    let mut text = String::from("module\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n");
    for number in 0..12 {
        let size = 1500 + number;
        text.push_str(&format!("theorem t{number} : ((List.range {size}).map (· + 1)).length = {size} := by decide\n"));
    }
    text
}

/// Busy threads in all processes that this test has started, again and again until `done`.
fn sample(done: &AtomicBool) -> Vec<usize> {
    let mut samples = Vec::new();
    while !done.load(Ordering::Relaxed) {
        let children = Command::new("pgrep").args(["-P", &std::process::id().to_string()]).output().unwrap();
        let children = String::from_utf8(children.stdout).unwrap();
        // `pgrep` itself has ended by now.
        samples.push(children.lines().filter_map(|id| busy_threads(id.parse().ok()?).ok()).sum());
        std::thread::sleep(Duration::from_millis(10));
    }
    samples
}

#[test]
#[ignore = "needs the built worker"]
fn a_worker_keeps_to_the_number_of_jobs() {
    let worker_folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../worker").canonicalize().unwrap();
    let prefix = Command::new("lean").arg("--print-prefix").current_dir(&worker_folder).output().unwrap();
    let prefix = String::from_utf8(prefix.stdout).unwrap().trim().to_string();
    let root = std::env::temp_dir().join(format!("loial-busy-{}", std::process::id()));
    let modules: Vec<String> = (0..6).map(|number| format!("Slow{number}")).collect();
    std::fs::create_dir_all(&root).unwrap();
    for module in &modules {
        let setup =
            json!({"name": module, "isModule": true, "options": {}, "plugins": [], "dynlibs": [], "importArts": {}});
        std::fs::write(root.join(format!("{module}.setup.json")), setup.to_string()).unwrap();
        std::fs::write(root.join(format!("{module}.lean")), slow_file()).unwrap();
    }
    for jobs in [1, 2, 4] {
        let settings = json!({
            "directory": root, "lean": format!("{prefix}/bin/lean"),
            "worker": worker_folder.join(".lake/build/bin/loial-worker"),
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
            Experiment::run(&configuration, "run", Method::Loial).unwrap();
            done.store(true, Ordering::Relaxed);
            sampler.join().unwrap()
        });
        let results = std::fs::read_to_string(configuration.output.join("run/results.jsonl")).unwrap();
        assert!(!results.contains("fallback") && !results.contains(r#""ok":false"#), "{results}");
        let above = samples.iter().filter(|&&count| count > jobs).count();
        let full = samples.iter().filter(|&&count| count == jobs).count();
        eprintln!(
            "jobs {jobs}: {} samples, {above} above, {full} at the limit, largest {:?}",
            samples.len(),
            samples.iter().max()
        );
        // When a task waits for another one, Lean's pool starts a further thread, and for a moment both can run.
        let total: usize = samples.iter().sum();
        assert!(total <= jobs * samples.len(), "{jobs} jobs, but {total} busy threads in {} samples", samples.len());
        assert!(above * 10 <= samples.len(), "{jobs} jobs, but {above} of {} samples are above", samples.len());
        assert!(full * 2 >= samples.len(), "{jobs} jobs, but only {full} of {} samples reach them", samples.len());
    }
    std::fs::remove_dir_all(&root).unwrap();
}
