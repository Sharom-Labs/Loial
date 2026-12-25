//! Keeps everything that Loial has started together below the number of cores that it may use.

use crate::usage::{busy_threads, usage_of};
use serde_json::json;
use std::io::Write;
use std::process::ChildStdin;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

const INTERVAL: Duration = Duration::from_millis(10);
/// For a worker with nothing to do.
const IDLE_INTERVAL: Duration = Duration::from_millis(100);

/// Tells a worker how many of its threads are busy, whenever some have to wait or may go on. Ends with the worker.
pub fn keep_to_limit(process: u32, limit: usize, input: Arc<Mutex<ChildStdin>>, has_ended: Arc<AtomicBool>) {
    let mut earlier = 0;
    // At most as many as were told to wait.
    let mut waiting = 0;
    while !has_ended.load(Ordering::Acquire) {
        let Ok(busy) = busy_threads(process) else { return };
        // When one thread wakes another and then waits itself, both count for a moment.
        let surplus = busy.min(earlier).saturating_sub(limit);
        let places = limit.saturating_sub(busy);
        earlier = busy;
        if surplus > 0 || (waiting > 0 && places > 0) {
            waiting = if surplus > 0 { waiting + surplus } else { waiting.saturating_sub(places) };
            let line =
                json!({"command": "busy", "busy": if surplus > 0 { limit + surplus } else { busy }, "limit": limit});
            let Ok(mut input) = input.lock() else { return };
            if writeln!(input, "{line}").and_then(|()| input.flush()).is_err() {
                return;
            }
        }
        std::thread::sleep(if busy == 0 && waiting == 0 { IDLE_INTERVAL } else { INTERVAL });
    }
}

/// `lean` processes that run side by side. What happens inside can't be changed, and each uses more than one core at
/// times, so the next one starts only if the others leave a core free.
pub struct Processes {
    limit: usize,
    running: Mutex<Vec<u32>>,
}

/// Over which time the use of cores is measured, and what a new process counts until then.
const WINDOW: Duration = Duration::from_secs(1);
const CORES_OF_A_NEW_ONE: f64 = 1.5;

impl Processes {
    pub fn new(limit: usize) -> Processes {
        Processes { limit, running: Mutex::default() }
    }

    /// Starts a process when there is a place. `start` returns its number.
    pub fn start<T>(&self, start: impl FnOnce() -> Result<(u32, T), String>) -> Result<T, String> {
        let mut last_look: Option<(Instant, Vec<(u32, Duration)>)> = None;
        loop {
            let mut running = self.running.lock().map_err(|_| "another thread has failed")?;
            let now: Vec<(u32, Duration)> = running
                .iter()
                .map(|&process| (process, usage_of(process).unwrap_or_default().processor_time))
                .collect();
            let cores = |process: u32, used: Duration| {
                let (time, earlier) = last_look.as_ref()?;
                let before = earlier.iter().find(|(other, _)| *other == process)?.1;
                Some(used.saturating_sub(before).as_secs_f64() / time.elapsed().as_secs_f64())
            };
            let used: f64 = now.iter().map(|&(process, used)| cores(process, used).unwrap_or(CORES_OF_A_NEW_ONE)).sum();
            if running.is_empty() || used + 1.0 <= self.limit as f64 {
                let (process, result) = start()?;
                running.push(process);
                return Ok(result);
            }
            drop(running);
            last_look = Some((Instant::now(), now));
            std::thread::sleep(WINDOW);
        }
    }

    pub fn end(&self, process: u32) {
        if let Ok(mut running) = self.running.lock() {
            running.retain(|other| *other != process);
        }
    }
}
