//! Keeps everything that Loial has started together below the number of cores that it may use.

use crate::cores::Cores;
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
/// After this time, a worker is told how things are even if none of its threads should be waiting. Threads that hear nothing for
/// long go on.
const REMINDER: Duration = Duration::from_millis(200);

/// Tells a worker how many of its threads are busy, whenever some have to wait or may go on. Ends with the worker. The limit
/// can be another one each time.
pub fn keep_to_limit(
    process: u32,
    limit: impl Fn() -> usize,
    input: Arc<Mutex<ChildStdin>>,
    has_ended: Arc<AtomicBool>,
) {
    let mut earlier = 0;
    // At most as many as were told to wait. The worker can have more that wait: if one is slow to go on, the same place is
    // seen, and counted here, twice. So nothing may depend on this number except how soon the worker hears of a place.
    let mut waiting = 0;
    let mut last_line = Instant::now();
    while !has_ended.load(Ordering::Acquire) {
        let Ok(busy) = busy_threads(process) else { return };
        let limit = limit();
        // When one thread wakes another and then waits itself, both count for a moment.
        let surplus = busy.min(earlier).saturating_sub(limit);
        let places = limit.saturating_sub(busy);
        earlier = busy;
        if surplus > 0 || (places > 0 && waiting > 0) || last_line.elapsed() >= REMINDER {
            last_line = Instant::now();
            waiting = if surplus > 0 { waiting + surplus } else { waiting.saturating_sub(places) };
            let busy = if surplus > 0 { limit + surplus } else { busy.min(limit) };
            let line = json!({"command": "busy", "busy": busy, "limit": limit});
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
    cores: Arc<Cores>,
    running: Mutex<Vec<u32>>,
}

/// Over which time the use of cores is measured, and what a new process counts until then.
const WINDOW: Duration = Duration::from_secs(1);
const CORES_OF_A_NEW_ONE: f64 = 1.5;

impl Processes {
    pub fn new(cores: Arc<Cores>) -> Processes {
        Processes { cores, running: Mutex::default() }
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
            if !self.cores.is_paused() && (running.is_empty() || used + 1.0 <= self.cores.now() as f64) {
                let (process, result) = start()?;
                running.push(process);
                self.cores.add(process);
                return Ok(result);
            }
            drop(running);
            last_look = Some((Instant::now(), now));
            std::thread::sleep(WINDOW);
        }
    }

    pub fn end(&self, process: u32) {
        self.cores.remove(process);
        if let Ok(mut running) = self.running.lock() {
            running.retain(|other| *other != process);
        }
    }
}
