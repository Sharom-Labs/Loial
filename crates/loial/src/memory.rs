//! How much memory everything that Loial runs may use, and what the system says about it.
//!
//! Nothing here refuses a job. With little memory, less is kept, and fewer files are checked at once.

use crate::settings::Settings;
use crate::usage::usage_of;
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicI64, Ordering};
use std::sync::{Mutex, MutexGuard};

/// What the system says about the memory of the whole machine.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Pressure {
    None,
    /// Programs should give back what only saves time.
    Some,
    /// Programs are waiting for memory already.
    High,
}

/// Tests can't bring the system into this state. `some` or `high` in this variable stand for its answer.
const VARIABLE: &str = "LOIAL_TEST_PRESSURE";

pub fn pressure() -> Pressure {
    match std::env::var(VARIABLE).as_deref() {
        Ok("some") => Pressure::Some,
        Ok("high") => Pressure::High,
        _ => pressure_of_system(),
    }
}

#[cfg(target_os = "macos")]
fn pressure_of_system() -> Pressure {
    let mut level: libc::c_int = 0;
    let mut size = size_of::<libc::c_int>();
    // SAFETY: the name ends with a zero, and the call writes at most `size` bytes to `level`.
    let result = unsafe {
        let name = c"kern.memorystatus_vm_pressure_level".as_ptr();
        libc::sysctlbyname(name, (&raw mut level).cast(), &mut size, std::ptr::null_mut(), 0)
    };
    match level {
        _ if result != 0 => Pressure::None,
        2 | 3 => Pressure::Some,
        4.. => Pressure::High,
        _ => Pressure::None,
    }
}

#[cfg(target_os = "linux")]
fn pressure_of_system() -> Pressure {
    from_stall_report(&std::fs::read_to_string("/proc/pressure/memory").unwrap_or_default())
}

/// Linux says for which part of the last ten seconds some program has waited for memory, in percent.
#[cfg(any(target_os = "linux", test))]
fn from_stall_report(text: &str) -> Pressure {
    let some = text.lines().find_map(|line| line.strip_prefix("some avg10="));
    let part = some.and_then(|rest| rest.split_whitespace().next()?.parse::<f64>().ok()).unwrap_or(0.0);
    match part {
        ..5.0 => Pressure::None,
        ..20.0 => Pressure::Some,
        _ => Pressure::High,
    }
}

/// The workers of this process, and whether a build that runs now counts them itself.
static WORKERS: Mutex<BTreeMap<u32, bool>> = Mutex::new(BTreeMap::new());

fn workers() -> MutexGuard<'static, BTreeMap<u32, bool>> {
    // Nothing here stops in the middle of a change.
    WORKERS.lock().unwrap_or_else(|failed| failed.into_inner())
}

pub fn add_worker(process: u32) {
    workers().insert(process, false);
}

pub fn remove_worker(process: u32) {
    workers().remove(&process);
}

/// Says whether a build counts this worker, so that nobody counts it twice.
pub fn set_in_build(process: u32, is_in_build: bool) {
    if let Some(entry) = workers().get_mut(&process) {
        *entry = is_in_build;
    }
}

/// What belongs to this process and to those of its workers that no build counts.
pub fn own_bytes() -> u64 {
    let own =
        workers().iter().filter(|(_, is_in_build)| !**is_in_build).map(|(process, _)| *process).collect::<Vec<_>>();
    let all = own.into_iter().chain([std::process::id()]);
    all.map(|process| usage_of(process).unwrap_or_default().private_bytes).sum()
}

/// How many bytes are left of what everything together may use. Negative if it is too much already. Only a server knows it.
static SPARE: AtomicI64 = AtomicI64::new(i64::MAX);

pub fn set_spare(total: u64, used: u64) {
    SPARE.store(total as i64 - used as i64, Ordering::Relaxed);
}

/// How much one worker for checks may have, given what it has now.
pub fn limit_for_worker(settings: &Settings, used: u64) -> u64 {
    if !settings.has_server {
        return settings.memory_per_worktree;
    }
    let spare = SPARE.load(Ordering::Relaxed);
    // The rest is for the other one and for builds.
    (used as i64).saturating_add(spare).clamp(0, settings.memory as i64 / 3) as u64
}

/// The file that was checked last stays open, because it is probably the one that is edited.
const FEWEST_OPEN_FILES: usize = 1;
pub const MOST_OPEN_FILES: usize = 16;
/// Measured: 130 to 240 MB for each file.
const OPEN_FILE_BYTES: u64 = 250 << 20;

/// How many files a worker may keep open for the next edit, given how many it has, what it uses, and what it may use.
/// Never more than `most`, and never none.
pub fn open_files(open: usize, used: u64, limit: u64, pressure: Pressure, most: usize) -> usize {
    if pressure == Pressure::High {
        return FEWEST_OPEN_FILES;
    }
    let files = if used > limit {
        open.saturating_sub((used - limit).div_ceil(OPEN_FILE_BYTES) as usize)
    } else if pressure == Pressure::Some {
        open
    } else {
        open + ((limit - used) / OPEN_FILE_BYTES) as usize
    };
    files.min(most).max(FEWEST_OPEN_FILES)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_report_of_linux_is_read() {
        let text =
            |part: &str| format!("some avg10={part} avg60=0.00 avg300=0.00 total=1\nfull avg10=0.00 avg60=0.00\n");
        assert_eq!(from_stall_report(&text("0.00")), Pressure::None);
        assert_eq!(from_stall_report(&text("7.31")), Pressure::Some);
        assert_eq!(from_stall_report(&text("55.00")), Pressure::High);
        assert_eq!(from_stall_report(""), Pressure::None);
    }

    #[test]
    fn open_files_follow_the_memory() {
        let open_files = |open, used, limit, pressure| super::open_files(open, used, limit, pressure, MOST_OPEN_FILES);
        let gigabytes = |number: u64| number << 30;
        assert_eq!(open_files(0, 0, gigabytes(2), Pressure::None), 8);
        assert_eq!(open_files(4, gigabytes(1), gigabytes(2), Pressure::None), 8);
        assert_eq!(open_files(4, gigabytes(1), gigabytes(20), Pressure::None), MOST_OPEN_FILES);
        // Under pressure, nothing more is kept.
        assert_eq!(open_files(4, gigabytes(1), gigabytes(20), Pressure::Some), 4);
        assert_eq!(open_files(4, gigabytes(1), gigabytes(20), Pressure::High), 1);
        assert_eq!(open_files(6, gigabytes(2), gigabytes(2) - 1, Pressure::None), 5);
        assert_eq!(open_files(6, gigabytes(2), 0, Pressure::None), 1);
        // The settings can only allow fewer, or more if there is memory for them.
        assert_eq!(super::open_files(6, gigabytes(1), gigabytes(20), Pressure::None, 3), 3);
        assert_eq!(super::open_files(6, gigabytes(1), gigabytes(20), Pressure::None, 50), 50);
        assert_eq!(super::open_files(6, gigabytes(2), gigabytes(2), Pressure::None, 50), 6);
    }
}
