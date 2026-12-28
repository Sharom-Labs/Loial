//! The workers for `loial check`. A worker serves one worktree at a time, and any of them in turns.
//!
//! What a worker keeps is known by its content, or by the worktree that it belongs to. So the next check can come from another
//! worktree, and the modules of packages, with all states made from them, are in memory once.

use crate::build::SMALL_WORKER;
use crate::cores::Cores;
use crate::memory::{limit_for_worker, open_files, pressure};
use crate::settings::Settings;
use crate::usage::Usage;
use crate::worker::Worker;
use std::collections::{BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::{Duration, Instant};

pub struct Running {
    pub worker: Worker,
    /// Everything that is fixed when a worker starts.
    pub key: String,
    /// The modules of packages that it can have in memory, with the hashes of what they were made from.
    pub packages: HashMap<String, u64>,
    /// Files whose last version it still has: the worktree, the module, and what it saw. The newest is the last.
    open: Vec<(PathBuf, String, String)>,
    /// How many of them it keeps. The worker has the same number.
    most_open: usize,
    /// The worktrees that it has served.
    folders: BTreeSet<PathBuf>,
    /// Those that need something that this process can't do anymore, for example another version of an initializer.
    refused: BTreeSet<PathBuf>,
    last_folder: PathBuf,
    last_use: Instant,
    is_resting: bool,
}

impl Running {
    pub fn new(worker: Worker, key: String, packages: HashMap<String, u64>) -> Running {
        Running {
            worker,
            key,
            packages,
            open: Vec::new(),
            most_open: 4,
            folders: BTreeSet::new(),
            refused: BTreeSet::new(),
            last_folder: PathBuf::new(),
            last_use: Instant::now(),
            is_resting: false,
        }
    }

    /// Has to be called before the worker is used for a worktree.
    pub fn serve(&mut self, folder: &Path, cores: &Arc<Cores>) {
        self.worker.use_cores(cores.clone());
        self.folders.insert(folder.into());
        self.last_folder = folder.into();
        self.is_resting = false;
    }

    pub fn refuse(&mut self, folder: &Path) {
        self.refused.insert(folder.into());
    }

    pub fn has_refused(&self, folder: &Path) -> bool {
        self.refused.contains(folder)
    }

    pub fn has_open(&self, folder: &Path, module: &str, seen: &str) -> bool {
        self.open.iter().any(|(root, name, saw)| root == folder && name == module && saw == seen)
    }

    pub fn note_open(&mut self, folder: &Path, module: &str, seen: String) {
        self.open.retain(|(root, name, _)| root != folder || name != module);
        self.open.push((folder.into(), module.into(), seen));
        self.forget_oldest();
    }

    fn forget_oldest(&mut self) {
        self.open.drain(..self.open.len().saturating_sub(self.most_open));
    }

    /// Lets it keep as many files open as there is memory for. Has to be called while it does nothing.
    pub fn fit_memory(&mut self, settings: &Settings) -> Result<(), String> {
        let used = self.worker.usage().private_bytes;
        let files =
            open_files(self.open.len(), used, limit_for_worker(settings, used), pressure(), settings.most_ready_files);
        if files != self.most_open {
            self.most_open = files;
            self.forget_oldest();
            // Files that are edited in turns mostly have different imports.
            self.worker.limit_memory(files, files)?;
        }
        Ok(())
    }

    /// For a worker with too much memory after a check. It gives back what the next check misses least. The answer is whether
    /// it can stay.
    pub fn shrink(&mut self, settings: &Settings) -> bool {
        let is_too_large = |worker: &Worker| {
            let used = worker.usage().private_bytes;
            used > limit_for_worker(settings, used)
        };
        if !is_too_large(&self.worker) {
            return true;
        }
        if self.fit_memory(settings).and_then(|()| self.worker.return_memory()).is_err() {
            return false;
        }
        if !is_too_large(&self.worker) {
            return true;
        }
        self.open.clear();
        if self.worker.rest().is_err() {
            return false;
        }
        // A new one would soon be as large.
        !is_too_large(&self.worker) || self.worker.usage().private_bytes <= SMALL_WORKER
    }

    fn is_only_for(&self, folder: &Path) -> bool {
        self.folders.iter().all(|other| other == folder)
    }
}

/// Someone who waits for a worker.
struct Waiting {
    number: u64,
    /// Whether one file was asked for. These come first, because someone waits for them.
    is_short: bool,
    folder: PathBuf,
}

#[derive(Default)]
struct State {
    idle: Vec<Running>,
    /// How many checks have a worker, or the right to start one.
    lent: usize,
    waiting: Vec<Waiting>,
    next_number: u64,
    /// When each worktree has last had a worker. The one that has waited longest is the next.
    last_turns: HashMap<PathBuf, Instant>,
}

impl State {
    /// Short checks come first, then the worktree whose last turn is the oldest, and then the order of the requests.
    fn first(&self) -> Option<&Waiting> {
        self.waiting.iter().min_by_key(|one| (!one.is_short, self.last_turns.get(&one.folder), one.number))
    }
}

pub struct Pool {
    most: usize,
    state: Mutex<State>,
}

/// A place in the queue. It is given up when this is dropped.
pub struct Ticket<'a> {
    pool: &'a Pool,
    number: u64,
}

impl Drop for Ticket<'_> {
    fn drop(&mut self) {
        self.pool.state().waiting.retain(|one| one.number != self.number);
    }
}

impl Pool {
    pub fn new(most: usize) -> Pool {
        Pool { most, state: Mutex::default() }
    }

    fn state(&self) -> MutexGuard<'_, State> {
        // Nothing here stops in the middle of a change.
        self.state.lock().unwrap_or_else(|failed| failed.into_inner())
    }

    pub fn wait(&self, folder: &Path, is_short: bool) -> Ticket<'_> {
        let mut state = self.state();
        state.next_number += 1;
        let number = state.next_number;
        state.waiting.push(Waiting { number, is_short, folder: folder.into() });
        Ticket { pool: self, number }
    }

    /// Whether a short check waits, so that a long one should let it pass.
    pub fn has_short(&self) -> bool {
        self.state().waiting.iter().any(|one| one.is_short)
    }

    /// If it is the ticket's turn and not all workers are lent: one that is idle, if there is any, and in any case the right
    /// to use one. `give_back` has to follow.
    pub fn lend(&self, ticket: &Ticket) -> Option<Option<Running>> {
        let mut state = self.state();
        let first = state.first()?;
        if first.number != ticket.number || state.lent >= self.most {
            return None;
        }
        let folder = first.folder.clone();
        state.waiting.retain(|one| one.number != ticket.number);
        state.last_turns.insert(folder.clone(), Instant::now());
        state.lent += 1;
        let rank = |running: &Running| {
            let knows = running.folders.contains(&folder);
            (!running.has_refused(&folder), running.last_folder == folder, knows, running.last_use)
        };
        let best = (0..state.idle.len()).max_by_key(|&place| rank(&state.idle[place]));
        Some(best.map(|place| state.idle.swap_remove(place)))
    }

    pub fn give_back(&self, running: Option<Running>) {
        let mut state = self.state();
        state.lent = state.lent.saturating_sub(1);
        if let Some(mut running) = running {
            running.last_use = Instant::now();
            // It has nothing to do, and the cores of the check are given back.
            running.worker.limit_threads(1);
            state.idle.push(running);
        }
    }

    /// Finds another worker for someone who has the right to one, but whose worker doesn't fit. That one stays for the other
    /// worktrees if it is of use to them and there is room. If the answer is `None`, there is room for a new one.
    pub fn exchange(&self, unfit: Option<Running>, folder: &Path, fits: impl Fn(&Running) -> bool) -> Option<Running> {
        let mut state = self.state();
        let found = state.idle.iter().position(fits).map(|place| state.idle.swap_remove(place));
        let unfit = unfit.filter(|unfit| !unfit.is_only_for(folder));
        let has_room = state.lent + state.idle.len() < self.most;
        let left = match unfit {
            Some(mut unfit) if has_room => {
                unfit.last_use = Instant::now();
                unfit.worker.limit_threads(1);
                state.idle.push(unfit);
                None
            }
            other => other,
        };
        drop(state);
        if let Some(running) = left {
            running.worker.stop();
        }
        found
    }

    /// Lets the workers that nobody has used for `rest` forget what only saves time, and ends those that nobody has used for
    /// `end`. A check that comes meanwhile waits.
    pub fn rest(&self, rest: Duration, end: Duration) {
        while self.free_one(end, true) {}
        while self.free_one(rest, false) {}
    }

    /// Gives back memory of the idle worker that nobody has used for longest, if that is at least `idle`: what only saves time, or
    /// with `is_end` all of it. The answer is whether there was one.
    pub fn free_one(&self, idle: Duration, is_end: bool) -> bool {
        let mut state = self.state();
        let is_candidate = |one: &Running| one.last_use.elapsed() >= idle && (is_end || !one.is_resting);
        let oldest = (0..state.idle.len()).filter(|&place| is_candidate(&state.idle[place]));
        let Some(place) = oldest.min_by_key(|&place| state.idle[place].last_use) else { return false };
        let running = state.idle.swap_remove(place);
        state.lent += 1;
        drop(state);
        let left = if is_end { None } else { Pool::let_rest(running) };
        let mut state = self.state();
        state.lent -= 1;
        state.idle.extend(left);
        true
    }

    /// `None` if the worker can't be used anymore.
    fn let_rest(mut running: Running) -> Option<Running> {
        running.open.clear();
        running.is_resting = true;
        let result = running.worker.rest().and_then(|()| {
            // Some of the memory is free only after a moment.
            std::thread::sleep(Duration::from_secs(1));
            running.worker.return_memory()
        });
        result.is_ok().then_some(running)
    }

    /// Ends the idle workers that serve only this worktree, or all idle ones.
    pub fn stop_idle(&self, folder: Option<&Path>) {
        let mut state = self.state();
        let all = std::mem::take(&mut state.idle);
        let (gone, left) = all.into_iter().partition(|one| folder.is_none_or(|folder| one.is_only_for(folder)));
        state.idle = left;
        drop(state);
        for running in Vec::from_iter::<Vec<Running>>(gone) {
            running.worker.stop();
        }
    }

    /// What the idle workers use.
    pub fn usage(&self) -> Vec<Usage> {
        self.state().idle.iter().map(|running| running.worker.usage()).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn short_checks_come_first_and_then_who_has_waited_longest() {
        let pool = Pool::new(2);
        let [one, two, three] = ["one", "two", "three"].map(Path::new);
        let tickets = [pool.wait(one, false), pool.wait(two, true), pool.wait(three, true)];
        assert!(pool.lend(&tickets[0]).is_none());
        assert!(pool.has_short());
        assert!(pool.lend(&tickets[1]).is_some());
        assert!(pool.lend(&tickets[2]).is_some());
        assert!(!pool.has_short());
        // Both workers are lent.
        assert!(pool.lend(&tickets[0]).is_none());
        pool.give_back(None);
        let again = pool.wait(two, false);
        assert!(pool.lend(&again).is_none());
        assert!(pool.lend(&tickets[0]).is_some());
        pool.give_back(None);
        // Its turn was before that of the other one, although it asks later.
        let later = [pool.wait(one, true), pool.wait(two, true)];
        assert!(pool.lend(&later[0]).is_none());
        assert!(pool.lend(&later[1]).is_some());
    }
}
