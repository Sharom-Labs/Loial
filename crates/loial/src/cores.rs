//! One limit on cores for everything that Loial runs for a user.
//!
//! A server keeps the account, whichever version it has: the first one to lock a file. Checks and builds connect to it, say how
//! many cores they could use at most and which processes work for them, and hear how many threads they may have. The keeper
//! counts the threads itself: one file isn't one core, because Lean checks its proofs side by side, and at other times a whole
//! build uses a single thread. So a share isn't a promise, but follows what is used, and what somebody doesn't use, others get.
//!
//! A connection that ends gives its cores back, also after a crash. Without a keeper, everybody goes on with their own limit
//! until there is one again.

use crate::usage::busy_threads;
use serde_json::{Value, json};
use std::collections::VecDeque;
use std::fs::File;
use std::io::{BufRead, BufReader, Write};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::time::Duration;

/// How often the keeper counts.
const INTERVAL: Duration = Duration::from_millis(10);
/// For so many counts, somebody keeps what they have used at most.
const MEMORY: usize = 20;
/// Work of the keeper itself counts if it goes on for so many counts.
const OWN_MEMORY: usize = 5;
/// How often somebody without a keeper looks for one.
const RETRY_INTERVAL: Duration = Duration::from_millis(200);
/// How long a new participant waits for its first share.
const FIRST_ANSWER_LIMIT: Duration = Duration::from_secs(2);

/// Who gets cores first.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Rank {
    /// `loial check`
    Check,
    /// `loial build` of chosen files
    Files,
    /// `loial build`
    Build,
}

/// What the keeper knows about somebody.
#[derive(Clone, Debug)]
pub struct Use {
    pub rank: Rank,
    /// More would be of no use.
    pub most: usize,
    /// How many threads are busy now.
    pub busy: usize,
    /// How many were at most, a moment ago.
    pub peak: usize,
    /// How many they may have.
    pub share: usize,
}

impl Use {
    /// Who uses all that they have may need more. The others keep one more than they use, so that this shows.
    fn wants(&self) -> usize {
        if self.peak >= self.share { self.most } else { (self.peak + 1).min(self.most) }.max(1)
    }
}

/// The next shares. Everybody has at least one core. Then those of a better rank get what they want, and those of the same rank
/// get equally much. What is left goes to whoever could use it some time.
///
/// Together, the shares are no more than `cores`, unless there are more participants. A share grows only as far as the others
/// have really stopped using these cores, because a thread stops only between two steps. A check doesn't wait for that.
pub fn next_shares(cores: usize, uses: &[Use]) -> Vec<usize> {
    let mut goals = vec![1; uses.len()];
    let mut left = cores.saturating_sub(uses.len());
    let mut hand_out = |ranks: &[Rank], limit: &dyn Fn(&Use) -> usize| {
        loop {
            let mut is_done = true;
            for (goal, one) in goals.iter_mut().zip(uses) {
                if left > 0 && ranks.contains(&one.rank) && *goal < limit(one) {
                    *goal += 1;
                    left -= 1;
                    is_done = false;
                }
            }
            if is_done {
                return;
            }
        }
    };
    let ranks = [Rank::Check, Rank::Files, Rank::Build];
    for rank in ranks {
        hand_out(&[rank], &Use::wants);
    }
    hand_out(&ranks, &|one| one.most);
    let taken = |(goal, one): (&usize, &Use)| one.busy.max(one.share.min(*goal));
    let mut free = cores.saturating_sub(goals.iter().zip(uses).map(taken).sum());
    let next = goals.iter().zip(uses).map(|(&goal, one)| {
        if goal <= one.share || one.rank == Rank::Check {
            return goal;
        }
        // Threads that run already need no free core.
        let base = one.share.max(one.busy.min(goal));
        let more = (goal - base).min(free);
        free -= more;
        (base + more).max(1)
    });
    next.collect()
}

/// A participant, as the keeper sees it.
struct Member {
    number: u64,
    stream: UnixStream,
    rank: Rank,
    most: usize,
    processes: Vec<u32>,
    /// Numbers of busy threads, with the latest at the end.
    counts: VecDeque<usize>,
    share: usize,
}

impl Member {
    fn to_use(&self) -> Use {
        // When one thread wakes another and then waits itself, both count for a moment. That is no reason to take a core away.
        let latest = self.counts.iter().rev().take(2).copied().min().unwrap_or(0);
        let peak = self.counts.iter().copied().max().unwrap_or(0);
        Use { rank: self.rank, most: self.most, busy: latest, peak, share: self.share }
    }
}

/// Keeps the account.
pub struct Keeper {
    cores: usize,
    socket: PathBuf,
    /// The lock lasts as long as the file is open.
    _lock: File,
    listener: UnixListener,
    members: Mutex<Vec<Member>>,
    /// Numbers of busy threads of this process, as for a member.
    own_counts: Mutex<VecDeque<usize>>,
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    // Nothing here stops in the middle of a change.
    mutex.lock().unwrap_or_else(|failed| failed.into_inner())
}

pub fn socket_in(folder: &Path) -> PathBuf {
    folder.join("cores.sock")
}

impl Keeper {
    /// `None` if there is one already.
    pub fn new(folder: &Path, cores: usize) -> Option<Keeper> {
        let lock = File::create(folder.join("cores.lock")).ok()?;
        lock.try_lock().ok()?;
        let socket = socket_in(folder);
        let _ = std::fs::remove_file(&socket);
        let listener = UnixListener::bind(&socket).ok()?;
        listener.set_nonblocking(true).ok()?;
        Some(Keeper {
            cores: cores.max(1),
            socket,
            _lock: lock,
            listener,
            members: Mutex::default(),
            own_counts: Mutex::default(),
        })
    }

    pub fn has_members(&self) -> bool {
        !lock(&self.members).is_empty()
    }

    /// Runs until `should_end`.
    pub fn run(&self, should_end: &dyn Fn() -> bool) {
        std::thread::scope(|scope| {
            let mut number = 0;
            while !should_end() {
                while let Ok((stream, _)) = self.listener.accept() {
                    number += 1;
                    scope.spawn(move || self.listen(number, stream));
                }
                self.count();
                std::thread::sleep(if self.has_members() { INTERVAL } else { 5 * INTERVAL });
            }
            let _ = std::fs::remove_file(&self.socket);
            // This ends the threads that listen.
            for member in lock(&self.members).iter() {
                let _ = member.stream.shutdown(std::net::Shutdown::Both);
            }
        });
    }

    /// Hears what a participant says, until its connection ends.
    fn listen(&self, number: u64, stream: UnixStream) {
        let _ = stream.set_nonblocking(false);
        // Someone who connects and says nothing would keep the thread.
        let _ = stream.set_read_timeout(Some(FIRST_ANSWER_LIMIT));
        let Ok(copy) = stream.try_clone() else { return };
        let mut stream = Some(stream);
        for line in BufReader::new(copy).lines().map_while(Result::ok) {
            let Ok(message) = serde_json::from_str::<Value>(&line) else { break };
            let processes: Vec<u32> = (message["processes"].as_array().into_iter().flatten())
                .filter_map(|process| u32::try_from(process.as_u64()?).ok())
                .collect();
            let mut members = lock(&self.members);
            if let Some(stream) = stream.take() {
                let _ = stream.set_read_timeout(None);
                let _ = stream.set_write_timeout(Some(INTERVAL));
                let rank = match message["rank"].as_str() {
                    Some("check") => Rank::Check,
                    Some("files") => Rank::Files,
                    _ => Rank::Build,
                };
                let most = message["most"].as_u64().map_or(1, |most| (most as usize).clamp(1, self.cores));
                // As if it had used everything already, so that it gets that at the beginning.
                let member = Member { number, stream, rank, most, processes, counts: VecDeque::from([most]), share: 0 };
                members.push(member);
                drop(members);
                self.count();
            } else if let Some(member) = members.iter_mut().find(|member| member.number == number) {
                member.processes = processes;
            }
        }
        lock(&self.members).retain(|member| member.number != number);
    }

    fn count(&self) {
        let mut members = lock(&self.members);
        for member in members.iter_mut() {
            let busy = member.processes.iter().filter_map(|&process| busy_threads(process).ok()).sum();
            member.counts.push_back(busy);
            if member.counts.len() > MEMORY {
                member.counts.pop_front();
            }
        }
        let uses: Vec<Use> = members.iter().map(Member::to_use).collect();
        // This process also has work of its own: it reads the files of a project. This thread doesn't count, and neither do the
        // short looks of others.
        let own = {
            let mut counts = lock(&self.own_counts);
            counts.push_back(busy_threads(std::process::id()).unwrap_or(1).saturating_sub(1));
            if counts.len() > OWN_MEMORY {
                counts.pop_front();
            }
            counts.iter().copied().min().unwrap_or(0)
        };
        let shares = next_shares(self.cores.saturating_sub(own).max(1), &uses);
        for (member, share) in members.iter_mut().zip(shares) {
            if member.share != share {
                member.share = share;
                // If nobody listens anymore, the other thread notices.
                let _ = writeln!(member.stream, "{}", json!({"cores": share}));
            }
        }
    }
}

/// The cores of one check or build.
pub struct Cores {
    most: usize,
    now: AtomicUsize,
    processes: Mutex<Vec<u32>>,
    connection: Mutex<Option<UnixStream>>,
    has_answer: (Mutex<bool>, Condvar),
    has_ended: AtomicBool,
}

impl Cores {
    /// For someone who shares with nobody.
    pub fn alone(most: usize) -> Arc<Cores> {
        Arc::new(Cores {
            most,
            now: AtomicUsize::new(most),
            processes: Mutex::default(),
            connection: Mutex::default(),
            has_answer: Default::default(),
            has_ended: AtomicBool::new(false),
        })
    }

    /// Takes part in the account that is kept at `socket`, until the result is dropped.
    pub fn join(socket: PathBuf, rank: Rank, most: usize) -> SharedCores {
        let cores = Cores::alone(most);
        let of_thread = cores.clone();
        std::thread::spawn(move || of_thread.stay_connected(&socket, rank));
        let (answer, bell) = &cores.has_answer;
        let wait = bell.wait_timeout_while(lock(answer), FIRST_ANSWER_LIMIT, |has_answer| !*has_answer);
        drop(wait);
        SharedCores(cores)
    }

    fn stay_connected(&self, socket: &Path, rank: Rank) {
        while !self.has_ended.load(Ordering::SeqCst) {
            if let Ok(mut stream) = UnixStream::connect(socket)
                && let Ok(copy) = stream.try_clone()
            {
                let rank = match rank {
                    Rank::Check => "check",
                    Rank::Files => "files",
                    Rank::Build => "build",
                };
                let is_sent = {
                    // Nobody adds a process in between, which the keeper wouldn't hear of.
                    let processes = lock(&self.processes);
                    let hello = json!({"rank": rank, "most": self.most, "processes": *processes});
                    *lock(&self.connection) = Some(copy);
                    writeln!(stream, "{hello}").is_ok()
                };
                if self.has_ended.load(Ordering::SeqCst) {
                    return;
                }
                for line in BufReader::new(stream).lines().map_while(Result::ok).take_while(|_| is_sent) {
                    let message: Value = serde_json::from_str(&line).unwrap_or_default();
                    if let Some(cores) = message["cores"].as_u64() {
                        self.now.store((cores as usize).clamp(1, self.most), Ordering::SeqCst);
                        *lock(&self.has_answer.0) = true;
                        self.has_answer.1.notify_all();
                    }
                }
                *lock(&self.connection) = None;
                // The keeper is gone.
                self.now.store(self.most, Ordering::SeqCst);
            }
            std::thread::sleep(RETRY_INTERVAL);
        }
    }

    pub fn most(&self) -> usize {
        self.most
    }

    /// How many threads may be busy now, in all processes together.
    pub fn now(&self) -> usize {
        self.now.load(Ordering::SeqCst)
    }

    /// How many of them are left for one process.
    pub fn left_for(&self, process: u32) -> usize {
        let others = lock(&self.processes).clone().into_iter().filter(|other| *other != process);
        let busy: usize = others.filter_map(|other| busy_threads(other).ok()).sum();
        self.now().saturating_sub(busy).max(1)
    }

    /// From now on, the threads of this process count.
    pub fn add(&self, process: u32) {
        self.change(|processes| processes.push(process));
    }

    pub fn remove(&self, process: u32) {
        self.change(|processes| processes.retain(|other| *other != process));
    }

    fn change(&self, change: impl FnOnce(&mut Vec<u32>)) {
        let mut processes = lock(&self.processes);
        change(&mut processes);
        if let Some(stream) = &mut *lock(&self.connection) {
            let _ = writeln!(stream, "{}", json!({"processes": *processes}));
        }
    }
}

/// Gives the cores back when it is dropped.
pub struct SharedCores(Arc<Cores>);

impl SharedCores {
    pub fn alone(most: usize) -> SharedCores {
        SharedCores(Cores::alone(most))
    }

    pub fn get(&self) -> &Arc<Cores> {
        &self.0
    }
}

impl std::ops::Deref for SharedCores {
    type Target = Cores;

    fn deref(&self) -> &Cores {
        &self.0
    }
}

impl Drop for SharedCores {
    fn drop(&mut self) {
        self.0.has_ended.store(true, Ordering::SeqCst);
        if let Some(stream) = &*lock(&self.0.connection) {
            let _ = stream.shutdown(std::net::Shutdown::Both);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::{Child, Command};
    use std::time::Instant;

    fn one(rank: Rank, most: usize, busy: usize, share: usize) -> Use {
        Use { rank, most, busy, peak: busy, share }
    }

    #[test]
    fn the_total_holds_and_nobody_is_left_out() {
        let ranks = [Rank::Check, Rank::Files, Rank::Build];
        let mut seed = 1_u64;
        let mut next = |end: usize| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            (seed >> 33) as usize % end
        };
        for _ in 0..20_000 {
            let cores = 1 + next(10);
            let uses: Vec<Use> = (0..next(6))
                .map(|_| {
                    let (rank, most) = (ranks[next(3)], 1 + next(10));
                    let busy = next(most + 1);
                    Use { rank, most, busy, peak: busy + next(2), share: next(most + 1) }
                })
                .collect();
            let shares = next_shares(cores, &uses);
            assert!(shares.iter().all(|share| *share >= 1), "{cores} {uses:?} {shares:?}");
            assert!(shares.iter().zip(&uses).all(|(share, one)| *share <= one.most), "{cores} {uses:?} {shares:?}");
            assert!(shares.iter().sum::<usize>() <= cores.max(uses.len()), "{cores} {uses:?} {shares:?}");
        }
    }

    #[test]
    fn a_check_comes_first_and_at_once() {
        let uses = [one(Rank::Build, 8, 4, 4), one(Rank::Build, 8, 3, 3), one(Rank::Check, 8, 8, 0)];
        assert_eq!(next_shares(7, &uses), [1, 1, 5]);
        // While it uses only one thread, the builds have the rest, as soon as it is free.
        let uses = [one(Rank::Build, 8, 1, 1), one(Rank::Build, 8, 1, 1), one(Rank::Check, 8, 1, 5)];
        assert_eq!(next_shares(7, &uses), [3, 2, 2]);
    }

    #[test]
    fn a_serial_phase_lends_its_cores() {
        let uses = [one(Rank::Build, 8, 1, 4), one(Rank::Build, 8, 3, 3)];
        assert_eq!(next_shares(7, &uses), [2, 5]);
        // To get them back, it waits until the other one has stopped.
        let uses = [one(Rank::Build, 8, 2, 2), one(Rank::Build, 8, 5, 5)];
        assert_eq!(next_shares(7, &uses), [2, 3]);
        let uses = [one(Rank::Build, 8, 2, 2), one(Rank::Build, 8, 3, 3)];
        assert_eq!(next_shares(7, &uses), [4, 3]);
    }

    /// Keeps one core busy.
    struct Busy(Child);

    impl Busy {
        fn new() -> Busy {
            Busy(Command::new("sh").args(["-c", "while :; do :; done"]).spawn().unwrap())
        }
    }

    impl Drop for Busy {
        fn drop(&mut self) {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }

    fn wait_for(what: &str, condition: impl Fn() -> bool) {
        let start = Instant::now();
        while !condition() {
            assert!(start.elapsed() < Duration::from_secs(10), "{what}");
            std::thread::sleep(Duration::from_millis(5));
        }
    }

    #[test]
    fn participants_share_and_outlive_the_keeper() {
        let folder = std::path::PathBuf::from(format!("/tmp/loial-cores-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let keeper = Keeper::new(&folder, 4).unwrap();
        assert!(Keeper::new(&folder, 4).is_none());
        let should_end = AtomicBool::new(false);
        std::thread::scope(|scope| {
            scope.spawn(|| keeper.run(&|| should_end.load(Ordering::SeqCst)));
            let busy: Vec<Busy> = (0..4).map(|_| Busy::new()).collect();
            let build = Cores::join(socket_in(&folder), Rank::Build, 8);
            busy.iter().for_each(|busy| build.add(busy.0.id()));
            wait_for("all cores", || build.now() == 4);
            let check = Cores::join(socket_in(&folder), Rank::Check, 8);
            assert_eq!(check.now(), 3);
            wait_for("the build shrinks", || build.now() == 1);
            assert_eq!(build.left_for(busy[0].0.id()), 1);
            // It does nothing, so it keeps little. The processes of the build don't stop, so nothing is free for more.
            wait_for("the check lends its cores", || check.now() == 1 && build.now() == 3);
            drop(check);
            wait_for("the check is gone", || build.now() == 4);
            should_end.store(true, Ordering::SeqCst);
            wait_for("the keeper is gone", || build.now() == 8);
        });
        drop(keeper);
        std::fs::remove_dir_all(&folder).unwrap();
    }
}
