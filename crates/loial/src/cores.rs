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
use std::time::{Duration, Instant};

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

/// With more commands than cores, a full build works for so long before another one may have its place.
const TURN: Duration = Duration::from_secs(3);
/// A thread stops only at the end of a step. So a build whose turn has come waits for a free core, but not longer than this.
const LONGEST_HANDOVER: Duration = Duration::from_secs(5);
/// If checks and builds of chosen files need all cores, one full build has a turn nevertheless when it has waited for so long.
/// A build of chosen files pauses for it. Checks never pause, so if they alone need all cores, there is one thread too many.
const LONGEST_PAUSE: Duration = Duration::from_secs(30);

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

/// When a full build may work, if there are more commands than cores.
#[derive(Clone, Copy, Debug)]
struct Turn {
    /// `None` while it pauses.
    started: Option<Instant>,
    /// Since when it has paused. For one that works, when it began to wait for this turn.
    waiting_since: Instant,
    worked: Duration,
}

impl Turn {
    fn new(now: Instant) -> Turn {
        Turn { started: None, waiting_since: now, worked: Duration::ZERO }
    }

    fn pause(&mut self, now: Instant) {
        if let Some(started) = self.started.take() {
            self.worked += now - started;
            self.waiting_since = now;
        }
    }
}

/// Decides which full builds work. With room for all of them, none pauses. Otherwise they take turns, and the one that has
/// waited longest is the next. With `places` for them, nobody waits for more turns than the others need to pass by.
fn take_turns(places: usize, turns: &mut [&mut Turn], now: Instant) {
    let mut places = places;
    if places == 0 {
        let has_waited = |turn: &Turn| match turn.started {
            Some(started) => now - started < TURN && started - turn.waiting_since >= LONGEST_PAUSE,
            None => now - turn.waiting_since >= LONGEST_PAUSE,
        };
        places = usize::from(turns.iter().any(|turn| has_waited(turn)));
    }
    let waiting = turns.iter().filter(|turn| turn.started.is_none()).count();
    let mut working: Vec<usize> = (0..turns.len()).filter(|&one| turns[one].started.is_some()).collect();
    // Whoever has worked longest gives way first, if there are fewer places or if somebody waits.
    working.sort_by_key(|&one| turns[one].started);
    let mut surplus = working.len().saturating_sub(places);
    let mut missing = turns.len().saturating_sub(places).min(waiting);
    for one in working {
        let has_had_turn = turns[one].started.is_some_and(|started| now - started >= TURN);
        if surplus > 0 || missing > 0 && has_had_turn {
            turns[one].pause(now);
            surplus = surplus.saturating_sub(1);
            missing = missing.saturating_sub(1);
        }
    }
    let working = turns.iter().filter(|turn| turn.started.is_some()).count();
    let mut paused: Vec<usize> = (0..turns.len()).filter(|&one| turns[one].started.is_none()).collect();
    paused.sort_by_key(|&one| (turns[one].waiting_since, turns[one].worked));
    paused.iter().take(places.saturating_sub(working)).for_each(|&one| turns[one].started = Some(now));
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
    /// What it has heard last. Someone new has to hear of a pause, too.
    told: Option<usize>,
    /// Only full builds take turns.
    turn: Option<Turn>,
    /// Whether this build of chosen files pauses for a full one, and when the last such pause began.
    gives_way: bool,
    gave_way: Option<Instant>,
}

impl Member {
    /// If it doesn't take the whole line, for example because it was stopped for a while, the connection ends. Then it connects
    /// again and hears everything anew. Otherwise it would go on with an old share, or pause for ever.
    fn tell(&mut self) {
        if self.told == Some(self.share) {
            return;
        }
        let line = format!("{}\n", json!({"cores": self.share}));
        self.told = self.stream.write_all(line.as_bytes()).is_ok().then_some(self.share);
        if self.told.is_none() {
            let _ = self.stream.shutdown(std::net::Shutdown::Both);
        }
    }

    fn is_paused(&self) -> bool {
        self.gives_way || self.turn.is_some_and(|turn| turn.started.is_none())
    }

    fn to_use(&self) -> Use {
        // When one thread wakes another and then waits itself, both count for a moment. That is no reason to take a core away.
        let latest = self.counts.iter().rev().take(2).copied().min().unwrap_or(0);
        let peak = self.counts.iter().copied().max().unwrap_or(0);
        Use { rank: self.rank, most: self.most, busy: latest, peak, share: self.share }
    }
}

/// What everybody may have next. `own` threads are busy with something else.
fn shares_of(cores: usize, own: usize, members: &mut [Member], now: Instant) -> Vec<usize> {
    let builds = members.iter().filter(|member| member.turn.is_some()).count();
    // The work of this process comes and goes too fast to pause a build for it.
    let places = cores.saturating_sub(members.len() - builds);
    take_turns(places, &mut members.iter_mut().filter_map(|member| member.turn.as_mut()).collect::<Vec<_>>(), now);
    let is_extra_turn =
        places == 0 && members.iter().any(|member| member.turn.is_some_and(|turn| turn.started.is_some()));
    if !is_extra_turn {
        members.iter_mut().for_each(|member| member.gives_way = false);
    } else if !members.iter().any(|member| member.gives_way)
        && let Some(member) =
            members.iter_mut().filter(|member| member.rank == Rank::Files).min_by_key(|member| member.gave_way)
    {
        (member.gives_way, member.gave_way) = (true, Some(now));
    }
    let uses: Vec<Use> = members.iter().filter(|member| !member.is_paused()).map(Member::to_use).collect();
    // Threads that are still in a step.
    let left_over: usize = members.iter().filter(|member| member.is_paused()).map(|member| member.to_use().busy).sum();
    let mut next = next_shares(cores.saturating_sub(own + left_over).max(1), &uses).into_iter();
    let share = |member: &Member| {
        if member.is_paused() {
            return 0;
        }
        let share = next.next().unwrap_or(1);
        let is_new = member.turn.and_then(|turn| turn.started).is_some_and(|started| now - started < LONGEST_HANDOVER);
        if member.share == 0 && left_over > 0 && is_new { 0 } else { share }
    };
    members.iter().map(share).collect()
}

/// Keeps the account.
pub struct Keeper {
    /// It can change while somebody works.
    cores: AtomicUsize,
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
            cores: AtomicUsize::new(cores.max(1)),
            socket,
            _lock: lock,
            listener,
            members: Mutex::default(),
            own_counts: Mutex::default(),
        })
    }

    pub fn set_cores(&self, cores: usize) {
        self.cores.store(cores.max(1), Ordering::SeqCst);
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
                let most = message["most"].as_u64().map_or(1, |most| (most as usize).max(1));
                // As if it had used everything already, so that it gets that at the beginning.
                members.push(Member {
                    number,
                    stream,
                    rank,
                    most,
                    processes,
                    counts: VecDeque::from([most.min(self.cores.load(Ordering::SeqCst))]),
                    share: 0,
                    told: None,
                    turn: (rank == Rank::Build).then(|| Turn::new(Instant::now())),
                    gives_way: false,
                    gave_way: None,
                });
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
        let shares = shares_of(self.cores.load(Ordering::SeqCst), own, &mut members, Instant::now());
        for (member, share) in members.iter_mut().zip(shares) {
            member.share = share;
            member.tell();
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
                        self.now.store((cores as usize).min(self.most), Ordering::SeqCst);
                        *lock(&self.has_answer.0) = true;
                        self.has_answer.1.notify_all();
                    }
                }
                // Until it is clear whether there still is a keeper, the last share counts. Otherwise, a build that pauses
                // would go on for a moment.
                *lock(&self.connection) = None;
            } else {
                self.now.store(self.most, Ordering::SeqCst);
            }
            std::thread::sleep(RETRY_INTERVAL);
        }
    }

    pub fn most(&self) -> usize {
        self.most
    }

    /// Whether somebody else has the turn. Then no new step may begin.
    pub fn is_paused(&self) -> bool {
        self.now() == 0
    }

    /// How many threads may be busy now, in all processes together. Zero during a pause.
    pub fn now(&self) -> usize {
        self.now.load(Ordering::SeqCst)
    }

    /// How many of them are left for one process.
    pub fn left_for(&self, process: u32) -> usize {
        let now = self.now();
        if now == 0 {
            return 0;
        }
        let others = lock(&self.processes).clone().into_iter().filter(|other| *other != process);
        // The thread that counts is busy itself.
        let count = |other| busy_threads(other).map(|busy| busy - usize::from(other == std::process::id() && busy > 0));
        let busy: usize = others.filter_map(|other| count(other).ok()).sum();
        now.saturating_sub(busy).max(1)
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
    fn builds_take_turns_only_if_they_have_to() {
        let start = Instant::now();
        for (count, places) in [(2, 2), (4, 2), (5, 2), (3, 1), (4, 3), (3, 0)] {
            let mut turns = vec![Turn::new(start); count];
            let mut worked = vec![0_u32; count];
            let mut longest = vec![Duration::ZERO; count];
            for step in 0..12_000 {
                let now = start + step * INTERVAL;
                take_turns(places, &mut turns.iter_mut().collect::<Vec<_>>(), now);
                let working = turns.iter().filter(|turn| turn.started.is_some()).count();
                assert!(working <= places.max(1), "{count} {places}");
                assert!(places == 0 || working == places.min(count), "{count} {places}");
                for (number, turn) in turns.iter().enumerate() {
                    match turn.started {
                        Some(_) => worked[number] += 1,
                        None => longest[number] = longest[number].max(now - turn.waiting_since),
                    }
                }
            }
            let bound = match places {
                0 => LONGEST_PAUSE + TURN * count as u32,
                _ => TURN * (count - places).div_ceil(places) as u32,
            };
            assert!(longest.iter().all(|pause| *pause <= bound + INTERVAL * 5), "{count} {places} {longest:?}");
            let (least, most) = (worked.iter().min().unwrap(), worked.iter().max().unwrap());
            assert!(*least > 0 && most - least <= 600, "{count} {places} {worked:?}");
        }
    }

    #[test]
    fn a_build_of_chosen_files_gives_way_and_a_check_does_not() {
        let start = Instant::now();
        for (ranks, most_working) in [
            // The check, one build of chosen files, and for a while the full build instead of the other one.
            (vec![Rank::Check, Rank::Files, Rank::Files, Rank::Build], 3),
            // Only checks fill the limit, so there is one too many for a moment.
            (vec![Rank::Check, Rank::Check, Rank::Check, Rank::Build], 4),
        ] {
            let mut members: Vec<Member> = (ranks.iter().enumerate())
                .map(|(number, &rank)| Member {
                    number: number as u64,
                    rank,
                    most: 1,
                    counts: VecDeque::from([1]),
                    turn: (rank == Rank::Build).then(|| Turn::new(start)),
                    ..build(UnixStream::pair().unwrap().0)
                })
                .collect();
            let (mut largest, mut worked) = (0, vec![0; ranks.len()]);
            for step in 0..12_000 {
                let shares = shares_of(3, 0, &mut members, start + step * INTERVAL);
                largest = largest.max(shares.iter().sum::<usize>());
                for (number, share) in shares.into_iter().enumerate() {
                    members[number].share = share;
                    // Everybody uses what they have, and stops at once.
                    members[number].counts = VecDeque::from([share]);
                    worked[number] += share;
                }
            }
            assert_eq!(largest, most_working, "{ranks:?}");
            assert_eq!(worked[0], 12_000, "a check has paused");
            assert!(worked[3] > 600, "{worked:?}");
            assert!(worked[1..3].iter().all(|time| *time > 10_000), "{worked:?}");
        }
    }

    fn build(stream: UnixStream) -> Member {
        Member {
            number: 0,
            stream,
            rank: Rank::Build,
            most: 8,
            processes: Vec::new(),
            counts: VecDeque::new(),
            share: 0,
            told: None,
            turn: None,
            gives_way: false,
            gave_way: None,
        }
    }

    /// Someone who doesn't read for a while loses the connection, and never keeps an old share.
    #[test]
    fn a_share_counts_as_told_only_after_the_whole_line() {
        let (stream, mut other) = UnixStream::pair().unwrap();
        stream.set_write_timeout(Some(INTERVAL)).unwrap();
        let mut member = build(stream);
        let mut lines = 0;
        while {
            member.tell();
            member.told.is_some()
        } {
            lines += 1;
            member.share = lines % 9;
            assert!(lines < 1_000_000, "it is never full");
        }
        let mut text = String::new();
        // This ends, so the connection has ended.
        std::io::Read::read_to_string(&mut other, &mut text).unwrap();
        assert_eq!(text.matches('\n').count(), lines);
    }

    /// A lost connection isn't the end of a pause, as long as there is a keeper.
    #[test]
    fn a_new_connection_goes_on_with_the_last_share() {
        let folder = PathBuf::from(format!("/tmp/loial-again-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let socket = socket_in(&folder);
        let listener = UnixListener::bind(&socket).unwrap();
        std::thread::scope(|scope| {
            let (sender, receiver) = std::sync::mpsc::channel();
            scope.spawn(move || {
                let (mut first, _) = listener.accept().unwrap();
                // Whoever can't even send its greeting connects again, and doesn't look for a share.
                BufReader::new(&first).read_line(&mut String::new()).unwrap();
                first.write_all(b"{\"cores\":0}\n{\"cor").unwrap();
                drop(first);
                let (mut second, _) = listener.accept().unwrap();
                receiver.recv().unwrap();
                second.write_all(b"{\"cores\":2}\n").unwrap();
                receiver.recv().unwrap();
            });
            let build = Cores::join(socket.clone(), Rank::Build, 8);
            // On a busy machine, joining can take longer than the time for which it waits.
            wait_for("the first share", || build.is_paused());
            for _ in 0..100 {
                assert!(build.is_paused(), "{}", build.now());
                std::thread::sleep(Duration::from_millis(5));
            }
            sender.send(()).unwrap();
            wait_for("the new share", || build.now() == 2);
            std::fs::remove_file(&socket).unwrap();
            sender.send(()).unwrap();
            wait_for("there is no keeper", || build.now() == 8);
        });
        std::fs::remove_dir_all(&folder).unwrap();
    }

    #[test]
    fn whoever_counts_takes_no_core() {
        let cores = Cores::alone(3);
        cores.add(std::process::id());
        // Other tests can be busy at times.
        wait_for("all three are left", || cores.left_for(0) == 3);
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
            // The full build and another one have no place beside four checks. The first news is that they pause.
            let checks: Vec<SharedCores> = (0..3).map(|_| Cores::join(socket_in(&folder), Rank::Check, 1)).collect();
            let start = Instant::now();
            let late = Cores::join(socket_in(&folder), Rank::Build, 8);
            assert!(late.is_paused() && start.elapsed() < Duration::from_secs(1));
            drop((late, checks));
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
