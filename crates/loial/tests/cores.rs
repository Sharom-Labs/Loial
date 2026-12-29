//! Whether two builds and a check together keep to the limit of the server.
//!
//! This counts the threads of the processes from outside, as the system sees them. It needs a built worker, `lean`, and `lake`.

mod common;

use common::server::{Folder, pgrep, servers};
use common::settings::settings;
use loial::usage::{busy_threads, usage_of};
use serde_json::json;
use std::collections::HashMap;
use std::fs::File;

use std::process::{Child, Command};
use std::time::{Duration, Instant};

/// Everything that works for these commands: they, the server, and their workers.
fn processes(commands: &[u32]) -> Vec<u32> {
    let mut all = commands.to_vec();
    all.extend(servers(env!("CARGO_BIN_EXE_loial")));
    let parents: Vec<String> = all.iter().map(u32::to_string).collect();
    all.extend(pgrep(&["-P", &parents.join(",")]));
    // The server is also a child of the command that has started it.
    all.sort();
    all.dedup();
    all
}

/// What was seen from outside while several builds ran, and perhaps a check.
struct Seen {
    cores: usize,
    /// When it was, how many threads were running or ready to run, and how many commands ran.
    counts: Vec<(Duration, usize, usize)>,
    /// How much processor time all processes had used by then, also those that have ended.
    used: Vec<(Duration, Duration)>,
    check: Option<(Duration, Duration)>,
    /// For each process, the sum of its counts.
    by_process: HashMap<u32, usize>,
    /// For each process, how much processor time it had used at which time.
    each: HashMap<u32, Vec<(Duration, Duration)>>,
    /// What each build has written.
    outputs: Vec<String>,
    /// Until then, more than one command ran.
    end: Duration,
}

fn set_cores(folder: &Folder, cores: serde_json::Value) {
    let more = json!({"server": {"enabled": true}, "limits": {"cores": cores}});
    std::fs::write(folder.0.join("settings.toml"), settings(&folder.0.join("builds"), &more)).unwrap();
}

/// Longer than any single place where a thread can't stop yet.
const PERIOD: Duration = Duration::from_secs(5);

impl Seen {
    fn starts(&self) -> impl Iterator<Item = Duration> {
        (0..).map(Duration::from_secs).take_while(|from| *from + PERIOD < self.end)
    }

    fn average_threads(&self, from: Duration, to: Duration) -> f64 {
        let within: Vec<usize> =
            self.counts.iter().filter(|(time, _, _)| (from..to).contains(time)).map(|(_, busy, _)| *busy).collect();
        within.iter().sum::<usize>() as f64 / within.len().max(1) as f64
    }

    /// Average numbers of busy threads for all periods.
    fn threads(&self) -> Vec<f64> {
        self.starts().map(|from| self.average_threads(from, from + PERIOD)).collect()
    }

    /// The same in processor time.
    fn processors(&self) -> Vec<f64> {
        let by = |time: Duration| self.used.iter().find(|(then, _)| *then >= time);
        let cores = |from: Duration| {
            let ((first, before), (last, after)) = (by(from)?, by(from + PERIOD)?);
            Some((*after - *before).as_secs_f64() / (*last - *first).as_secs_f64())
        };
        self.starts().filter_map(cores).collect()
    }

    /// How long the number stayed above the limit each time, in milliseconds, the shortest first. A check changes what happens
    /// around it, so these can be asked for apart.
    fn stretches(&self, is_beside_check: bool) -> Vec<u128> {
        let is_beside = |time: Duration| self.check.is_some_and(|(from, to)| (from..to + PERIOD / 5).contains(&time));
        let (mut found, mut since) = (Vec::new(), None);
        for &(time, busy, _) in &self.counts {
            if busy > self.cores {
                since.get_or_insert(time);
            } else if let Some(from) = since.take()
                && is_beside(from) == is_beside_check
            {
                found.push((time - from).as_millis());
            }
        }
        found.sort();
        found
    }

    /// For each process with at least a tenth of all processor time, which are the workers of the builds, the longest time in which it did nothing, between its first and
    /// its last work. Less than a tenth of a core is nothing.
    fn pauses(&self) -> Vec<Duration> {
        let mut found = Vec::new();
        let all = self.used.last().unwrap().1;
        for samples in self.each.values() {
            if samples.last().unwrap().1 < all / 10 {
                continue;
            }
            let mut last_work = None;
            let mut longest = Duration::ZERO;
            for pair in samples.windows(2) {
                if pair[1].1 - pair[0].1 > (pair[1].0 - pair[0].0) / 10 {
                    longest = longest.max(last_work.map_or(Duration::ZERO, |last| pair[0].0 - last));
                    last_work = Some(pair[1].0);
                }
            }
            found.push(longest);
        }
        found
    }

    /// Processor time says whether the limit is used. Threads that are ready to run once hid that a build left one core alone.
    fn check_limit(&self) {
        let processors = self.processors();
        assert!(most(&processors) <= self.cores as f64 + 0.3, "{processors:.2?}");
        // The start has serial steps.
        let later = &processors[processors.len().min(3)..];
        let average = later.iter().sum::<f64>() / later.len() as f64;
        assert!(average >= self.cores as f64 * 0.7, "only {average:.2} cores: {processors:.2?}");
    }

    fn tell(&self, name: &str) {
        eprintln!("{name}, limit {}:", self.cores);
        eprintln!("  threads over 5 s: {:.1?}", self.threads());
        eprintln!("  cores over 5 s:   {:.1?}", self.processors());
        for (is_beside_check, name) in [(false, "builds alone"), (true, "beside the check")] {
            let all = self.stretches(is_beside_check);
            let at = |part: usize| all.get((all.len() * part / 100).min(all.len().saturating_sub(1))).copied();
            let (median, most) = (at(50).unwrap_or(0), at(100).unwrap_or(0));
            let late = at(95).unwrap_or(0);
            eprintln!(
                "  above the limit, {name}: {} times, median {median} ms, 95% {late} ms, worst {most} ms",
                all.len()
            );
        }
        let mut each: Vec<f64> = self
            .by_process
            .values()
            .map(|sum| *sum as f64 / self.counts.len() as f64)
            .filter(|busy| *busy > 0.02)
            .collect();
        each.sort_by(|one, two| two.total_cmp(one));
        eprintln!("  threads of each process over the whole time: {each:.2?}");
        if let Some((from, to)) = self.check {
            eprintln!("  the check ran from {from:.1?} to {to:.1?}");
        }
    }
}

/// Starts builds side by side, and a check when they are busy. They must still run then, and
/// for some time after it, also if nothing else runs on the machine.
fn watch(name: &str, builds: usize, cores: usize, has_check: bool) -> Seen {
    let files = if has_check || builds == 2 { 24 } else { 10 };
    watch_and(name, builds, cores, has_check, |folder, name| folder.add(name, files), |_, _, _| {})
}

/// `event` runs after each count, with the time and the commands.
fn watch_and(
    name: &str,
    builds: usize,
    cores: usize,
    has_check: bool,
    add: impl Fn(&Folder, &str) -> std::path::PathBuf,
    mut event: impl FnMut(&Folder, Duration, &[(String, Child)]),
) -> Seen {
    let folder = Folder::new(name);
    set_cores(&folder, json!(cores));
    let checked = folder.add("checked", 1);
    let mut commands: Vec<(String, Child)> = Vec::new();
    for number in 0..builds {
        let root = add(&folder, &format!("built{number}"));
        let output = File::create(folder.0.join(format!("output{number}"))).unwrap();
        let build = folder.loial(&root, &["build", "-j", "4"]).stderr(output).spawn().unwrap();
        commands.push((format!("build {number}"), build));
    }
    let start = Instant::now();
    let mut seen = Seen {
        cores,
        counts: Vec::new(),
        used: Vec::new(),
        check: None,
        by_process: HashMap::new(),
        end: Duration::ZERO,
        each: HashMap::new(),
        outputs: Vec::new(),
    };
    let mut used: HashMap<u32, Duration> = HashMap::new();
    let mut known = Vec::new();
    let mut last_look = None;
    loop {
        let now = start.elapsed();
        assert!(now < Duration::from_secs(600), "it takes too long");
        if last_look.is_none_or(|last: Instant| last.elapsed() > Duration::from_millis(300)) {
            last_look = Some(Instant::now());
            known = processes(&commands.iter().map(|(_, child)| child.id()).collect::<Vec<_>>());
            used.extend(known.iter().filter_map(|&id| Some((id, usage_of(id).ok()?.processor_time))));
            for (&id, &time) in used.iter().filter(|(id, _)| known.contains(id)) {
                seen.each.entry(id).or_default().push((now, time));
            }
            seen.used.push((now, used.values().sum()));
        }
        let each: Vec<(u32, usize)> = known.iter().filter_map(|&id| Some((id, busy_threads(id).ok()?))).collect();
        each.iter().for_each(|&(id, busy)| *seen.by_process.entry(id).or_default() += busy);
        let busy = each.iter().map(|(_, busy)| busy).sum();
        let mut running = 0;
        for (name, child) in &mut commands {
            match child.try_wait().unwrap() {
                None => running += 1,
                Some(status) => {
                    assert!(status.success(), "{name}");
                    if let Some((_, end)) = &mut seen.check
                        && name == "check"
                        && *end == Duration::MAX
                    {
                        *end = now;
                    }
                }
            }
        }
        seen.counts.push((now, busy, running));
        event(&folder, now, &commands);
        if running >= 2 {
            seen.end = now;
        }
        if running == 0 {
            break;
        }
        if has_check && seen.check.is_none() && now > Duration::from_secs(15) {
            seen.check = Some((now, Duration::MAX));
            let check = folder.loial(&checked, &["check", "-j", "4", "P/F0.lean"]).spawn().unwrap();
            commands.push(("check".into(), check));
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    let output = |number| std::fs::read_to_string(folder.0.join(format!("output{number}"))).unwrap();
    seen.outputs = (0..builds).map(output).collect();
    seen.tell(name);
    assert!(seen.end > Duration::from_secs(12), "the builds have ended too early");
    seen
}

fn most(values: &[f64]) -> f64 {
    values.iter().copied().fold(0.0, f64::max)
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn two_builds_keep_to_one_limit() {
    let seen = watch("two", 2, 3, false);
    seen.check_limit();
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn two_builds_and_a_check_keep_to_one_limit() {
    let seen = watch("limit", 2, 3, true);
    seen.check_limit();
}

#[test]
#[ignore = "needs Lean and a built worker"]
fn three_builds_and_a_check_keep_to_one_limit() {
    let seen = watch("three", 3, 4, true);
    seen.check_limit();
}

/// Five commands with a limit of four: the builds take turns, and the check doesn't.
#[test]
#[ignore = "needs Lean and a built worker"]
fn four_builds_give_way_to_a_check() {
    let seen = watch("four", 4, 4, true);
    seen.check_limit();
}

/// Each build has its turns, and says that it pauses.
#[test]
#[ignore = "needs Lean and a built worker"]
fn four_builds_take_turns_on_two_cores() {
    let seen = watch("turns", 4, 2, false);
    let pauses = seen.pauses();
    eprintln!("  longest time without work, for each process that worked: {pauses:.1?}");
    seen.check_limit();
    assert_eq!(pauses.len(), 4);
    // One turn of the others, and steps that can't stop before their end.
    assert!(pauses.iter().all(|pause| *pause <= Duration::from_secs(9)), "{pauses:.1?}");
    assert!(seen.outputs.iter().all(|output| output.contains("paused: other commands")), "{:?}", seen.outputs);
}

/// A new limit in the settings counts for builds that run already. With a mistake there, the earlier one does, and they say so.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_lower_limit_counts_at_once() {
    let (mistake, change) = (Duration::from_secs(10), Duration::from_secs(15));
    let (mut is_wrong, mut is_changed) = (false, false);
    // Enough that the builds go on for long after the change, also if nothing else runs on the machine.
    let add = |folder: &Folder, name: &str| folder.add(name, 32);
    let seen = watch_and("lower", 2, 4, false, add, |folder, now, _| {
        if now > change && !std::mem::replace(&mut is_changed, true) {
            set_cores(folder, json!(2));
        } else if now > mistake && !std::mem::replace(&mut is_wrong, true) {
            set_cores(folder, json!("two"));
        }
    });
    let processors = seen.processors();
    let (before, after) = (&processors[3..10], &processors[18..]);
    assert!(before.iter().sum::<f64>() / before.len() as f64 > 2.5, "{processors:.1?}");
    assert!(!after.is_empty() && most(after) <= 2.3, "{processors:.1?}");
    let has_told =
        |output: &String| output.contains("settings.toml, line ") && output.contains("keeps the earlier settings");
    assert!(seen.outputs.iter().all(has_told), "{:?}", seen.outputs);
}

/// The command of a build is stopped for a while, so it doesn't hear of its shares, and then goes on.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_build_that_did_not_listen_goes_on() {
    let signal = |commands: &[(String, Child)], signal| {
        // SAFETY: this only sends a signal to a process that this test has started, and that wasn't collected yet.
        assert_eq!(unsafe { libc::kill(commands[0].1.id() as i32, signal) }, 0);
    };
    let mut state = 0;
    let add = |folder: &Folder, name: &str| folder.add(name, 9);
    let seen = watch_and("deaf", 3, 1, false, add, |_, now, commands| {
        if state == 0 && now > Duration::from_secs(8) {
            signal(commands, libc::SIGSTOP);
            state = 1;
        } else if state == 1 && now > Duration::from_secs(20) {
            signal(commands, libc::SIGCONT);
            state = 2;
        }
    });
    // All of them have ended with success, or this wouldn't be reached.
    assert_eq!((state, seen.outputs.len()), (2, 3));
}

/// `lean` processes can't pause. So with turns, the total can be above the limit, by one of them for each paused build.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_lean_process_ends_its_file_before_a_pause() {
    let add = |folder: &Folder, name: &str| folder.add_for_lean(name, 5);
    let seen = watch_and("lean", 3, 1, false, add, |_, _, _| {});
    let processors = seen.processors();
    let average = processors.iter().sum::<f64>() / processors.len() as f64;
    eprintln!("  cores on average: {average:.2}");
    assert!(seen.outputs.iter().all(|output| output.contains("lean checks each file")), "{:?}", seen.outputs);
    assert!(most(&processors) <= 3.3, "{processors:.1?}");
}

/// Without the server, a build goes on by itself, and the next command starts a new one.
#[test]
#[ignore = "needs Lean and a built worker"]
fn a_build_outlives_the_server() {
    let folder = Folder::new("alone");
    set_cores(&folder, json!(2));
    let root = folder.add("one", 8);
    let server = || servers(env!("CARGO_BIN_EXE_loial"));
    let mut build = folder.loial(&root, &["build", "-j", "2"]).spawn().unwrap();
    // On a busy machine, it can take long until the build starts the server.
    let start = Instant::now();
    while server().is_empty() && start.elapsed() < Duration::from_secs(60) {
        std::thread::sleep(Duration::from_millis(50));
    }
    std::thread::sleep(Duration::from_secs(2));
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
    let folder = Folder::new("newer");
    set_cores(&folder, json!(2));
    let root = folder.add("one", 1);
    let other = folder.0.join("loial");
    std::fs::copy(env!("CARGO_BIN_EXE_loial"), &other).unwrap();
    let servers = |program: &str| servers(program).len();
    let (old, new) = (env!("CARGO_BIN_EXE_loial"), other.to_str().unwrap());
    assert!(folder.loial(&root, &["check", "P/F0.lean"]).status().unwrap().success());
    assert_eq!((servers(old), servers(new)), (1, 0));
    let mut command = Command::new(&other);
    command.args(["check", "P/F0.lean"]).current_dir(&root).env("TMPDIR", &folder.0);
    command.env("LOIAL_SETTINGS", folder.0.join("settings.toml")).env_remove("LOIAL_JOBS").env_remove("LOIAL_SERVER");
    assert!(command.output().unwrap().status.success());
    let start = Instant::now();
    while servers(old) > 0 {
        assert!(start.elapsed() < Duration::from_secs(10), "the old server is still there");
        std::thread::sleep(Duration::from_millis(50));
    }
    assert_eq!(servers(new), 1);
}
