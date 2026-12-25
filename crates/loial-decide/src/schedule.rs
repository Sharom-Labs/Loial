//! The order of the checks on a machine with limited cores and memory, and what limits a build.
//!
//! The file with the longest chain of work behind it starts first, and smaller files fill the gaps. That isn't always
//! the best order, but the total time can be compared with two bounds that no order can beat.

use crate::{Build, File, State};
use alloc::vec::Vec;

/// What the check of a file is expected to need.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cost {
    /// Elapsed time with this number of cores.
    pub milliseconds: u64,
    pub cores: u64,
    pub megabytes: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Machine {
    pub cores: u64,
    pub megabytes: u64,
}

impl Cost {
    /// The cost on a machine that may have less than the file could use. Fewer cores take longer.
    pub fn on(self, machine: Machine) -> Cost {
        let cores = if self.cores > machine.cores { machine.cores } else { self.cores };
        let milliseconds = (self.milliseconds * self.cores).checked_div(cores).unwrap_or(self.milliseconds);
        let megabytes = if self.megabytes > machine.megabytes { machine.megabytes } else { self.megabytes };
        Cost { milliseconds, cores, megabytes }
    }
}

/// For each file, the time from its start to the end of the longest chain of files that need it.
///
/// Imports must have smaller numbers than the files that import them.
pub fn remaining_chains(imports: &[Vec<usize>], milliseconds: &[u64]) -> Vec<u64> {
    // First the longest chain after each file, then its own time is added.
    let mut chains: Vec<u64> = Vec::new();
    while chains.len() < imports.len() {
        chains.push(0);
    }
    let mut file = imports.len();
    while file > 0 {
        file -= 1;
        chains[file] += milliseconds[file];
        let mut position = 0;
        while position < imports[file].len() {
            let import = imports[file][position];
            if chains[import] < chains[file] {
                chains[import] = chains[file];
            }
            position += 1;
        }
    }
    chains
}

/// The ready file with the longest remaining chain that fits into what is free.
pub fn choose_next(build: &Build, costs: &[Cost], chains: &[u64], free: Machine) -> Option<usize> {
    let mut best: Option<usize> = None;
    let mut file = 0;
    while file < build.number_of_files() {
        let fits = costs[file].cores <= free.cores && costs[file].megabytes <= free.megabytes;
        if fits && build.state(file) == State::Ready {
            let is_better = match best {
                None => true,
                Some(other) => chains[file] > chains[other],
            };
            if is_better {
                best = Some(file);
            }
        }
        file += 1;
    }
    best
}

/// When each file starts and ends, if every guess about the costs is right.
pub struct Timeline {
    pub starts: Vec<u64>,
    pub ends: Vec<u64>,
    pub total: u64,
}

/// Plays through a build of all files. Returns nothing if the imports aren't in order.
pub fn simulate(imports: &[Vec<usize>], costs: &[Cost], machine: Machine) -> Option<Timeline> {
    let mut files = Vec::new();
    let mut fitted = Vec::new();
    let mut milliseconds = Vec::new();
    let mut starts = Vec::new();
    let mut ends = Vec::new();
    while files.len() < imports.len() {
        let file = files.len();
        files.push(File { imports: imports[file].clone(), is_new: true, uses: Vec::new() });
        fitted.push(costs[file].on(machine));
        milliseconds.push(fitted[file].milliseconds);
        starts.push(0);
        ends.push(0);
    }
    let chains = remaining_chains(imports, &milliseconds);
    let mut build = Build::new(files, 0)?;
    let mut free = machine;
    let mut now = 0;
    loop {
        build.update();
        while let Some(file) = choose_next(&build, &fitted, &chains, free) {
            build.start(file);
            free.cores -= fitted[file].cores;
            free.megabytes -= fitted[file].megabytes;
            starts[file] = now;
            ends[file] = now + fitted[file].milliseconds;
        }
        let Some(file) = first_to_end(&build, &ends) else { break };
        now = ends[file];
        build.finish(file, true, &[]);
        free.cores += fitted[file].cores;
        free.megabytes += fitted[file].megabytes;
    }
    Some(Timeline { starts, ends, total: now })
}

fn first_to_end(build: &Build, ends: &[u64]) -> Option<usize> {
    let mut first: Option<usize> = None;
    let mut file = 0;
    while file < ends.len() {
        if build.state(file) == State::Running {
            let is_earlier = match first {
                None => true,
                Some(other) => ends[file] < ends[other],
            };
            if is_earlier {
                first = Some(file);
            }
        }
        file += 1;
    }
    first
}

/// The chain of files that takes longest, from its first file to its last.
pub fn critical_chain(imports: &[Vec<usize>], milliseconds: &[u64]) -> Vec<usize> {
    let chains = remaining_chains(imports, milliseconds);
    let mut chain = Vec::new();
    // A file can follow the last one if it imports it and has all of the remaining time.
    let mut wanted = longest(&chains);
    let mut file = 0;
    while file < imports.len() {
        let follows = match chain.last() {
            None => true,
            Some(last) => imports[file].contains(last),
        };
        if follows && chains[file] == wanted {
            chain.push(file);
            wanted -= milliseconds[file];
        }
        file += 1;
    }
    chain
}

/// How much shorter the longest chain gets if this file is split into two independent halves.
pub fn saved_by_split(imports: &[Vec<usize>], milliseconds: &[u64], file: usize) -> u64 {
    let mut halved = milliseconds.to_vec();
    halved[file] -= halved[file] / 2;
    longest(&remaining_chains(imports, milliseconds)) - longest(&remaining_chains(imports, &halved))
}

/// The time that no order of the checks can beat: the longest chain, or all work divided by all cores.
pub fn lower_bounds(imports: &[Vec<usize>], costs: &[Cost], machine: Machine) -> (u64, u64) {
    let mut milliseconds = Vec::new();
    let mut work = 0;
    let mut file = 0;
    while file < imports.len() {
        let cost = costs[file].on(machine);
        milliseconds.push(cost.milliseconds);
        work += cost.milliseconds * cost.cores;
        file += 1;
    }
    let per_core = work.checked_div(machine.cores).unwrap_or(0);
    (longest(&remaining_chains(imports, &milliseconds)), per_core)
}

/// Guesses the cost of a file that was never checked, from its size and from similar files: pairs of size and cost.
/// Returns nothing without similar files.
///
/// It scales the similar file with the middle cost per size, so that single unusual files don't matter.
pub fn guess_cost(size: u64, similar: &[(u64, u64)]) -> Option<u64> {
    let mut candidate = 0;
    while candidate < similar.len() {
        let (candidate_size, candidate_cost) = similar[candidate];
        let mut cheaper = 0;
        let mut equal = 0;
        let mut other = 0;
        while other < similar.len() {
            // Compares cost per size without division.
            let left = similar[other].1 as u128 * at_least_one(candidate_size) as u128;
            let right = candidate_cost as u128 * at_least_one(similar[other].0) as u128;
            if left < right {
                cheaper += 1;
            } else if left == right {
                equal += 1;
            }
            other += 1;
        }
        let middle = similar.len() / 2;
        if cheaper <= middle && middle < cheaper + equal {
            return Some((candidate_cost as u128 * size as u128 / at_least_one(candidate_size) as u128) as u64);
        }
        candidate += 1;
    }
    None
}

fn at_least_one(number: u64) -> u64 {
    if number == 0 { 1 } else { number }
}

fn longest(chains: &[u64]) -> u64 {
    let mut longest = 0;
    let mut file = 0;
    while file < chains.len() {
        if chains[file] > longest {
            longest = chains[file];
        }
        file += 1;
    }
    longest
}
