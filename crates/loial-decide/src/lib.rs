//! Which files have to be rechecked, and when each of them can start.
//!
//! This crate only computes. It has no access to files, processes, clocks, or threads (`no_std` sees to that), and it
//! is written in plain loops over numbers and vectors, so that its two promises can be proved later:
//!
//! 1. If anything that a file used has changed in a module that it imports, the file is rechecked.
//! 2. No file starts before everything that it imports is done.
//!
//! Until then, the tests check these two sentences on random projects. [`schedule`] adds the order among files that
//! could start, within the limits of the machine.
#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod schedule;

use alloc::vec::Vec;

/// What is known about a file from the last time it was checked. Files and facts are numbered by the caller.
pub struct File {
    /// The files that it imports directly. Each has a smaller number than the file itself.
    pub imports: Vec<usize>,
    /// Its own text or options have changed, or it was never checked.
    pub is_new: bool,
    /// Every fact that its check depended on. A fact is anything that can change: a declaration, whether a name
    /// exists, or the `simp` lemmas of a module.
    pub uses: Vec<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    Waiting,
    /// It has to be checked, and everything that it imports is done.
    Ready,
    Running,
    /// Its old result is still right.
    Kept,
    Checked,
    /// It has errors, or something that it imports has.
    Failed,
}

pub struct Build {
    files: Vec<File>,
    states: Vec<State>,
    /// For each fact, whether it has changed in this build.
    changed: Vec<bool>,
}

impl Build {
    /// Returns nothing if a file imports itself or a file with a larger number, or uses a fact that doesn't exist.
    pub fn new(files: Vec<File>, number_of_facts: usize) -> Option<Build> {
        let mut states = Vec::new();
        let mut file = 0;
        while file < files.len() {
            if !all_below(&files[file].imports, file) || !all_below(&files[file].uses, number_of_facts) {
                return None;
            }
            states.push(State::Waiting);
            file += 1;
        }
        let mut changed = Vec::new();
        while changed.len() < number_of_facts {
            changed.push(false);
        }
        Some(Build { files, states, changed })
    }

    /// Decides about every file whose imports are done: it is ready, or its old result is kept.
    pub fn update(&mut self) {
        let mut file = 0;
        // One pass is enough, because imports have smaller numbers.
        while file < self.files.len() {
            if self.states[file] == State::Waiting {
                self.states[file] = self.decide(file);
            }
            file += 1;
        }
    }

    /// Starts the check of a file. Returns false, and does nothing, if the file isn't ready.
    pub fn start(&mut self, file: usize) -> bool {
        if file >= self.files.len() || self.states[file] != State::Ready {
            return false;
        }
        self.states[file] = State::Running;
        true
    }

    /// Ends the check of a file. `changed_facts` are those that are now different from the last build.
    ///
    /// Returns false, and does nothing, if the file isn't running or a fact doesn't exist.
    pub fn finish(&mut self, file: usize, succeeded: bool, changed_facts: &[usize]) -> bool {
        if file >= self.files.len() || self.states[file] != State::Running {
            return false;
        }
        if !all_below(changed_facts, self.changed.len()) {
            return false;
        }
        let mut position = 0;
        while position < changed_facts.len() {
            self.changed[changed_facts[position]] = true;
            position += 1;
        }
        self.states[file] = if succeeded { State::Checked } else { State::Failed };
        true
    }

    pub fn number_of_files(&self) -> usize {
        self.files.len()
    }

    pub fn state(&self, file: usize) -> State {
        self.states[file]
    }

    fn decide(&self, file: usize) -> State {
        let imports = &self.files[file].imports;
        let mut has_failed_import = false;
        let mut position = 0;
        while position < imports.len() {
            match self.states[imports[position]] {
                State::Waiting | State::Ready | State::Running => return State::Waiting,
                State::Failed => has_failed_import = true,
                State::Kept | State::Checked => {}
            }
            position += 1;
        }
        if has_failed_import {
            State::Failed
        } else if self.files[file].is_new || self.uses_something_changed(file) {
            State::Ready
        } else {
            State::Kept
        }
    }

    fn uses_something_changed(&self, file: usize) -> bool {
        let uses = &self.files[file].uses;
        let mut position = 0;
        while position < uses.len() {
            if self.changed[uses[position]] {
                return true;
            }
            position += 1;
        }
        false
    }
}

/// For each file, how many rounds have to be finished before it. Only requested files take a round of their own.
///
/// Imports must have smaller numbers than the files that import them.
pub fn rounds_before(imports: &[Vec<usize>], is_requested: &[bool]) -> Vec<usize> {
    let mut rounds: Vec<usize> = Vec::new();
    let mut file = 0;
    while file < imports.len() {
        let mut round = 0;
        let mut position = 0;
        while position < imports[file].len() {
            let import = imports[file][position];
            let after_import = if is_requested[import] { rounds[import] + 1 } else { rounds[import] };
            if after_import > round {
                round = after_import;
            }
            position += 1;
        }
        rounds.push(round);
        file += 1;
    }
    rounds
}

fn all_below(numbers: &[usize], limit: usize) -> bool {
    let mut position = 0;
    while position < numbers.len() {
        if numbers[position] >= limit {
            return false;
        }
        position += 1;
    }
    true
}
