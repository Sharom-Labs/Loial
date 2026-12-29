//! `loial check`: answers for the files of one project folder while they are being edited.
//!
//! An answer is about the sources as they were when the check began. Nothing is taken from memory or from a build unless
//! it was made from the same text, with the same options, and with imports that show the same. See `versions`.

use crate::axioms::{
    self, CompiledFile, InFile, KnownFindings, axioms_in, findings_from_json, found_in, refusal, request_for,
    request_for_packages,
};
use crate::build::{find_recordings, last_part, recordings_folder, theorem_names};
use crate::cores::{Rank, SharedCores};
use crate::experiment::recording_to_json;
use crate::header::parse_header;
use crate::hints::hints;
use crate::interface::{Inputs, PARTS, Record, Sorry};
use crate::lake::{Trace, hash_of_bytes, hash_of_file, source_hash};
use crate::memory::limit_for_worker;
use crate::module_graph::relative_module_path;
use crate::notes::{self, Note, read_notes};
use crate::plan::{Plan, Plans, in_parallel_on};
use crate::pool::{Pool, Running};
use crate::project::{Cache, Stamp, stamp};
use crate::recordings::{FINGERPRINTS, Recording, RecordingFile};
use crate::resident::join_cores;
use crate::settings::Settings;
use crate::versions::{Made, Seen, Version};
use crate::worker::{Event, Worker};
use crate::workspace::Workspace;
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs::File;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

/// How long a worker may take after a request to stop, before it is ended.
const STOP_LIMIT: Duration = Duration::from_secs(3);
/// How long loading imports may take. It has no commands that a time limit could count for.
const LOAD_LIMIT: Duration = Duration::from_secs(300);
/// How often a running check looks whether it is still wanted.
const LOOK_INTERVAL: Duration = Duration::from_millis(50);
const WAIT_INTERVAL: Duration = Duration::from_millis(10);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Passed,
    /// Lean has no errors for it, but it rests on `sorry` or on an axiom that isn't allowed.
    Unproved,
    Failed,
    /// Nothing can be said about the file.
    Incomplete,
}

/// Something that Lean says about a place in a file.
#[derive(Clone, Debug)]
pub struct Message {
    pub file: PathBuf,
    pub line: u64,
    pub column: u64,
    /// The command that it is about, if that has a name.
    pub declaration: Option<String>,
    pub severity: String,
    pub text: String,
}

/// The answer for one file.
#[derive(Clone, Debug)]
pub struct Report {
    pub file: PathBuf,
    pub verdict: Verdict,
    /// Why it isn't checked, or why it is rejected although Lean has no error for it.
    pub reason: Option<String>,
    pub messages: Vec<Message>,
    /// Whether something that isn't proved is an error.
    pub strict: bool,
    /// What isn't proved in the file and its imports: the modules, and why. In the first entry, it is the file itself, if that has
    /// something.
    pub unproved: Vec<(String, String)>,
    /// The same for the files that import it, and what else these import.
    pub importers_unproved: Vec<(String, String)>,
    /// What could help with the errors.
    pub hints: Vec<String>,
    /// All declarations of the file, also those that Lean makes itself.
    pub declarations: u64,
    /// Named commands whose proof or result is known from an earlier version.
    pub reused: u64,
    /// Named commands that Lean has worked on now.
    pub anew: u64,
    /// The time for the latter.
    pub own_milliseconds: u64,
    /// From the start of the command, or the end of the file before, until this answer.
    pub milliseconds: u64,
    /// Declarations that say something else than in the last build.
    pub changed: Vec<String>,
    pub added: Vec<String>,
    pub removed: Vec<String>,
    /// Theorems of the file and of its imports whose proofs were reused, so that their text wasn't run.
    pub untested: u64,
    /// Their names, with those of the file itself first.
    pub untested_names: Vec<String>,
    /// Those of them that the kernel had accepted in an earlier check, so that it wasn't asked again.
    pub skipped: u64,
    pub skipped_names: Vec<String>,
    pub importers_checked: u64,
    pub importers_failed: Vec<String>,
    /// Files that import this one, directly or not, and that see a change. They weren't checked.
    pub importers_open: u64,
}

impl Report {
    fn new(file: &Path, strict: bool) -> Report {
        Report {
            file: file.into(),
            verdict: Verdict::Incomplete,
            reason: None,
            messages: Vec::new(),
            strict,
            unproved: Vec::new(),
            importers_unproved: Vec::new(),
            hints: Vec::new(),
            declarations: 0,
            reused: 0,
            anew: 0,
            own_milliseconds: 0,
            milliseconds: 0,
            changed: Vec::new(),
            added: Vec::new(),
            removed: Vec::new(),
            untested: 0,
            untested_names: Vec::new(),
            skipped: 0,
            skipped_names: Vec::new(),
            importers_checked: 0,
            importers_failed: Vec::new(),
            importers_open: 0,
        }
    }
}

pub struct CheckRequest {
    pub files: Vec<PathBuf>,
    /// Files that don't exist anymore. Those that import them are checked, too.
    pub gone: Vec<PathBuf>,
    /// For each command of a file.
    pub limit: Duration,
    /// Reuse no proofs.
    pub fresh: bool,
    /// Go on with the files that import the given ones.
    pub importers: bool,
    pub settings: Settings,
    /// When the user started the command, in milliseconds since 1970.
    pub started: u64,
}

impl CheckRequest {
    /// Whether it is about one file, and somebody waits for the answer to go on with that.
    fn is_short(&self) -> bool {
        self.files.len() < 2 && self.gone.is_empty() && !self.importers
    }
}

/// The one who asked.
pub trait Asker {
    /// Says what is going on. This isn't part of the answer.
    fn say(&mut self, line: &str);
    /// A reason to stop, for example because the same file was asked for again.
    fn stop_reason(&mut self) -> Option<String>;
    /// Whether nothing else will be asked after this.
    fn is_ending(&self) -> bool;
}

pub struct Service {
    root: PathBuf,
    /// For files that the worker writes.
    scratch: PathBuf,
    cache: Arc<Cache>,
    plans: Plans,
    pool: Arc<Pool>,
    /// During a check, whether it has the right to use a worker, and the worker.
    has_turn: bool,
    /// What the check may use at the moment.
    cores: SharedCores,
    running: Option<Running>,
    /// For each module, the last version that a worker has made.
    made: BTreeMap<String, Made>,
    /// `lean_arguments` for all of these.
    arguments: Vec<String>,
    findings: Option<KnownFindings>,
    /// Modules with compiled files in which proofs were replayed. This is read only if a check depends on it.
    replayed: BTreeSet<String>,
    recordings: RecordingIndex,
    /// What the current check has spent its time on, for the log.
    laps: Laps,
}

/// Numbers the versions that workers have made. A worker knows them by these numbers, whichever worktree they are from.
static NEXT_VERSION: AtomicU64 = AtomicU64::new(1);

/// Whether the beginning of a compiled file names the same version of Lean, given as Lake writes it: `Lean 4.36.0, commit ...`.
fn has_commit(path: &Path, lean: &str) -> bool {
    let mut start = Vec::new();
    let read = File::open(path).and_then(|file| file.take(128).read_to_end(&mut start));
    let commit = lean.rsplit(' ').next().unwrap_or_default();
    read.is_ok() && memchr::memmem::find(&start, commit.as_bytes()).is_some()
}

/// Which file has recordings of which theorems. Files that are still the same aren't read again.
#[derive(Default)]
struct RecordingIndex {
    theorems: HashMap<PathBuf, (Option<Stamp>, HashSet<String>)>,
}

impl RecordingIndex {
    /// The recordings of a file: its own ones, and for theorems without any those of theorems with the same names.
    fn find(&mut self, root: &Path, module: &str, text: &str) -> Vec<Recording> {
        let folder = recordings_folder(root);
        let read = |path: &Path| {
            let file = RecordingFile::read(path).ok().filter(|file| file.fingerprints == FINGERPRINTS);
            file.map(|file| file.recordings).unwrap_or_default()
        };
        let own = folder.join(relative_module_path(module, "cbor"));
        let mut found = read(&own);
        let mut names = theorem_names(text);
        for recording in &found {
            names.remove(&last_part(&recording.declaration));
        }
        if names.is_empty() {
            return found;
        }
        let mut files = Vec::new();
        find_recordings(&folder, &mut files);
        files.sort();
        for path in files.iter().filter(|path| **path != own) {
            let now = stamp(path);
            if self.theorems.get(path).is_none_or(|(known, _)| *known != now) {
                let declarations = RecordingFile::declarations(path).unwrap_or_default();
                self.theorems.insert(path.clone(), (now, declarations.iter().map(|name| last_part(name)).collect()));
            }
            if !self.theorems[path].1.is_disjoint(&names) {
                found.extend(read(path).into_iter().filter(|one| names.contains(&last_part(&one.declaration))));
            }
        }
        let mut seen = HashSet::new();
        found.retain(|recording| seen.insert((recording.goal, recording.tactic)));
        found
    }
}

/// The parts of a check, one after the other, in milliseconds.
#[derive(Default)]
struct Laps {
    last: u64,
    parts: Vec<Value>,
}

impl Laps {
    fn start(&mut self, now: u64) {
        *self = Laps { last: now, parts: Vec::new() };
    }

    fn end(&mut self, part: &str) {
        let now = milliseconds_since_1970();
        self.parts.push(json!([part, now.saturating_sub(self.last)]));
        self.last = now;
    }
}

/// When the log of checks has this size, it starts anew.
const LOG_BYTES: u64 = 4_000_000;

/// Why a file has no result.
enum Problem {
    /// A name in the file can be that of a helper, and those of reused proofs are missing.
    NeedsHelpers(String),
    /// There is a `sorry` that nobody has written, so an error may have got lost with an earlier proof.
    LostError(String),
    /// The file is wrong. Without a reason, the messages say what is wrong.
    Failed(Option<String>),
    /// The check can't be finished.
    Stopped(String),
}

impl From<String> for Problem {
    fn from(text: String) -> Problem {
        Problem::Stopped(text)
    }
}

impl From<&str> for Problem {
    fn from(text: &str) -> Problem {
        Problem::Stopped(text.into())
    }
}

/// One request while it is worked on.
struct Check<'a> {
    seen: Seen,
    request: &'a CheckRequest,
    /// Whether proofs that were reused or replayed are taken from nowhere, not even from compiled files.
    is_exact: bool,
    asker: &'a mut dyn Asker,
    report: &'a mut Report,
}

impl Check<'_> {
    fn is_fresh(&self) -> bool {
        self.request.fresh || self.is_exact
    }

    /// The same for one module. Nothing is reused if Lean has already rejected its text with these inputs.
    fn is_fresh_for(&self, module: usize, inputs: &Inputs) -> bool {
        self.is_fresh() || self.seen.plan.faulty.fails(&self.seen.module(module).name, inputs.hash)
    }

    fn inputs(&self, module: usize) -> Result<Inputs, String> {
        let inputs = self.seen.plan.inputs(module, &self.seen.interfaces);
        inputs.ok_or_else(|| format!("an import of {} isn't known", self.seen.module(module).name))
    }
}

impl Service {
    pub fn new(root: &Path, scratch: &Path, cache: Arc<Cache>, pool: Arc<Pool>) -> Service {
        Service {
            root: root.into(),
            scratch: scratch.into(),
            cache,
            plans: Plans::default(),
            pool,
            has_turn: false,
            cores: SharedCores::alone(1),
            running: None,
            made: BTreeMap::new(),
            arguments: Vec::new(),
            findings: None,
            replayed: BTreeSet::new(),
            recordings: RecordingIndex::default(),
            laps: Laps::default(),
        }
    }

    /// Waits until it is this request's turn and a worker is free, or until there is a reason not to go on. `is_short` says
    /// whether one file was asked for.
    fn take_turn(&mut self, is_short: bool, settings: &Settings, asker: &mut dyn Asker) -> Result<(), String> {
        if self.has_turn {
            return Ok(());
        }
        let ticket = self.pool.wait(&self.root, is_short);
        let mut has_waited = false;
        let mut running = loop {
            if let Some(running) = self.pool.lend(&ticket) {
                break running;
            }
            if !std::mem::replace(&mut has_waited, true) {
                asker.say("waiting: checks of other worktrees are running");
            }
            asker.stop_reason().map_or(Ok(()), Err)?;
            std::thread::sleep(WAIT_INTERVAL);
        };
        self.has_turn = true;
        self.cores = join_cores(settings, Rank::Check);
        if let Some(running) = &mut running {
            running.serve(&self.root, self.cores.get());
        }
        self.running = running;
        Ok(())
    }

    /// Gives the worker back.
    fn end_turn(&mut self) {
        if std::mem::replace(&mut self.has_turn, false) {
            self.pool.give_back(self.running.take());
            self.cores = SharedCores::alone(1);
        }
    }

    /// For the end, also after a failure. Then a worker that is still here can be in any state, so nobody gets it.
    pub fn end(&mut self) {
        self.stop_worker();
        self.end_turn();
    }

    /// A check of many files lets one of a single file pass before each of its files.
    fn let_others_pass(&mut self, check: &mut Check) -> Result<(), String> {
        let is_short = check.request.is_short();
        if !is_short && self.pool.has_short() {
            self.end_turn();
        }
        self.take_turn(is_short, &check.request.settings, check.asker)
    }

    fn stop_worker(&mut self) {
        if let Some(running) = self.running.take() {
            running.worker.stop();
        }
    }

    /// Answers for each file of the request.
    pub fn check(&mut self, request: &CheckRequest, asker: &mut dyn Asker) -> Result<Vec<Report>, String> {
        self.take_turn(request.is_short(), &request.settings, asker)?;
        let mut reports = Vec::new();
        let mut started = request.started;
        if self.arguments != request.settings.arguments {
            self.arguments.clone_from(&request.settings.arguments);
            self.made.clear();
        }
        let mut files = request.files.clone();
        if !request.gone.is_empty() {
            files.extend(self.importers_of_gone(request, asker)?);
            files.sort_unstable();
            files.dedup();
        }
        for file in &files {
            let mut report = Report::new(file, request.settings.strict);
            self.laps.start(started);
            self.laps.end("start");
            let mut result = self.check_file(file, request, false, asker, &mut report);
            let reason = match &result {
                Err(Problem::NeedsHelpers(name)) => Some(format!("{name} can be the name of a helper")),
                Err(Problem::LostError(reason)) => Some(reason.clone()),
                _ => None,
            };
            if let Some(reason) = reason {
                asker.say(&format!("{reason}, so everything is checked without earlier proofs"));
                report = Report::new(file, request.settings.strict);
                result = self.check_file(file, request, true, asker, &mut report);
            }
            report.verdict = match result {
                Ok(()) if report.unproved.is_empty() => Verdict::Passed,
                Ok(()) => Verdict::Unproved,
                Err(Problem::Failed(reason)) => {
                    report.reason = reason;
                    Verdict::Failed
                }
                Err(Problem::Stopped(reason) | Problem::LostError(reason)) => {
                    report.reason = Some(reason);
                    Verdict::Incomplete
                }
                Err(Problem::NeedsHelpers(name)) => {
                    report.reason = Some(format!("{name} can be the name of a helper that is missing"));
                    Verdict::Incomplete
                }
            };
            let now = milliseconds_since_1970();
            report.milliseconds = now.saturating_sub(started);
            started = now;
            self.laps.end("end");
            self.write_log(file, &report);
            reports.push(report);
        }
        if let Some(running) = &mut self.running {
            let used = running.worker.usage().private_bytes;
            let limit = limit_for_worker(&request.settings, used);
            if used > limit {
                asker.say(&format!("the worker had {} MB, and its limit is {} MB", used >> 20, limit >> 20));
                if !running.shrink(&request.settings) {
                    self.stop_worker();
                    asker.say("the next check starts a new one");
                }
            }
        }
        self.end_turn();
        Ok(reports)
    }

    fn importers_of_gone(&self, request: &CheckRequest, asker: &mut dyn Asker) -> Result<Vec<PathBuf>, String> {
        let asker = std::cell::RefCell::new(asker);
        let workspace = Workspace::read(&self.root, &|line| asker.borrow_mut().say(line))?;
        let imports = Plan::read_own(&workspace, &self.cache, self.cores.now())?;
        let importers = imports.importers_of(&workspace.names_of_all(&request.gone));
        if request.files.is_empty() && importers.is_empty() {
            return Err(
                "only deleted files differ from the last commit, and no file of the project imports them. `loial \
                        build` builds the project"
                    .into(),
            );
        }
        Ok(importers.iter().filter_map(|module| workspace.source_of(module)).collect())
    }

    /// Notes what a check has spent its time on. It is only for whoever works on Loial, so problems don't matter.
    fn write_log(&mut self, file: &Path, report: &Report) {
        let path = self.root.join(".lake/build/loial/checks.jsonl");
        let is_full = path.metadata().is_ok_and(|data| data.len() > LOG_BYTES);
        let log = File::options().create(true).append(!is_full).write(true).truncate(is_full).open(path);
        let entry = json!({
            // When it ended, in milliseconds since 1970: the pauses between checks say how long an idle worker is worth its memory.
            "at": milliseconds_since_1970(),
            "file": file, "milliseconds": report.milliseconds, "leanMilliseconds": report.own_milliseconds,
            "parts": std::mem::take(&mut self.laps.parts),
        });
        let _ = log.map(|mut log| writeln!(log, "{entry}"));
    }

    fn check_file(
        &mut self,
        file: &Path,
        request: &CheckRequest,
        is_exact: bool,
        asker: &mut dyn Asker,
        report: &mut Report,
    ) -> Result<(), Problem> {
        let mut workspace = {
            let asker = std::cell::RefCell::new(&mut *asker);
            Workspace::read(&self.root, &|line| asker.borrow_mut().say(line))?
        };
        self.laps.end("project");
        let Some(target) = workspace.module_of(file).or_else(|| workspace.add_file(file)) else {
            return Err(Problem::Stopped("it belongs to no library of the project".into()));
        };
        let workspace = Arc::new(workspace);
        let jobs = self.cores.now();
        // An import that doesn't exist or can't be read is a mistake in the sources, at any depth.
        let plan =
            self.plans.read(&workspace, std::slice::from_ref(&target), &request.settings.arguments, &self.cache, jobs);
        let plan = plan.map_err(|problem| Problem::Failed(Some(problem)))?;
        self.laps.end("imports of all files");
        let mut check = Check { seen: Seen::new(plan), request, is_exact, asker, report };
        let number = check.seen.plan.find(&target).ok_or_else(|| format!("{target} isn't in the plan"))?;
        let result = self.check_target(&mut check, number);
        // A file that was changed meanwhile isn't rejected either: the errors are about a text that is gone.
        let changed = self.changed_since(&check.seen);
        if !changed.is_empty() {
            return Err(Problem::Stopped(format!("changed during the check: {}", changed.join(", "))));
        }
        if matches!(result, Err(Problem::Failed(_))) {
            let plan = &check.seen.plan;
            let is_imported = |module: &str| plan.find(module).is_some();
            check.report.hints = hints(&workspace, &check.report.messages, jobs, is_imported);
        }
        self.laps.end("changes meanwhile, hints");
        result?;
        let result = self.check_importers(&mut check, &target);
        self.laps.end("importers");
        result
    }

    /// Looks at all files again that went into the answer.
    fn changed_since(&self, seen: &Seen) -> Vec<String> {
        let is_changed = |&number: &usize| {
            let then = &seen.module(number).source;
            // Another program can have built it, before or after the worker has read it.
            let is_replaced = |paths: &[PathBuf], then: &[u64]| {
                paths.first().is_some_and(|path| *path == seen.plan.compiled_path(number, PARTS[0]))
                    && seen.plan.record(number, None, &self.cache).is_none_or(|now| now.outputs.parts != then)
            };
            let is_made = |version: &Version| match version {
                Version::Made(made) => !made.is_current(),
                Version::Compiled { paths, parts, .. } => is_replaced(paths, parts),
            };
            !self.cache.source(&then.path).is_ok_and(|now| now.hash == then.hash)
                || seen.versions[number].as_ref().is_some_and(is_made)
        };
        let local = (0..seen.plan.modules.len()).filter(|&number| seen.plan.is_own(number));
        local.filter(is_changed).map(|number| seen.module(number).name.clone()).collect()
    }

    fn check_target(&mut self, check: &mut Check, target: usize) -> Result<(), Problem> {
        if self.running.is_none() {
            // A new process has read none of these small files, and there are thousands of them.
            let (plan, cache) = (&check.seen.plan, &self.cache);
            let modules: Vec<usize> = (0..plan.modules.len()).collect();
            in_parallel_on(&modules, &self.cores, |&module| {
                plan.record(module, None, cache).and_then(|record| plan.locate(module, None, &record, cache)).is_some()
            });
        }
        for module in 0..check.seen.plan.modules.len() {
            if module != target {
                self.resolve(check, module)?;
            }
        }
        self.laps.end("compiled files");
        let inputs = check.inputs(target)?;
        let known = self.made_version(check, target, &inputs).filter(|_| !check.is_fresh_for(target, &inputs));
        let made = match known {
            Some(made) => made,
            None => self.check_module(check, target, &inputs, true)?,
        };
        let answer = &made.answer;
        check.report.declarations = answer["declarations"].as_u64().unwrap_or(0);
        if answer["compared"] == true {
            check.report.changed = texts_in(&answer["changed"]);
            check.report.added = texts_in(&answer["added"]);
            check.report.removed = texts_in(&answer["removed"]);
        }
        check.seen.set(target, Version::Made(Box::new(made.clone())), made.interface.clone());
        let others = check.seen.versions.iter().enumerate().filter(|&(number, _)| number != target);
        let versions = std::iter::once(&check.seen.versions[target]).chain(others.map(|(_, version)| version));
        let made = versions.flatten().filter_map(|version| match version {
            Version::Made(made) => Some(made),
            Version::Compiled { .. } => None,
        });
        let (mut untested, mut skipped) = (Vec::new(), Vec::new());
        for made in made {
            untested.extend(made.untested.iter().cloned());
            skipped.extend(made.skipped.iter().cloned());
        }
        (check.report.untested, check.report.skipped) = (untested.len() as u64, skipped.len() as u64);
        (check.report.untested_names, check.report.skipped_names) = (untested, skipped);
        // In every answer, also if nothing is checked anew.
        self.look_for_axioms(check, target)?;
        self.laps.end("axioms");
        let refusals = self.refusals(check);
        let result = match refusals.first().filter(|_| check.request.settings.strict) {
            None => Ok(()),
            Some((number, reason)) if *number == target => Err(Problem::Failed(Some(reason.clone()))),
            Some((number, reason)) => {
                let name = &check.seen.module(*number).name;
                Err(Problem::Failed(Some(format!("its import {name} has {reason}"))))
            }
        };
        let (own, others): (Vec<_>, Vec<_>) = refusals.into_iter().partition(|(number, _)| *number == target);
        let named = |(number, reason): (usize, String)| (check.seen.module(number).name.clone(), reason);
        check.report.unproved = own.into_iter().chain(others).map(named).collect();
        result
    }

    /// The modules in which something isn't proved, with the reasons.
    fn refusals(&self, check: &Check) -> Vec<(usize, String)> {
        let allowed = &check.request.settings.axioms;
        let found = |number: usize| match check.seen.versions[number].as_ref()? {
            Version::Made(made) => {
                let in_file = self.findings.as_ref().and_then(|findings| findings.get(&made.interface.parts));
                let mut own = made.findings.clone();
                own.extend(in_file.unwrap_or_default().own.into_iter().filter(|found| !made.findings.contains(found)));
                Some(InFile { own, ..InFile::default() })
            }
            Version::Compiled { parts, .. } if check.seen.plan.is_own(number) => self.findings.as_ref()?.get(parts),
            Version::Compiled { .. } => None,
        };
        let found: Vec<Option<InFile>> = (0..check.seen.versions.len()).map(found).collect();
        let explained = axioms_in(found.iter().flatten().map(|found| &found.own));
        let reasons = found.into_iter().enumerate();
        let reasons = reasons.filter_map(|(number, found)| {
            let skip = check.seen.plan.kernel_skip(number).filter(|_| check.seen.plan.is_own(number));
            let refusal = refusal(&found?.settled(&explained), allowed);
            let reasons: Vec<String> = refusal.into_iter().chain(skip).collect();
            (!reasons.is_empty()).then(|| (number, reasons.join("; ")))
        });
        reasons.collect()
    }

    /// Finds or makes a version of a module whose imports are known. Returns whether it was checked now.
    fn resolve(&mut self, check: &mut Check, module: usize) -> Result<bool, Problem> {
        let inputs = check.inputs(module)?;
        if let Some((version, parts)) = self.find(check, module, &inputs)? {
            check.seen.set(module, version, inputs.interface(parts));
            return Ok(false);
        }
        let name = check.seen.module(module).name.clone();
        check.asker.say(&format!("checking {name}, too"));
        let made = self.check_module(check, module, &inputs, false).map_err(|problem| match problem {
            Problem::Failed(reason) => {
                let reason = reason.map_or(String::new(), |reason| format!(": {reason}"));
                Problem::Failed(Some(format!("its import {name} has errors{reason}")))
            }
            stopped => stopped,
        })?;
        let interface = made.interface.clone();
        check.seen.set(module, Version::Made(Box::new(made)), interface);
        Ok(true)
    }

    /// A version that was made from exactly these inputs.
    fn find(&mut self, check: &Check, module: usize, inputs: &Inputs) -> Result<Option<(Version, Vec<u64>)>, Problem> {
        let plan = &check.seen.plan;
        if !check.seen.plan.is_own(module) {
            let record = plan.record(module, None, &self.cache);
            let Some(record) = record else {
                return Err(Problem::Stopped(plan.package_problem(module, "has no compiled file")));
            };
            // Lake hashes what such a library needs besides Lean files, which only Lake knows.
            if record.inputs != inputs.hash && !plan.library(module).has_targets {
                return Err(Problem::Stopped(plan.package_problem(module, "was compiled from something else")));
            }
            let name = &check.seen.module(module).name;
            let is_known =
                self.running.as_ref().is_some_and(|worker| worker.packages.get(name) == Some(&record.inputs));
            // The worker finds these files itself.
            if !is_known && plan.locate(module, None, &record, &self.cache).is_none() {
                return Err(Problem::Stopped(plan.package_problem(module, "has no compiled file")));
            }
            let parts = record.outputs.parts.clone();
            return Ok(Some((Version::compiled(Vec::new(), parts.clone()), parts)));
        }
        let folders =
            std::iter::once(None).chain(check.request.settings.compiled.iter().map(|path| Some(path.as_path())));
        // What is known about replays is known only for the project's own folder.
        let has_replays = check.is_exact && self.replayed.contains(&check.seen.module(module).name);
        let is_usable = |folder: &Option<&Path>| !check.is_exact || folder.is_none() && !has_replays;
        for folder in folders.filter(|_| plan.is_open(module)).filter(is_usable) {
            if let Some(record) = plan.record(module, folder, &self.cache)
                && record.inputs == inputs.hash
                && record.sorry == Sorry::NotNamed
                && let Some(paths) = plan.locate(module, folder, &record, &self.cache)
            {
                let parts = record.outputs.parts.clone();
                return Ok(Some((Version::compiled(paths, parts.clone()), parts)));
            }
        }
        let made = self.made_version(check, module, inputs);
        let made = made
            .filter(|made| !check.is_fresh_for(module, inputs) || made.untested.is_empty() && made.skipped.is_empty());
        Ok(made.map(|made| {
            let parts = made.interface.parts.clone();
            (Version::Made(Box::new(made)), parts)
        }))
    }

    /// What a module shows according to the records, without a look at the compiled files. That is enough to count the
    /// importers that are still to be checked, and only for that: no verdict may rest on it.
    fn recorded(&self, check: &Check, module: usize, inputs: &Inputs) -> Option<Vec<u64>> {
        let plan = &check.seen.plan;
        let is_own = plan.is_own(module);
        let others = check.request.settings.compiled.iter().filter(|_| is_own).map(|path| Some(path.as_path()));
        let mut records =
            std::iter::once(None).chain(others).filter_map(|folder| plan.record(module, folder, &self.cache));
        let fits = |record: &Arc<Record>| {
            (record.inputs == inputs.hash || !is_own && plan.library(module).has_targets)
                && !(is_own && (record.sorry != Sorry::NotNamed || !plan.is_open(module)))
        };
        let record = records.find(fits).map(|record| record.outputs.parts.clone());
        record.or_else(|| self.made_version(check, module, inputs).map(|made| made.interface.parts))
    }

    fn made_version(&self, check: &Check, module: usize, inputs: &Inputs) -> Option<Made> {
        let made = self.made.get(&check.seen.module(module).name)?;
        (made.inputs == inputs.hash && made.is_current()).then(|| made.clone())
    }

    /// Makes sure that it is known for each compiled file of the project whether something in it isn't proved.
    fn look_for_axioms(&mut self, check: &mut Check, target: usize) -> Result<(), Problem> {
        let path = self.root.join(axioms::FILE);
        let mut findings = self.findings.take().unwrap_or_else(|| KnownFindings::read(path));
        let result = self.find_axioms(check, target, &mut findings);
        self.findings = Some(findings);
        result
    }

    fn find_axioms(&mut self, check: &mut Check, target: usize, findings: &mut KnownFindings) -> Result<(), Problem> {
        let (mut files, mut packages, mut paths_of) = (Vec::new(), Vec::new(), HashMap::new());
        for (module, version) in check.seen.versions.iter().enumerate() {
            let Some(Version::Compiled { paths, parts, .. }) = version else { continue };
            let file = CompiledFile { module, parts: parts.clone() };
            if check.seen.plan.is_own(module) {
                paths_of.insert(module, paths.iter().take(3).cloned().collect::<Vec<_>>());
                files.push(file);
            } else {
                packages.push(file);
            }
        }
        let open = findings.unknown_packages(&packages);
        if !open.is_empty() {
            let plan = &check.seen.plan;
            let data_of = |file: &CompiledFile| {
                let record = plan.record(file.module, None, &self.cache)?;
                Some(plan.locate(file.module, None, &record, &self.cache)?.into_iter().take(3).collect())
            };
            let paths: Option<Vec<Vec<PathBuf>>> = open.iter().map(data_of).collect();
            let paths = paths.ok_or("a package has no compiled file")?;
            let request = request_for_packages(&paths, plan.workspace.writes_axioms(), self.cores.now());
            for (file, found) in open.iter().zip(self.ask_for_axioms(check, target, &request, open.len())?) {
                findings.add_package(file, found);
            }
            findings.write();
        }
        findings.set_packages(&packages);
        let opened = check.seen.plan.opened_packages();
        let writes_axioms = check.seen.plan.workspace.writes_axioms();
        for file in &packages {
            let is_whole = opened.contains(&file.module) || findings.is_incomplete(file);
            if !is_whole && (writes_axioms || !findings.has_foreign()) {
                continue;
            }
            let plan = &check.seen.plan;
            let is_open = !findings.knows_whole(file);
            let record = is_open.then(|| plan.record(file.module, None, &self.cache)).flatten();
            let paths = record.and_then(|record| plan.locate(file.module, None, &record, &self.cache));
            let paths = || Ok(paths.ok_or("a package has no compiled file")?.into_iter().take(3).collect());
            let mut problem = None;
            let mut ask = |request: &Value| match self.ask_for_axioms(check, target, request, 1) {
                Ok(mut found) => found.pop().ok_or_else(|| "no answer about a package".to_string()),
                Err(other) => {
                    problem = Some(other);
                    Err(String::new())
                }
            };
            let result = findings.add_whole(file, !is_whole, &mut ask, paths);
            if let Some(problem) = problem {
                return Err(problem);
            }
            result?;
        }
        if !writes_axioms && findings.has_foreign() {
            // The worker knows of the files checked here only what they declare and name themselves, and not what is behind the
            // declarations of packages.
            for (module, version) in check.seen.versions.iter().enumerate() {
                if let Some(Version::Made(made)) = version {
                    paths_of.insert(module, made.paths.iter().take(3).cloned().collect());
                    files.push(CompiledFile { module, parts: made.interface.parts.clone() });
                }
            }
        }
        let open = findings.unknown(&files);
        if !open.is_empty() {
            let paths: Vec<Vec<PathBuf>> = open.iter().map(|file| paths_of[&file.module].clone()).collect();
            let request = request_for(&paths, findings, self.cores.now());
            for (file, found) in open.iter().zip(self.ask_for_axioms(check, target, &request, open.len())?) {
                findings.add(file, found);
            }
            findings.write();
        }
        Ok(())
    }

    fn ask_for_axioms(
        &mut self,
        check: &mut Check,
        target: usize,
        request: &Value,
        count: usize,
    ) -> Result<Vec<Value>, Problem> {
        self.start_worker(check, target)?;
        let Some(running) = &mut self.running else { return Err("there is no worker".to_string().into()) };
        Ok(found_in(&running.worker.ask(request, LOAD_LIMIT)?.value, count)?)
    }

    /// Looks which files import `target`, directly or not, and aren't up to date with it. With `importers`, these are
    /// checked, and otherwise only counted.
    fn check_importers(&mut self, check: &mut Check, target: &str) -> Result<(), Problem> {
        let workspace = check.seen.plan.workspace.clone();
        let jobs = self.cores.now();
        let importers = Plan::read_own(&workspace, &self.cache, jobs)?.with_importers(vec![target.into()]);
        if importers.len() < 2 {
            return Ok(());
        }
        let plan = match self.plans.read(&workspace, &importers, &check.request.settings.arguments, &self.cache, jobs) {
            Ok(plan) => plan,
            Err(problem) if check.request.importers => {
                return Err(Problem::Failed(Some(format!("a file that imports it is wrong: {problem}"))));
            }
            Err(_) => {
                check.report.importers_open = importers.len() as u64 - 1;
                return Ok(());
            }
        };
        let known = std::mem::replace(&mut check.seen, Seen::new(plan));
        for (number, module) in known.plan.modules.iter().enumerate() {
            if let Some(place) = check.seen.plan.find(&module.name)
                && let (Some(version), Some(interface)) = (&known.versions[number], &known.interfaces[number])
            {
                check.seen.set(place, version.clone(), interface.clone());
            }
        }
        let importers: Vec<usize> = importers.iter().filter_map(|name| check.seen.plan.find(name)).collect();
        for module in 0..check.seen.plan.modules.len() {
            if check.seen.versions[module].is_some() {
                continue;
            }
            let is_importer = importers.contains(&module);
            let imports = &check.seen.module(module).imports;
            if imports.iter().flatten().any(|&import| check.seen.interfaces[import].is_none()) {
                check.report.importers_open += u64::from(is_importer);
                continue;
            }
            if !check.request.importers {
                let inputs = check.inputs(module)?;
                match self.recorded(check, module, &inputs) {
                    Some(parts) => {
                        let version = Version::compiled(Vec::new(), parts.clone());
                        check.seen.set(module, version, inputs.interface(parts));
                    }
                    None => check.report.importers_open += u64::from(is_importer),
                }
                continue;
            }
            match self.resolve(check, module) {
                Ok(is_checked) => check.report.importers_checked += u64::from(is_checked && is_importer),
                Err(Problem::Failed(reason)) => {
                    let reason = reason.unwrap_or_default();
                    check.report.importers_failed.push(reason.replace("its import ", ""));
                }
                Err(stopped) => return Err(stopped),
            }
        }
        if check.request.importers {
            if let Some(&last) = importers.last() {
                self.look_for_axioms(check, last)?;
            }
            for (number, reason) in self.refusals(check) {
                let name = check.seen.module(number).name.clone();
                if check.request.settings.strict {
                    check.report.importers_failed.push(format!("{name} has {reason}"));
                }
                if !check.report.unproved.iter().any(|(known, _)| *known == name) {
                    check.report.importers_unproved.push((name, reason));
                }
            }
            let changed = self.changed_since(&check.seen);
            if !changed.is_empty() {
                return Err(Problem::Stopped(format!("changed during the check: {}", changed.join(", "))));
            }
        }
        let failed = &check.report.importers_failed;
        if failed.is_empty() {
            return Ok(());
        }
        Err(Problem::Failed(Some(format!(
            "it has no errors itself, but files that import it do: {}",
            failed.join(", ")
        ))))
    }

    /// Whether helpers of proofs can be missing in what the checked file sees, or in itself.
    fn lacks_helpers(&mut self, check: &Check, answer: &Value) -> bool {
        let notes = read_notes(&self.root);
        self.replayed = notes.into_iter().filter(|(_, note)| note.replayed > 0).map(|(name, _)| name).collect();
        let is_lacking = |(number, version): (usize, &Option<Version>)| match version {
            Some(Version::Made(made)) => !made.untested.is_empty(),
            Some(Version::Compiled { .. }) if check.seen.plan.is_own(number) => {
                let is_elsewhere = !check.is_exact && !check.request.settings.compiled.is_empty();
                is_elsewhere || self.replayed.contains(&check.seen.module(number).name)
            }
            _ => false,
        };
        !texts_in(&answer["untested"]).is_empty() || check.seen.versions.iter().enumerate().any(is_lacking)
    }

    /// What the last build of a module was made from, if that is known for sure. Without it, none of its proofs is reused.
    ///
    /// Lake's record has one hash of the text, the options, the version of Lean, and everything that the imports show, also those
    /// of imports. So if the hash is the same with the old text and with the imports as they are on the disk now, these are the ones
    /// that Lean saw. Otherwise one of them was built again, or something else has changed, and nobody can say what.
    fn last_build(&self, check: &Check, module: usize, now: &str) -> Option<LastBuild> {
        let plan = &check.seen.plan;
        let name = &check.seen.module(module).name;
        let record = plan.record(module, None, &self.cache)?;
        let source = &check.seen.module(module).source;
        let text = compiled_text(&plan.compiled_path(module, "trace"), name, now, &source.path)?;
        if parse_header(&text).ok()? != source.header {
            return None;
        }
        let mut files = Vec::new();
        let mut note = |number: usize, record: &Record| {
            let paths = plan.locate(number, None, record, &self.cache)?;
            files.extend(paths.iter().cloned().zip(record.outputs.parts.iter().copied()));
            Some(Version::compiled(paths, record.outputs.parts.clone()))
        };
        note(module, &record)?;
        let mut changed = Vec::new();
        let mut then = check.seen.interfaces.clone();
        // Each import comes before those that import it.
        for import in check.seen.local_imports(module) {
            let old = plan.record(import, None, &self.cache)?;
            let seen = check.seen.versions[import].as_ref()?;
            if seen.parts() != old.outputs.parts {
                // Lean reads a triple as a pair in a pair.
                let both = json!([note(import, &old)?.to_json(), seen.to_json()]);
                changed.push(json!([check.seen.module(import).name, both]));
            }
            if !changed.is_empty() {
                then[import] = Some(plan.inputs(import, &then)?.interface(old.outputs.parts.clone()));
            }
        }
        let inputs = plan.inputs_with(module, source_hash(&text), &then)?;
        (inputs.hash == record.inputs).then_some(LastBuild { text, changed, files })
    }

    /// Checks one module.
    fn check_module(
        &mut self,
        check: &mut Check,
        module: usize,
        inputs: &Inputs,
        is_target: bool,
    ) -> Result<Made, Problem> {
        let plan = &check.seen.plan;
        if let Some(reason) = plan.only_lake(module) {
            return Err(Problem::Stopped(format!("{reason}, which only Lake can build")));
        }
        let name = check.seen.module(module).name.clone();
        let source = check.seen.module(module).source.clone();
        let text = std::fs::read_to_string(&source.path).map_err(|problem| problem.to_string())?;
        if source_hash(&text) != source.hash {
            return Err(Problem::Stopped("the file was changed during the check".into()));
        }
        // The last build, whatever it was made from. The answer says what has changed since then.
        let compiled = plan.record(module, None, &self.cache).and_then(|record| {
            let paths = plan.locate(module, None, &record, &self.cache)?;
            // The project can have used another version of Lean, which writes files that this one can't read.
            let is_readable = has_commit(paths.first()?, &plan.workspace.lean_text);
            is_readable.then(|| Version::compiled(paths, record.outputs.parts.clone()))
        });
        let last_build = compiled.as_ref().and_then(|_| self.last_build(check, module, &text));
        let library = plan.library(module);
        let options: Map<String, Value> =
            library.options.iter().map(|(name, value, _)| (name.clone(), value.clone())).collect();
        let arguments = library
            .lean_arguments()
            .map_err(|other| Problem::Stopped(format!("Lake calls Lean with {other} for it, which Loial can't do")))?;
        let mut sources = Vec::new();
        for import in check.seen.local_imports(module) {
            let version = check.seen.versions[import].as_ref().ok_or("an import isn't known")?;
            sources.push(json!([check.seen.module(import).name, version.to_json()]));
        }
        self.let_others_pass(check)?;
        let is_fresh = check.is_fresh_for(module, inputs);
        let plan = &check.seen.plan;
        let number = NEXT_VERSION.fetch_add(1, Ordering::Relaxed);
        let folder = self.scratch.join("made").join(number.to_string());
        std::fs::create_dir_all(&folder).map_err(|problem| format!("{}: {problem}", folder.display()))?;
        let key = format!("made:{number}");
        let mut quick = json!({
            "command": "quick",
            "folder": self.root,
            "name": name,
            "file": source.path,
            "text": text,
            "package": plan.package(module).id,
            "options": options,
            "arguments": arguments.options,
            "sources": sources,
            "compiled": compiled.as_ref().map(Version::to_json),
            "compiledText": last_build.as_ref().map(|last| &last.text),
            "changedImports": last_build.as_ref().map_or(&[][..], |last| &last.changed),
            "readsFiles": plan.sees_includes(module),
            "fresh": is_fresh,
            "distrusted": [],
            "recordings": [], "origins": [], "packageOrigins": [],
            "limitMilliseconds": check.request.limit.as_millis() as u64,
            "key": key,
            "olean": folder.join("M.olean"),
        });
        self.laps.end("texts");
        self.start_worker(check, module)?;
        if let Some(running) = &mut self.running {
            running.fit_memory(&check.request.settings)?;
        }
        self.laps.end("worker");
        // What decides whether the worker can go on from its last version of the file.
        let seen =
            json!([source.header.is_module, format!("{:?}", source.header.imports), quick["sources"]]).to_string();
        let is_kept = self.running.as_ref().is_some_and(|running| running.has_open(&self.root, &name, &seen));
        if compiled.is_none() && !is_kept && !is_fresh {
            let recordings = self.recordings.find(&self.root, &name, &text);
            if !recordings.is_empty() {
                quick["recordings"] = recordings.iter().map(recording_to_json).collect();
                let key = |import: usize| {
                    Some(json!([check.seen.module(import).name, check.seen.versions[import].as_ref()?.key()]))
                };
                quick["origins"] = check.seen.local_imports(module).into_iter().filter_map(key).collect();
                let origin = |number: usize| {
                    let record = check.seen.plan.record(number, None, &self.cache)?;
                    Some(json!([check.seen.module(number).name, format!("{:016x}", record.inputs)]))
                };
                let packages =
                    check.seen.plan.closure(module).into_iter().filter(|&number| !check.seen.plan.is_own(number));
                quick["packageOrigins"] = packages.filter_map(origin).collect();
            }
            self.laps.end("recordings");
        }
        let before = check.report.clone();
        let mut answer = self.exchange(check, module, &quick, is_target)?;
        if let Some(last) = &last_build
            && !last.is_as_recorded()
        {
            // Somebody builds at the same time, and nobody knows what the worker has read. So it is as if there were no last build.
            *check.report = before.clone();
            for field in ["compiled", "compiledText"] {
                quick[field] = Value::Null;
            }
            quick["changedImports"] = json!([]);
            if let Some(running) = &mut self.running {
                running.refuse(&self.root);
            }
            self.start_worker(check, module)?;
            answer = self.exchange(check, module, &quick, is_target)?;
        }
        self.laps.end("check");
        let details = [
            "stateMilliseconds",
            "checkedMilliseconds",
            "totalMilliseconds",
            "steps",
            "refused",
            "replayed",
            "reasons",
        ];
        self.laps.parts.push(details.iter().map(|name| (name.to_string(), answer[name].clone())).collect());
        let mut is_new = false;
        while answer["refused"].is_string() && !is_new {
            // Another file has left something in the process that this one could notice. The next one from the pool can have
            // the same.
            if let Some(running) = &mut self.running {
                running.refuse(&self.root);
            }
            is_new = self.start_worker(check, module)?;
            answer = self.exchange(check, module, &quick, is_target)?;
        }
        if answer["misfits"].as_array().is_some_and(|misfits| !misfits.is_empty()) {
            // The kernel has rejected earlier proofs. That says nothing about the text.
            *check.report = before;
            quick["distrusted"] = answer["misfits"].clone();
            quick["recordings"] = json!([]);
            answer = self.exchange(check, module, &quick, is_target)?;
        }
        if let Some(reason) = answer["refused"].as_str() {
            return Err(Problem::Stopped(reason.into()));
        }
        if let Some(problem) = answer["problem"].as_str() {
            if let Some(path) = self.damaged_import(check, module, problem) {
                let path = path.display();
                let advice = "Delete it, and `loial build` makes it again";
                return Err(Problem::Stopped(format!("{path} isn't the file that was built. {advice}")));
            }
            return Err(Problem::Failed(Some(problem.into())));
        }
        if answer["stopped"] == true {
            return Err(Problem::Stopped(no_result(check)));
        }
        if let Some(running) = &mut self.running {
            running.note_open(&self.root, &name, seen);
        }
        if let Some(helper) = answer["helperName"].as_str()
            && self.lacks_helpers(check, &answer)
        {
            return Err(Problem::NeedsHelpers(helper.into()));
        }
        if let Some(reason) = answer["lostError"].as_str() {
            return Err(Problem::LostError(reason.into()));
        }
        if answer["ok"] != true {
            if check.request.fresh {
                // The next build must not hide it with a replay. If the note can't be written, only that is lost.
                let arguments = check.request.settings.arguments.clone();
                let note =
                    Note { inputs: inputs.hash, made_by: notes::FORMAT, arguments, fails: true, ..Note::default() };
                let _ = notes::add_note(&self.root, &name, &note);
            }
            return Err(Problem::Failed(None));
        }
        let mut paths = Vec::new();
        let mut parts = Vec::new();
        for part in if source.header.is_module { &PARTS[..] } else { &PARTS[..1] } {
            let path = folder.join(format!("M.{part}"));
            let bytes = std::fs::read(&path).map_err(|problem| format!("{}: {problem}", path.display()))?;
            parts.push(hash_of_bytes(&bytes));
            paths.push(path);
        }
        let mut findings = findings_from_json(&answer["axioms"]);
        for line in answer["unproved"].as_array().into_iter().flatten() {
            findings.push((format!("line {line}"), vec!["sorryAx".into()]));
        }
        let file = |file: &Value| Some((PathBuf::from(file[0].as_str()?), file[1].as_str()?.parse().ok()?));
        let files_read = answer["filesRead"].as_array().into_iter().flatten().map(file).collect::<Option<Vec<_>>>();
        let files_read = files_read.ok_or("unreadable names of files")?;
        if compiled.is_some() && !quick["compiled"].is_null() {
            answer["compared"] = true.into();
        }
        let made = Made {
            inputs: inputs.hash,
            files_read,
            folder,
            key,
            paths,
            interface: inputs.interface(parts),
            untested: texts_in(&answer["untested"]),
            skipped: texts_in(&answer["skipped"]),
            findings,
            answer,
        };
        if let Some(old) = self.made.insert(name, made.clone()) {
            let _ = std::fs::remove_dir_all(old.folder);
        }
        Ok(made)
    }
    /// Sends a request to the worker, passes on what it says about each command, and returns its answer. A worker that
    /// is lost or doesn't stop is ended, so that no late answer can be taken for one to a later request.
    fn exchange(&mut self, check: &mut Check, module: usize, quick: &Value, is_target: bool) -> Result<Value, Problem> {
        let mut running = self.running.take().ok_or_else(|| "there is no worker".to_string())?;
        match self.wait_for_answer(&mut running.worker, check, module, quick, is_target) {
            Ok(result) => {
                self.running = Some(running);
                result.map_err(Problem::Stopped)
            }
            Err(problem) => {
                running.worker.stop();
                Err(Problem::Stopped(problem))
            }
        }
    }

    /// The outer error means that the worker can't be used anymore, and the inner one that the check was stopped.
    fn wait_for_answer(
        &mut self,
        worker: &mut Worker,
        check: &mut Check,
        module: usize,
        quick: &Value,
        is_target: bool,
    ) -> Result<Result<Value, String>, String> {
        worker.send(quick)?;
        let source = check.seen.module(module).source.clone();
        let path = source.path.strip_prefix(&self.root).unwrap_or(&source.path);
        let mut last_sign = Instant::now();
        let mut allowed = LOAD_LIMIT + check.request.limit;
        let mut stopping: Option<(Instant, String)> = None;
        let mut last_look = Instant::now();
        let mut has_loaded = false;
        loop {
            match worker.next_event(LOOK_INTERVAL)? {
                Some(Event::Answer(answer)) => {
                    return match (answer["error"].as_str(), stopping) {
                        (Some(problem), _) => Err(problem.into()),
                        (None, Some((_, reason))) => Ok(Err(reason)),
                        (None, None) => Ok(Ok(answer)),
                    };
                }
                Some(Event::Command(command)) => {
                    has_loaded = true;
                    last_sign = Instant::now();
                    allowed = check.request.limit + STOP_LIMIT;
                    if stopping.is_none() {
                        note(&command, path, is_target, check.report);
                        if command["stopped"] == true {
                            // The worker has stopped it by itself, and answers when all of its tasks have ended.
                            stopping = Some((Instant::now(), no_result(check)));
                        }
                    }
                }
                Some(Event::Printed(_) | Event::Ready) | None => {}
            }
            if let Some((since, reason)) = &stopping {
                // As long as the worker loads the imports, it can't stop. The next request needs them, too, and with a new
                // worker it would wait for all of it again.
                let is_loading = !has_loaded && !check.asker.is_ending();
                if since.elapsed() > if is_loading { LOAD_LIMIT } else { STOP_LIMIT } {
                    return Err(reason.clone());
                }
                continue;
            }
            if last_look.elapsed() < LOOK_INTERVAL {
                continue;
            }
            last_look = Instant::now();
            let mut reason = check.asker.stop_reason();
            if reason.is_none() && !self.cache.source(&source.path).is_ok_and(|now| now.hash == source.hash) {
                reason = Some("the file was changed during the check".into());
            }
            if reason.is_none() && last_sign.elapsed() > allowed {
                reason = Some(format!("no sign from the worker for {} s", allowed.as_secs()));
            }
            if let Some(reason) = reason {
                worker.send(&json!({"command": "stop"}))?;
                stopping = Some((Instant::now(), reason));
            }
        }
    }

    /// A compiled file below a module that isn't as its record says. Then a problem with it says nothing about the sources. Files of
    /// packages are read only if the problem names them, because there can be thousands.
    fn damaged_import(&self, check: &Check, module: usize, problem: &str) -> Option<PathBuf> {
        let plan = &check.seen.plan;
        let files = plan.closure(module).into_iter().filter(|&number| number != module).filter_map(|number| {
            if let Some(Version::Made(_)) = &check.seen.versions[number] {
                return None;
            }
            let record = plan.record(number, None, &self.cache)?;
            let paths = plan.locate(number, None, &record, &self.cache)?;
            Some((number, paths, record.outputs.parts.clone()))
        });
        let mut files = files.flat_map(|(number, paths, hashes)| {
            let is_own = plan.is_own(number);
            paths.into_iter().zip(hashes).map(move |(path, hash)| (is_own, path, hash))
        });
        files
            .find(|(is_own, path, hash)| {
                (*is_own || problem.contains(&*path.to_string_lossy()))
                    && std::fs::read(path).ok().map(|bytes| hash_of_bytes(&bytes)) != Some(*hash)
            })
            .map(|(_, path, _)| path)
    }

    /// Makes sure that a worker runs that fits the settings, and that has no other versions of the packages in memory. The answer
    /// is whether it is a new one.
    fn start_worker(&mut self, check: &mut Check, module: usize) -> Result<bool, Problem> {
        let settings = &check.request.settings;
        let plan = &check.seen.plan;
        let workspace = plan.workspace.clone();
        // A shared worker has threads for every check, and each check has its own limit.
        let jobs = if settings.has_server { settings.cores } else { settings.jobs.count() };
        let worker = {
            let asker = std::cell::RefCell::new(&mut *check.asker);
            settings.worker(&self.root, &|line| asker.borrow_mut().say(line))?
        };
        // Worktrees often have links to the same packages.
        let packages: Vec<PathBuf> = (workspace.packages.iter().filter(|package| !package.is_local))
            .map(|package| package.compiled.canonicalize().unwrap_or_else(|_| package.compiled.clone()))
            .collect();
        let arguments = &settings.arguments;
        let lean = (&workspace.lean_text, &workspace.system_root);
        let of_lake = plan.library(module).lean_arguments().unwrap_or_default();
        let stack = of_lake.stack_kilobytes;
        let key = json!([lean, packages, format!("{:?}", stamp(&worker)), jobs, arguments, stack]).to_string();
        let mut seen = Vec::new();
        for number in plan.closure(module) {
            if !check.seen.plan.is_own(number)
                && let Some(record) = plan.record(number, None, &self.cache)
            {
                seen.push((check.seen.module(number).name.clone(), record.inputs));
            }
        }
        let fits = |running: &Running| {
            let is_same =
                |(name, inputs): &(String, u64)| running.packages.get(name).is_none_or(|known| known == inputs);
            running.key == key && !running.has_refused(&self.root) && seen.iter().all(is_same)
        };
        if let Some(running) = self.running.as_mut().filter(|running| fits(running)) {
            running.packages.extend(seen);
            return Ok(false);
        }
        self.running = self.pool.exchange(self.running.take(), &self.root, fits);
        if let Some(running) = &mut self.running {
            running.serve(&self.root, self.cores.get());
            running.packages.extend(seen);
            return Ok(false);
        }
        let own = settings.jobs.count();
        let limit =
            if own < jobs { format!(", which later checks share; this one uses at most {own}") } else { String::new() };
        check.asker.say(&format!("starting a worker for up to {jobs} cores{limit}"));
        let mut command = Command::new(&worker);
        let lean_path = std::env::join_paths(&packages).map_err(|problem| problem.to_string())?;
        command.current_dir(&self.root).args(arguments).env("LEAN_PATH", lean_path);
        command.env("LEAN_SYSROOT", &workspace.system_root).env("LEAN_NUM_THREADS", jobs.to_string());
        of_lake.set_stack(&mut command);
        let mut worker = Worker::start(command)?;
        worker.use_cores(self.cores.get().clone());
        let closure: Vec<usize> = plan.closure(module).into_iter().filter(|&number| !plan.is_own(number)).collect();
        let artifacts = in_parallel_on(&closure, &self.cores, |&number| {
            let paths = plan.locate(number, None, plan.record(number, None, &self.cache)?.as_ref(), &self.cache)?;
            let (data, code) = paths.split_at(paths.len().min(3));
            Some((plan.modules[number].name.clone(), json!([data, code])))
        });
        let setup = json!({
            "name": "_loial", "package": null, "isModule": true, "options": {}, "plugins": [], "dynlibs": [],
            "importArts": artifacts.into_iter().flatten().collect::<Map<_, _>>(),
        });
        let load = json!({"command": "load", "setup": setup, "isModule": true, "files": []});
        let answer = worker.ask(&load, LOAD_LIMIT)?;
        let version = answer.value["leanVersion"].as_str().unwrap_or("unknown");
        if version != workspace.lean_version {
            let expected = &workspace.lean_version;
            let text = format!("the worker was built for Lean {version}, but the project uses {expected}");
            return Err(Problem::Stopped(text));
        }
        let mut running = Running::new(worker, key, seen.into_iter().collect());
        running.serve(&self.root, self.cores.get());
        self.running = Some(running);
        Ok(true)
    }
}

/// The last build of a module, with what it was made from.
struct LastBuild {
    text: String,
    /// Imports, direct or not, that this check sees in another version, with the old one and the new one.
    changed: Vec<Value>,
    /// The files that the worker reads for this, with their hashes from Lake's records.
    files: Vec<(PathBuf, u64)>,
}

impl LastBuild {
    /// Whether the files are still those of the records.
    fn is_as_recorded(&self) -> bool {
        self.files.iter().all(|(path, hash)| hash_of_file(path).is_ok_and(|now| now == *hash))
    }
}

/// The text that a module was compiled from: the file as it is now, or as it is in the last commit.
fn compiled_text(record: &Path, module: &str, now: &str, path: &Path) -> Option<String> {
    let compiled = Trace::read(record, module)?;
    if Some(source_hash(now)) == compiled.source {
        return Some(now.into());
    }
    let name = format!("HEAD:./{}", path.file_name()?.to_str()?);
    let output = Command::new("git").arg("show").arg(name).current_dir(path.parent()?).output().ok()?;
    let text = String::from_utf8(output.stdout).ok()?;
    (Some(source_hash(&text)) == compiled.source).then_some(text)
}

fn texts_in(list: &Value) -> Vec<String> {
    list.as_array().into_iter().flatten().filter_map(|name| name.as_str().map(String::from)).collect()
}

fn milliseconds_since_1970() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default().as_millis() as u64
}

/// Why there is no result, after a time limit.
fn no_result(check: &mut Check) -> String {
    let limit = check.request.limit.as_secs();
    let reason = check.report.reason.take().unwrap_or_else(|| "a command has no result".into());
    format!("{reason} within {limit} s (--limit SECONDS allows more)")
}

/// Adds what the worker says about one command. Errors always count, everything else only for commands of the file that
/// was asked for that Lean has worked on now.
fn note(command: &Value, path: &Path, is_target: bool, report: &mut Report) {
    let declaration = command["name"].as_str().map(String::from);
    let is_known = command["unchanged"] == true || command["reused"] == true;
    if command["stopped"] == true {
        let name = declaration.as_deref().unwrap_or("the command");
        report.reason = Some(format!("{name} ({}:{}) has no result", path.display(), command["line"]));
        return;
    }
    if is_target && is_known {
        report.reused += u64::from(declaration.is_some());
    } else if is_target {
        report.anew += u64::from(declaration.is_some());
        report.own_milliseconds += command["ownMilliseconds"].as_u64().unwrap_or(0);
    }
    for message in command["messages"].as_array().into_iter().flatten() {
        let severity = message["severity"].as_str().unwrap_or("error");
        if severity == "error" || (is_target && !is_known) {
            report.messages.push(Message {
                file: path.into(),
                line: message["line"].as_u64().unwrap_or(0),
                column: message["column"].as_u64().unwrap_or(0),
                declaration: declaration.clone(),
                severity: severity.into(),
                text: message["text"].as_str().unwrap_or_default().trim_end().into(),
            });
        }
    }
}
