//! `loial build`: brings the compiled files of a project up to date.
//!
//! One worker at a time checks several files side by side. A file starts when all of its imports are finished, and those
//! with the longest chain of work behind them come first. Finished files are written where Lake wants them, with Lake's
//! records, so a build can be stopped at any time, and Lake or the next build goes on from there.

use crate::axioms::{
    self, CompiledFile, InFile, KnownFindings, axioms_in, found_in, refusal, request_for, request_for_packages,
};
use crate::changes::{Changes, not_lean_text, others_text};
use crate::cores::{Cores, Rank, SharedCores};
use crate::experiment::{Recorded, import_to_json, recording_to_json, recordings_from_answer};
use crate::header::Import;
use crate::interface::{Inputs, Interface, Outputs, PARTS, Record, Sorry, hash_path};
use crate::lake::{hash_of_bytes, mix_all, source_hash, string_hash};
use crate::memory::{self, Pressure};
use crate::module_graph::relative_module_path;
use crate::notes::{FORMAT, Note, add_note, read_notes, write_notes};
use crate::places::Processes;
use crate::plan::{Plan, Plans, in_parallel, in_parallel_on};
use crate::project::{Cache, Source, Stamp, stamp};
use crate::recordings::{FINGERPRINTS, Recording, RecordingFile};
use crate::resident::{find_file, join_cores};
use crate::settings::{Settings, Watched};
use crate::share::Share;
use crate::store::{Entry, Store, StoreMode, file_name};
use crate::usage::{Usage, usage_of, wait_with_usage};
use crate::worker::{Answer, Event, Worker};
use crate::workspace::{CONFIGURATION_FILES, LeanArguments, Workspace};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs::File;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::time::{Duration, Instant};

const LOAD_LIMIT: Duration = Duration::from_secs(600);
const PAUSED: &str = "paused: other commands use all cores that the settings allow, and builds take turns";
/// How often a build looks whether it is still wanted. A file has no time limit: Lean limits its proofs by `maxHeartbeats`.
const LOOK_INTERVAL: Duration = Duration::from_millis(100);

/// How long a file waits for memory until somebody looks again.
const MEMORY_INTERVAL: Duration = Duration::from_secs(1);

/// What a file needs besides what the worker has already. This is a guess, for the time until it shows.
const ROOM_FOR_A_FILE: u64 = 300 << 20;
/// How many states of earlier files a worker keeps, as long as there is memory for them.
const KEPT_STATES: usize = 4;

/// A new worker has about half of this.
pub const SMALL_WORKER: u64 = 1200 << 20;

/// A guess for a `lean` process.
const MEMORY_OF_LEAN: u64 = 1500 << 20;
/// A worker that has used no more than this in a hundred seconds stands still. Threads that wait use a little.
const STILL: Duration = Duration::from_secs(1);
/// How many files the worker looks at to find out what most of them import.
const SAMPLE: usize = 60;
const CHANGED: &str = "the file has changed during the build";
/// Files of packages are read fast. Until the answer, the worker can't say anything.
const PACKAGE_FILES_AT_ONCE: usize = 1000;
/// Without any known costs: milliseconds for each kilobyte of source.
const GUESS: u64 = 300;

pub enum Targets {
    /// What `lake build` would build.
    Default,
    Files(Vec<PathBuf>),
    /// Everything that differs from a commit.
    Since(String),
}

/// Where a project has its recordings.
pub fn recordings_folder(root: &Path) -> PathBuf {
    root.join(".lake/build/loial/recordings")
}

pub struct BuildRequest {
    pub root: PathBuf,
    pub targets: Targets,
    /// Also build everything that imports the targets.
    pub importers: bool,
    pub recordings: Recorded,
    /// The recordings of another checkout of the project, which are only read.
    pub recordings_from: Option<PathBuf>,
    /// Replay nothing, and build everything again that has replayed proofs.
    pub fresh: bool,
    pub settings: Settings,
}

/// A file that has no compiled files now.
pub struct Unfinished {
    pub module: String,
    pub file: PathBuf,
    /// Why nothing was checked. Otherwise, Lean has rejected the file.
    pub reason: Option<String>,
    /// As Lean prints them with `--json`.
    pub messages: Vec<Value>,
}

#[derive(Default)]
pub struct Summary {
    /// How many files of the project the build needs.
    pub files: usize,
    pub finished_before: usize,
    pub built: usize,
    /// Files that another worktree has built from the same content.
    pub from_store: usize,
    pub unfinished: Vec<Unfinished>,
    /// Proofs that were replayed instead of searched.
    pub replayed: u64,
    /// The same in earlier builds, for the files that were up to date or came from the store.
    pub replayed_before: u64,
    /// Files whose compiled files don't say all modules that their text uses, because an earlier version of Loial has recorded
    /// their proofs. Only files that were built now, or that somebody asked for by name.
    pub incomplete_uses: Vec<String>,
    /// Why recordings of another checkout were of no use.
    pub recordings_problem: Option<String>,
    /// Whether that is an error.
    pub strict: bool,
    /// Finished files with `sorry` or additional axioms.
    pub unproved: Vec<(PathBuf, String)>,
    /// Files that import something unfinished.
    pub waiting: Vec<String>,
    pub warnings: usize,
    pub elapsed: Duration,
    pub processor_time: Duration,
    pub peak_private_bytes: u64,
    /// How many workers were started, one after the other.
    pub workers: usize,
    /// Files that were checked by `lean` itself, because the worker couldn't.
    pub checked_by_lean: usize,
    /// Why, with the number of files.
    pub lean_reasons: BTreeMap<String, usize>,
}

impl Summary {
    pub fn average_cores(&self) -> f64 {
        self.processor_time.as_secs_f64() / self.elapsed.as_secs_f64().max(0.001)
    }

    pub fn exit_code(&self) -> u8 {
        let is_rejected = |file: &Unfinished| file.reason.is_none();
        if self.strict && !self.unproved.is_empty() || self.unfinished.iter().any(is_rejected) {
            1
        } else if self.unfinished.is_empty() {
            0
        } else {
            2
        }
    }
}

/// What files must have in common to be checked by the same worker.
#[derive(Clone, PartialEq, Eq)]
struct Kind {
    is_module: bool,
    /// By name, as JSON.
    options: String,
    arguments: Vec<String>,
}

impl Kind {
    /// As a text, for comparing two worktrees.
    fn describe(&self) -> String {
        json!([self.is_module, self.options, self.arguments]).to_string()
    }
}

/// What a resident process keeps from one build to the next. Without one, a build starts with nothing.
#[derive(Default)]
pub struct Kept {
    /// Whether there can be another build after this one.
    stays: bool,
    cache: Arc<Cache>,
    plans: Plans,
    worker: Option<KeptWorker>,
    /// While a build runs, what it may use.
    cores: Option<SharedCores>,
}

impl Kept {
    /// For a process that builds more than once.
    pub fn for_many_builds(cache: Arc<Cache>) -> Kept {
        Kept { stays: true, cache, ..Kept::default() }
    }

    /// How much memory belongs to the worker alone.
    pub fn private_bytes(&self) -> u64 {
        self.worker.as_ref().map_or(0, |kept| kept.worker.usage().private_bytes)
    }

    /// For the time in which nobody builds anything. The next build starts a new worker if this one can't do it.
    pub fn rest(&mut self) {
        if self.worker.as_mut().is_some_and(|kept| kept.worker.rest().is_err()) {
            self.stop_worker();
        }
    }

    pub fn return_memory(&mut self) {
        if self.worker.as_mut().is_some_and(|kept| kept.worker.return_memory().is_err()) {
            self.stop_worker();
        }
    }

    pub fn stop_worker(&mut self) {
        if let Some(kept) = self.worker.take() {
            kept.worker.stop();
        }
    }
}

struct KeptWorker {
    worker: Worker,
    kind: Kind,
    /// Everything else that is fixed when a worker starts.
    key: String,
    /// The modules of packages that it can have in memory, with the hashes of what they were made from.
    packages: HashMap<String, u64>,
    /// The project's modules that it can have in memory. The text stands for one version.
    told: HashMap<String, String>,
    /// What it had used when this build got it.
    used_before: Duration,
    /// The most memory that it had ever had until then.
    peak_before: u64,
    /// Whether this build has got it from an earlier one.
    is_old: bool,
}

/// What this process has used itself. With many files from the store, that is nearly all.
fn own_processor_time() -> Duration {
    usage_of(std::process::id()).map(|usage| usage.processor_time).unwrap_or_default()
}

/// The most memory that a worker had since a time at which its largest amount ever was `before`. The system only knows the
/// latter, so if that hasn't grown, it is what the worker has now.
fn peak_since(before: u64, usage: &Usage) -> u64 {
    if usage.peak_private_bytes > before { usage.peak_private_bytes } else { usage.private_bytes }
}

/// The one who wants the build.
pub struct Asker<'a> {
    /// Hears what is going on.
    pub say: &'a (dyn Fn(&str) + Sync),
    /// A reason to stop, for example because nobody waits anymore.
    pub stop_reason: &'a (dyn Fn() -> Option<String> + Sync),
}

/// When the worker has last done something, and what processor time it had used by then.
struct Signs {
    used: Duration,
    last: Instant,
}

/// A file that the worker has.
struct Running {
    module: usize,
    inputs: Inputs,
    known: Vec<Recording>,
    /// The way in which another checkout has computed the fingerprints of its recordings, if it has any for the file.
    other_fingerprints: Option<u64>,
    sent: Instant,
}

/// What is known about a module whose imports are finished.
enum State {
    Finished(Interface),
    /// From the store, and in place.
    Taken(Interface, Note),
    /// It needs a check. If the store had an unusable entry, this says why.
    Open(Option<String>),
}

/// State that code can change. Files that see it can't share a process.
struct UnknownState {
    /// The module that creates it, if it belongs to the project.
    own: Option<usize>,
    /// How the refused file sees it, if it is in a package.
    is_module: bool,
    packages: Vec<Import>,
    reason: String,
}

struct Build<'request> {
    request: &'request BuildRequest,
    /// Files that are built without replays, whatever was asked for.
    exact: &'request HashSet<String>,
    /// Files that have to be among them. The next round builds them.
    more_exact: HashSet<String>,
    plan: Arc<Plan>,
    cores: Arc<Cores>,
    /// Whether the next build can use the same worker.
    keeps: bool,
    kept_worker: &'request mut Option<KeptWorker>,
    /// What each finished module shows to its importers.
    interfaces: Vec<Option<Interface>>,
    /// The records of the project's finished files, as this build has seen them.
    stamps: HashMap<usize, Option<Stamp>>,
    /// How many of a module's imports aren't finished.
    open_imports: Vec<usize>,
    importers: Vec<Vec<usize>>,
    /// The time from the start of a file to the end of the longest chain that needs it.
    chains: Vec<u64>,
    notes: BTreeMap<String, Note>,
    findings: KnownFindings,
    /// The project's modules that have an interface, in the order in which they got it.
    finished: Vec<usize>,
    /// The files that this build has checked.
    built: HashSet<String>,
    cache: Arc<Cache>,
    store: Option<Store>,
    /// Since the first worker of this build. Without it, the build has only its own limit.
    share: Option<Share>,
    /// Whether the user knows that other builds take some of the memory.
    watched: Watched,
    has_told_store: bool,
    has_told_limit: bool,
    has_told_excess: bool,
    has_told_pause: bool,
    ready: Vec<usize>,
    /// Files that a worker has refused because of what other files have left in the process.
    refused: HashSet<usize>,
    /// State that nobody has reviewed, from the first file that was refused because of it.
    unknown_state: Vec<UnknownState>,
    /// Some modules run code when they are imported, and that can't be undone in a process. So each file has a place: the
    /// process that can check it, and its turn there. Later turns have imported more.
    turns: HashMap<usize, (usize, usize)>,
    /// Built files for which another checkout has recordings, by the way in which it has computed fingerprints.
    others: BTreeMap<u64, usize>,
    for_lean: Vec<usize>,
    /// Files in which a worker has seen a `sorry` that isn't in the text. It is real if `lean` has no error for the file.
    with_unwritten_sorry: HashSet<usize>,
    /// For everything that Loial writes for itself.
    folder: PathBuf,
    log: File,
    summary: Summary,
    say: &'request (dyn Fn(&str) + Sync),
    stop_reason: &'request (dyn Fn() -> Option<String> + Sync),
    said: Instant,
    start: Instant,
    stopped: Option<String>,
}

/// The last parts of the names of a file's theorems. It doesn't matter if some of them aren't names, because a recording is
/// only used for the same goal and text.
pub fn theorem_names(text: &str) -> HashSet<String> {
    let mut words = text.split_whitespace();
    let mut names = HashSet::new();
    while let Some(word) = words.next() {
        if word == "theorem" || word == "lemma" {
            let name = words.clone().next().unwrap_or_default();
            let name = name.split([':', '(', '{', '[', '⦃']).next().unwrap_or_default().trim_end_matches('.');
            names.extend(name.rsplit('.').next().filter(|name| !name.is_empty()).map(str::to_string));
        }
    }
    names
}

/// The part of a theorem's name that a move to another namespace leaves as it is.
pub fn last_part(name: &str) -> String {
    name.rsplit('.').next().unwrap_or_default().to_string()
}

/// All files with recordings in a folder and below it, also those of files that are gone.
pub fn find_recordings(folder: &Path, files: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(folder).into_iter().flatten().flatten() {
        let path = entry.path();
        if path.is_dir() {
            find_recordings(&path, files);
        } else if path.extension().is_some_and(|extension| extension == "cbor") {
            files.push(path);
        }
    }
}

pub fn at<T>(result: std::io::Result<T>, path: &Path) -> Result<T, String> {
    result.map_err(|problem| format!("{}: {problem}", path.display()))
}

pub fn build(request: &BuildRequest, kept: &mut Kept, asker: &Asker) -> Result<Summary, String> {
    let result = build_in_rounds(request, kept, asker);
    if let Some(kept) = &mut kept.worker {
        kept.worker.limit_threads(1);
        // From now on, it is idle, and the server counts it.
        memory::set_in_build(kept.worker.process_id(), false);
    }
    kept.cores = None;
    result.map(|summary| Summary { strict: request.settings.strict, ..summary })
}

fn build_in_rounds(request: &BuildRequest, kept: &mut Kept, asker: &Asker) -> Result<Summary, String> {
    let mut exact = HashSet::new();
    let (mut summary, mut more) = build_with(request, &exact, kept, asker)?;
    while !more.is_empty() {
        exact.extend(more);
        let last = summary;
        (summary, more) = build_with(request, &exact, kept, asker)?;
        summary.finished_before = last.finished_before;
        summary.built += last.built;
        summary.from_store += last.from_store;
        summary.elapsed += last.elapsed;
        summary.processor_time += last.processor_time;
        summary.peak_private_bytes = summary.peak_private_bytes.max(last.peak_private_bytes);
        summary.workers += last.workers;
        summary.replayed_before = last.replayed_before;
        // Files that were built again have nothing replayed.
        summary.recordings_problem = last.recordings_problem;
        summary.incomplete_uses.extend(last.incomplete_uses.into_iter().filter(|module| !exact.contains(module)));
        summary.incomplete_uses.sort_unstable();
        summary.incomplete_uses.dedup();
    }
    Ok(summary)
}

/// Builds the files in `exact` without replays. Also returns files that have to be among them, too. Then the summary is that of
/// an unfinished build.
fn build_with(
    request: &BuildRequest,
    exact: &HashSet<String>,
    kept: &mut Kept,
    asker: &Asker,
) -> Result<(Summary, HashSet<String>), String> {
    let own_time_before = own_processor_time();
    let start = Instant::now();
    let say = asker.say;
    let folder = request.root.join(".lake/build/loial");
    at(std::fs::create_dir_all(&folder), &folder)?;
    let lock_path = folder.join("lock");
    let lock = at(File::create(&lock_path), &lock_path)?;
    if lock.try_lock().is_err() {
        say("waiting for another build of this project");
        while lock.try_lock().is_err() {
            std::thread::sleep(LOOK_INTERVAL);
            (asker.stop_reason)().map_or(Ok(()), Err)?;
        }
    }
    let workspace = Arc::new(Workspace::read(&request.root, say)?);
    let cache = kept.cache.clone();
    let cores = match &kept.cores {
        Some(cores) => cores.get().clone(),
        None => {
            let rank = if matches!(request.targets, Targets::Default) { Rank::Build } else { Rank::Files };
            let cores = join_cores(&request.settings, rank);
            if request.settings.has_server && !kept.stays {
                // This process is here only for the build. Of a server, only the keeper knows which work is for whom.
                cores.add(std::process::id());
            }
            kept.cores.insert(cores).get().clone()
        }
    };
    if cores.is_paused() {
        say(PAUSED);
    }
    let (targets, homeless) = find_targets(&workspace, request, &cache, say)?;
    let programs = workspace.default_programs().join(" ");
    if matches!(request.targets, Targets::Default) && !programs.is_empty() {
        say(&format!("only Lean files are built here. `lake build {programs}` links the program"));
    }
    if targets.is_empty() {
        return Ok((Summary { unfinished: homeless, elapsed: start.elapsed(), ..Summary::default() }, HashSet::new()));
    }
    let plan = kept.plans.read(&workspace, &targets, &request.settings.arguments, &cache, cores.now().max(1))?;
    let log_path = folder.join("log.jsonl");
    let log = at(File::create(&log_path), &log_path)?;
    let count = plan.modules.len();
    let mut importers = vec![Vec::new(); count];
    for (number, module) in plan.modules.iter().enumerate() {
        for import in module.imports.iter().flatten().collect::<HashSet<_>>() {
            importers[*import].push(number);
        }
    }
    let notes = read_notes(&request.root);
    if let Some(kept) = &mut kept.worker {
        let usage = kept.worker.usage();
        (kept.used_before, kept.peak_before) = (usage.processor_time, usage.peak_private_bytes);
        kept.is_old = true;
    }
    let mut build = Build {
        request,
        exact,
        more_exact: HashSet::new(),
        interfaces: vec![None; count],
        stamps: HashMap::new(),
        open_imports: Vec::new(),
        importers,
        chains: Vec::new(),
        notes,
        findings: KnownFindings::read(request.root.join(axioms::FILE)),
        finished: Vec::new(),
        built: HashSet::new(),
        cache,
        store: open_store(request),
        share: None,
        watched: Watched::new(&request.root),
        has_told_store: false,
        has_told_limit: false,
        has_told_excess: false,
        has_told_pause: cores.is_paused(),
        ready: Vec::new(),
        refused: HashSet::new(),
        unknown_state: Vec::new(),
        turns: HashMap::new(),
        others: BTreeMap::new(),
        for_lean: Vec::new(),
        with_unwritten_sorry: HashSet::new(),
        folder,
        log,
        summary: Summary::default(),
        say,
        stop_reason: asker.stop_reason,
        said: Instant::now(),
        start,
        stopped: None,
        plan,
        cores,
        keeps: kept.stays,
        kept_worker: &mut kept.worker,
    };
    // A kept worker still writes to this file.
    let _ = File::options().write(true).truncate(true).open(build.folder.join("worker.log"));
    build.write_log(&json!({"step": "plan", "milliseconds": build.start.elapsed().as_millis() as u64}))?;
    build.find_finished()?;
    build.write_log(&json!({"step": "find finished files"}))?;
    build.find_moved_recordings()?;
    let result = build.run();
    write_notes(&request.root, &build.notes)?;
    if let Some(store) = &build.store {
        store.sweep();
    }
    let _ = std::fs::remove_dir_all(build.folder.join("new"));
    result?;
    // A file that has failed because of it says more.
    if build.summary.unfinished.is_empty()
        && let Some(&module) = build.finished.iter().find(|&&module| !build.is_as_seen(module))
    {
        return Err(format!("another program has built {} during the build. Build again", build.name(module)));
    }
    build.look_for_axioms()?;
    if let Some(kept) = build.kept_worker.as_ref() {
        let usage = kept.worker.usage();
        build.summary.processor_time += usage.processor_time.saturating_sub(kept.used_before);
        build.summary.peak_private_bytes = build.summary.peak_private_bytes.max(peak_since(kept.peak_before, &usage));
    }
    build.summary.processor_time += own_processor_time().saturating_sub(own_time_before);
    build.summary.elapsed = start.elapsed();
    build.summary.recordings_problem = build.recordings_problem();
    build.summary.incomplete_uses = build.incomplete_uses(&targets);
    let replayed: u64 =
        build.finished.iter().filter_map(|&module| build.notes.get(build.name(module))).map(|note| note.replayed).sum();
    build.summary.replayed_before = replayed.saturating_sub(build.summary.replayed);
    let named: HashSet<&String> = build.summary.unfinished.iter().map(|file| &file.module).collect();
    let is_waiting =
        |&module: &usize| build.interfaces[module].is_none() && !named.contains(&build.plan.modules[module].name);
    build.summary.waiting = (0..count).filter(is_waiting).map(|m| build.plan.modules[m].name.clone()).collect();
    build.summary.unfinished.extend(homeless);
    Ok((build.summary, build.more_exact))
}

/// Lake writes a manifest by itself, also for a project without packages. Then it says nothing.
fn is_empty_manifest(file: &Path) -> bool {
    let read = || serde_json::from_slice::<Value>(&std::fs::read(file).ok()?).ok();
    file.ends_with("lake-manifest.json")
        && read().is_some_and(|manifest| manifest["packages"].as_array().is_some_and(Vec::is_empty))
}

/// The modules for which something besides Lean files has changed.
fn targets_of_other_files(
    workspace: &Workspace,
    request: &BuildRequest,
    cache: &Cache,
    changes: &Changes,
    say: &dyn Fn(&str),
) -> Result<Vec<String>, String> {
    let has_settings = |folder: &Path| {
        folder == request.root || workspace.packages.iter().any(|package| package.is_local && package.folder == folder)
    };
    let is_for_all = |file: &&PathBuf| {
        let names = || CONFIGURATION_FILES.iter().chain(&["loial.toml"]);
        file.parent().is_some_and(has_settings) && names().any(|name| file.ends_with(name))
    };
    let counting = changes.not_lean.iter().filter(|file| !is_empty_manifest(file));
    let (for_all, others): (Vec<&PathBuf>, Vec<&PathBuf>) = counting.partition(is_for_all);
    let others: Vec<PathBuf> = others.into_iter().cloned().collect();
    if let Some(text) = not_lean_text(&others, &changes.repositories) {
        say(&text);
    }
    if let Some(first) = for_all.first() {
        say(&format!("{} differs, so all files count as changed", first.display()));
        return Ok(workspace.own_modules());
    }
    if others.is_empty() {
        return Ok(Vec::new());
    }
    // Notes say which files a module has read, but they can be missing or from another text. A module that is up to date costs
    // nothing here, so all that can have read a file count.
    let modules = workspace.local_modules();
    let having = |has: fn(&Source) -> bool| {
        let source = |module: &str| cache.source(&workspace.source_of(module)?).ok();
        modules.iter().filter(move |module| source(module).is_some_and(|source| has(&source))).cloned()
    };
    let mut readers: Vec<String> = having(|source| source.can_pass_on_includes).collect();
    if !readers.is_empty() {
        readers = Plan::read_own(workspace, cache, request.settings.jobs.count())?.with_importers(readers);
    }
    readers.extend(having(|source| source.hides_something));
    Ok(readers)
}

/// The modules to build, and files that can't be built because no library has them.
fn find_targets(
    workspace: &Workspace,
    request: &BuildRequest,
    cache: &Cache,
    say: &dyn Fn(&str),
) -> Result<(Vec<String>, Vec<Unfinished>), String> {
    let root = &request.root;
    let mut homeless = Vec::new();
    let mut targets = match &request.targets {
        Targets::Default => workspace.default_modules()?,
        Targets::Files(files) => {
            let find = |file: &PathBuf| {
                let module = workspace.module_to_build(&find_file(file)?)?;
                module.ok_or_else(|| format!("{} belongs to no library of the project", file.display()))
            };
            files.iter().map(find).collect::<Result<_, _>>()?
        }
        Targets::Since(commit) => {
            let mut changes = Changes::since(root, Some(commit))?;
            let (mut targets, mut others) = (Vec::new(), Vec::new());
            for file in changes.take_others(root) {
                // A package in a folder of the project is part of what is built here.
                let names = workspace.names_of_all(std::slice::from_ref(&file));
                let is_found = names.into_iter().find(|name| workspace.source_of(name).as_ref() == Some(&file));
                is_found.map_or_else(|| others.push(file), |name| targets.push(name));
            }
            if let Some(text) = others_text(&others) {
                say(&text);
            }
            targets.extend(targets_of_other_files(workspace, request, cache, &changes, say)?);
            for file in changes.files {
                match workspace.module_to_build(&file)? {
                    Some(module) => targets.push(module),
                    None => homeless.push(Unfinished {
                        module: String::new(),
                        file,
                        reason: Some(
                            "it belongs to no library of the project, so nothing builds it. `loial check` can check it"
                                .into(),
                        ),
                        messages: Vec::new(),
                    }),
                }
            }
            if !changes.gone.is_empty() {
                let imports = Plan::read_own(workspace, cache, request.settings.jobs.count())?;
                targets.extend(imports.importers_of(&workspace.names_of_all(&changes.gone)));
            }
            targets.sort_unstable();
            targets.dedup();
            targets
        }
    };
    if request.importers && !targets.is_empty() {
        let plan = Plan::read_own(workspace, cache, request.settings.jobs.count())?;
        targets = plan.with_importers(targets);
    }
    Ok((targets, homeless))
}

impl Build<'_> {
    fn name(&self, module: usize) -> &str {
        &self.plan.modules[module].name
    }

    /// `at` is when the step ended, in milliseconds since the start of the build.
    fn write_log(&mut self, entry: &Value) -> Result<(), String> {
        let mut entry = entry.clone();
        entry["at"] = (self.start.elapsed().as_millis() as u64).into();
        writeln!(self.log, "{entry}").map_err(|problem| format!("can't write the log: {problem}"))
    }

    /// Says how far the build is, but not all the time.
    fn say_progress(&mut self) {
        if self.said.elapsed() > Duration::from_secs(10) {
            self.said = Instant::now();
            let done = self.summary.finished_before + self.summary.from_store + self.summary.built;
            let failed = self.summary.unfinished.len();
            let failed = if failed == 0 { String::new() } else { format!(", {failed} failed") };
            (self.say)(&format!("{done} of {} files are finished{failed}", self.summary.files));
        }
    }

    /// Reads all records, and finds out what is left to do.
    fn find_finished(&mut self) -> Result<(), String> {
        let modules: Vec<usize> = (0..self.plan.modules.len()).collect();
        // This reads the records, and later steps find them in memory.
        let records = in_parallel_on(&modules, &self.cores, |&module| self.find_record(module));
        let (mut missing, mut stale) = (Vec::new(), Vec::new());
        for (module, record) in records.into_iter().enumerate() {
            let is_own = self.plan.is_own(module);
            self.summary.files += usize::from(is_own);
            let inputs = self.plan.inputs(module, &self.interfaces);
            // Lake hashes what such a library needs besides Lean files, which only Lake knows.
            let is_known = !self.plan.library(module).has_targets;
            match (inputs, record) {
                (Some(inputs), Some(record))
                    if (is_own && self.is_finished(module, &inputs, &record))
                        || (!is_own && (inputs.hash == record.inputs || !is_known)) =>
                {
                    if is_own && !self.make_local(module, &record)? {
                        continue;
                    }
                    self.summary.finished_before += usize::from(is_own);
                    self.set_interface(module, inputs.interface(record.outputs.parts.clone()));
                }
                (_, record) if !is_own => {
                    let list = if record.is_some() { &mut stale } else { &mut missing };
                    list.push(module);
                }
                _ => {}
            }
        }
        // Only the first ones: others can be missing or out of date because of these.
        for (modules, problem) in [(missing, "has no compiled files"), (stale, "was compiled from something else")] {
            if let Some(&first) = modules.first() {
                let others = modules.len() - 1;
                let others = if others == 0 { String::new() } else { format!(" ({others} more)") };
                return Err(self.plan.package_problem(first, &format!("{problem}{others}")));
            }
        }
        for module in &self.plan.modules {
            let is_open = |import: &&usize| self.interfaces[**import].is_none();
            let open: HashSet<&usize> = module.imports.iter().flatten().filter(is_open).collect();
            self.open_imports.push(open.len());
        }
        self.find_chains();
        let is_ready = |&module: &usize| self.interfaces[module].is_none() && self.open_imports[module] == 0;
        let ready: Vec<usize> = modules.into_iter().filter(is_ready).collect();
        self.look_at(ready)
    }

    fn find_record(&self, module: usize) -> Option<Arc<Record>> {
        let record = self.plan.record(module, None, &self.cache)?;
        self.plan.locate(module, None, &record, &self.cache).is_some().then_some(record)
    }

    /// Whether the module is to be built without replays.
    fn is_fresh(&self, module: usize) -> bool {
        self.request.fresh || self.exact.contains(self.name(module)) || self.fails(module)
    }

    /// Whether Lean has rejected the text earlier, with the same inputs, when nothing was replayed.
    fn fails(&self, module: usize) -> bool {
        self.notes.get(self.name(module)).is_some_and(|note| {
            note.fails
                && note.arguments == self.request.settings.arguments
                && self.plan.inputs(module, &self.interfaces).is_some_and(|inputs| inputs.hash == note.inputs)
        })
    }

    /// Remembers that, and takes away the record that a replay can have left, also for Lake.
    fn note_failure(&mut self, module: usize, inputs: &Inputs) -> Result<(), String> {
        let name = self.name(module).to_string();
        let earlier = self.notes.get(&name);
        let note = Note {
            inputs: inputs.hash,
            made_by: FORMAT,
            arguments: self.request.settings.arguments.clone(),
            fails: true,
            milliseconds: earlier.map_or(0, |note| note.milliseconds),
            ..Note::default()
        };
        add_note(&self.request.root, &name, &note)?;
        self.notes.insert(name, note);
        // The plan doesn't show a record that a check has found to be wrong already.
        let record = self.plan.compiled_path(module, "trace");
        if self.cache.record(&record).is_some_and(|record| record.inputs == inputs.hash) {
            at(std::fs::remove_file(&record), &record)?;
        }
        Ok(())
    }

    /// A replayed proof leaves out the helpers that Lean declares for it, such as `foo._simp_1_1`. If a file has a name of this
    /// form, Lean's verdict can depend on them. Then that file and all below it are built again without replays, and this
    /// returns true.
    fn needs_helpers(&mut self, module: usize, details: &Value) -> Result<bool, String> {
        let Some(name) = details["helperName"].as_str() else { return Ok(false) };
        let below: Vec<usize> =
            self.plan.closure(module).into_iter().filter(|&other| self.plan.is_own(other)).collect();
        let is_replayed = |&other: &usize| self.notes.get(self.name(other)).is_some_and(|note| note.replayed > 0);
        let replays_itself = details["replayed"].as_u64().is_some_and(|count| count > 0);
        if !replays_itself && !below.iter().any(|other| *other != module && is_replayed(other)) {
            return Ok(false);
        }
        if self.is_fresh(module) {
            return Err(format!("{} was replayed although it shouldn't be", self.name(module)));
        }
        (self.say)(&format!(
            "{} has the name {name}, which can be that of a helper, so it is built without replays, and so is all below it",
            self.name(module)
        ));
        let names: Vec<String> = below.into_iter().map(|other| self.name(other).to_string()).collect();
        self.more_exact.extend(names);
        Ok(true)
    }

    /// Whether the compiled files of a module say what its text says today.
    fn is_finished(&self, module: usize, inputs: &Inputs, record: &Record) -> bool {
        let note = self.notes.get(self.name(module)).filter(|note| note.inputs == record.inputs);
        let is_known = match note {
            Some(note) => !note.fails && are_current(&note.files_read) && !(self.is_fresh(module) && note.replayed > 0),
            None => self.plan.is_open(module) && self.notes.get(self.name(module)).is_none_or(|note| note.inputs != 0),
        };
        inputs.hash == record.inputs && is_known
    }

    fn set_interface(&mut self, module: usize, interface: Interface) {
        self.interfaces[module] = Some(interface);
        if self.plan.is_own(module) {
            self.stamps.insert(module, stamp(&self.plan.compiled_path(module, "trace")));
            self.finished.push(module);
        }
    }

    fn find_chains(&mut self) {
        let modules = &self.plan.modules;
        let known =
            modules.iter().filter_map(|module| Some((self.notes.get(&module.name)?.milliseconds, module.source.bytes)));
        let (milliseconds, bytes) = known.fold((0, 0), |(all, size), (cost, bytes)| (all + cost, size + bytes));
        let (milliseconds, bytes) = if bytes < 100_000 { (GUESS, 1024) } else { (milliseconds, bytes) };
        self.chains = vec![0; modules.len()];
        for (number, module) in modules.iter().enumerate().rev() {
            if self.interfaces[number].is_none() {
                let guess = module.source.bytes * milliseconds / bytes;
                let after = self.importers[number].iter().map(|&importer| self.chains[importer]).max();
                self.chains[number] =
                    self.notes.get(&module.name).map_or(guess, |note| note.milliseconds) + after.unwrap_or(0);
            }
        }
    }

    /// Puts files that are only in Lake's cache into the project's folder, as links. False if that isn't possible.
    fn make_local(&self, module: usize, record: &Record) -> Result<bool, String> {
        let name = self.name(module);
        let compiled = self.plan.package(module).compiled.join(relative_module_path(name, "x"));
        let mut files: Vec<(PathBuf, u64, &str)> = Vec::new();
        for (hash, part) in record.outputs.parts.iter().zip(PARTS) {
            files.push((compiled.with_extension(part), *hash, part));
        }
        files.push((compiled.with_extension("ilean"), record.outputs.ilean, "ilean"));
        files.push((self.plan.code_path(module), record.outputs.c, "c"));
        for (path, hash, extension) in files {
            let is_this = self.cache.hash_text(&hash_path(&path)).is_some_and(|text| *text == *format!("{hash:016x}"));
            if path.is_file() && is_this {
                continue;
            }
            let _ = std::fs::remove_file(&path);
            let cached = self.plan.workspace.artifacts.join(format!("{hash:016x}.{extension}"));
            if !cached.is_file() {
                return Ok(false);
            }
            create_parent(&path)?;
            at(std::fs::hard_link(&cached, &path).or_else(|_| std::fs::copy(&cached, &path).map(drop)), &path)?;
            write_hash(&path, hash)?;
        }
        Ok(true)
    }

    /// All imports of a module are finished now. It can be up to date, although an import was built again.
    fn add_ready(&mut self, module: usize) {
        if let Some(reason) = self.plan.only_lake(module) {
            let reason = format!("{reason}, which only Lake can build: `lake build {}`", self.name(module));
            self.fail(module, Some(reason), Vec::new());
            return;
        }
        if let Err(argument) = self.plan.library(module).lean_arguments() {
            self.leave_to_lean(module, &format!("Lake calls Lean with {argument}"));
        } else if let Some(reason) = self.unknown_state_reason(module) {
            self.leave_to_lean(module, &reason);
        } else {
            self.ready.push(module);
        }
    }

    /// Why a worker would refuse a file, if an earlier refusal shows that. A worker takes seconds to find out by itself.
    fn unknown_state_reason(&self, module: usize) -> Option<String> {
        if self.unknown_state.is_empty() {
            return None;
        }
        let (own, packages) = self.visible_imports(module);
        let is_module = self.plan.modules[module].source.header.is_module;
        let is_seen = |state: &&UnknownState| match state.own {
            Some(own_module) => own.contains(&own_module),
            None => state.is_module == is_module && state.packages.iter().all(|import| packages.contains(import)),
        };
        self.unknown_state.iter().find(is_seen).map(|state| state.reason.clone())
    }

    /// Later files that see the same state go to `lean` at once.
    fn learn_unknown_state(&mut self, module: usize, details: &Value, reason: &str) {
        let Some(state) = details["unknownState"].as_str() else { return };
        if self.unknown_state_reason(module).is_some() {
            return;
        }
        (self.say)(&format!("code can change {state} so lean checks each file that sees it"));
        let place = details["unknownStateIn"].as_str();
        let own =
            (0..self.plan.modules.len()).find(|&number| self.plan.is_own(number) && Some(self.name(number)) == place);
        let is_module = self.plan.modules[module].source.header.is_module;
        let packages = self.visible_imports(module).1;
        self.unknown_state.push(UnknownState { own, is_module, packages, reason: reason.into() });
        for module in std::mem::take(&mut self.ready) {
            self.add_ready(module);
        }
    }

    fn finish(&mut self, module: usize, interface: Interface) -> Result<(), String> {
        let next = self.finish_one(module, interface);
        self.look_at(next)
    }

    /// Returns the modules whose last open import this was.
    fn finish_one(&mut self, module: usize, interface: Interface) -> Vec<usize> {
        self.set_interface(module, interface);
        let mut next = Vec::new();
        for &importer in &self.importers[module] {
            self.open_imports[importer] -= 1;
            if self.open_imports[importer] == 0 {
                next.push(importer);
            }
        }
        self.say_progress();
        next
    }

    /// The imports of these modules are finished. Those that need no check are finished too, and then their importers are
    /// looked at. After a large merge, that is thousands of files from the store, so several threads clone and hash them.
    fn look_at(&mut self, mut modules: Vec<usize>) -> Result<(), String> {
        while !modules.is_empty() {
            let states = in_parallel_on(&modules, &self.cores, |&module| self.state(module));
            let mut problem = Ok(());
            let mut next = Vec::new();
            // All that is in place now has to be noted, also if there was a problem with another file.
            for (module, state) in modules.into_iter().zip(states) {
                match state {
                    Ok(State::Finished(interface)) => {
                        self.summary.finished_before += 1;
                        next.extend(self.finish_one(module, interface));
                    }
                    Ok(State::Taken(interface, note)) => {
                        let name = self.name(module).to_string();
                        self.forget_fault(module, note.inputs);
                        let entry = json!({"step": "from the store", "module": name, "checkedBy": note.checked_by});
                        problem = problem.and(self.write_log(&entry));
                        self.notes.insert(name.clone(), note);
                        self.built.insert(name);
                        self.summary.from_store += 1;
                        next.extend(self.finish_one(module, interface));
                    }
                    Ok(State::Open(damage)) => {
                        if let Some(damage) = damage {
                            (self.say)(&damage);
                            problem = problem.and(self.write_log(&json!({"step": "damaged entry", "problem": damage})));
                        }
                        self.add_ready(module);
                    }
                    Err(reason) => problem = problem.and(Err(reason)),
                }
            }
            problem?;
            modules = next;
        }
        Ok(())
    }

    /// Whether a module whose imports are finished needs a check. Several threads ask this at once, for different modules.
    fn state(&self, module: usize) -> Result<State, String> {
        let inputs = self.inputs(module)?;
        if let Some(record) = self.find_record(module)
            && self.is_finished(module, &inputs, &record)
            && self.make_local(module, &record)?
        {
            return Ok(State::Finished(inputs.interface(record.outputs.parts.clone())));
        }
        self.take_from_store(module, &inputs)
    }

    /// Takes the compiled files of a module from the store, if another worktree has built it from the same content.
    fn take_from_store(&self, module: usize, inputs: &Inputs) -> Result<State, String> {
        let Some(store) = self.store.as_ref().filter(|_| self.request.settings.store == StoreMode::On) else {
            return Ok(State::Open(None));
        };
        if self.is_fresh(module) || !self.plan.is_open(module) || self.plan.only_lake(module).is_some() {
            return Ok(State::Open(None));
        }
        let new = self.new_folder(module)?;
        let mut entry = match store.take(self.name(module), inputs, &self.kind(module).describe(), &new) {
            Ok(Some(entry)) => entry,
            Ok(None) => return Ok(State::Open(None)),
            Err(damage) => return Ok(State::Open(Some(damage))),
        };
        // The store has files with other arguments under other names.
        entry.note.arguments.clone_from(&self.request.settings.arguments);
        add_note(&self.request.root, self.name(module), &entry.note)?;
        self.place_files(module, inputs, &entry.outputs, &entry.log)?;
        let path = self.recording_path(module);
        if entry.has_recordings {
            create_parent(&path)?;
            at(std::fs::rename(new.join(file_name("cbor")), &path), &path)?;
        } else {
            let _ = std::fs::remove_file(&path);
        }
        let _ = std::fs::remove_dir_all(&new);
        Ok(State::Taken(inputs.interface(entry.outputs.parts), entry.note))
    }

    /// Lets other worktrees use what this build has made of a module. `outputs` are the hashes of its files, which are in
    /// their places by now. A problem is no reason to stop.
    fn put_into_store(&mut self, module: usize, inputs: &Inputs, entry: &Entry) -> Result<(), String> {
        let Some(store) = &self.store else { return Ok(()) };
        // Another worktree can have other versions of the files that this one has read.
        if !entry.note.files_read.is_empty() || !self.plan.is_open(module) {
            return Ok(());
        }
        let files = |extension: &str| match extension {
            "c" => self.plan.code_path(module),
            "cbor" => self.recording_path(module),
            other => self.plan.compiled_path(module, other),
        };
        let result = store.put(self.name(module), inputs, &self.kind(module).describe(), entry, &files);
        let has_failed = store.has_failed();
        result.or_else(|problem| {
            // After a problem, the store isn't asked again.
            if has_failed && !std::mem::replace(&mut self.has_told_store, true) {
                (self.say)(&format!("this build puts no more files into the store: {problem}"));
            }
            self.write_log(&json!({"step": "no entry for the store", "problem": problem}))
        })
    }

    fn fail(&mut self, module: usize, reason: Option<String>, messages: Vec<Value>) {
        let file = self.plan.modules[module].source.path.clone();
        let module = self.name(module).to_string();
        self.summary.unfinished.push(Unfinished { module, file, reason, messages });
    }

    fn kind(&self, module: usize) -> Kind {
        let library = self.plan.library(module);
        let options: serde_json::Map<String, Value> =
            library.options.iter().map(|(name, value, _)| (name.clone(), value.clone())).collect();
        Kind {
            is_module: self.plan.modules[module].source.header.is_module,
            options: Value::from(options).to_string(),
            arguments: library.all_arguments(),
        }
    }

    fn run(&mut self) -> Result<(), String> {
        loop {
            if let Some(best) = self.best_ready(|_| true) {
                self.use_worker(self.kind(self.ready[best]))?;
            } else if self.for_lean.is_empty() {
                return Ok(());
            }
            self.check_with_lean()?;
        }
    }

    /// The place in `ready` of the file with the longest chain, among those that `fits` chooses.
    fn best_ready(&self, fits: impl Fn(usize) -> bool) -> Option<usize> {
        let places = (0..self.ready.len()).filter(|&place| fits(self.ready[place]));
        places.max_by_key(|&place| self.chains[self.ready[place]])
    }

    /// Where a file can be checked, if a worker has planned for it.
    fn turn(&self, module: usize) -> Option<(usize, usize)> {
        self.turns.get(&module).copied()
    }

    /// The files that a new worker has to plan for: none, if the plan has all that are ready. If only a few are, these are
    /// often the only ones: a changed proof usually changes nothing for importers. Else, all that are left, and also if many
    /// of those have never been built: a worker that didn't plan for them would soon be replaced.
    fn files_to_plan(&self, kind: &Kind) -> Vec<usize> {
        let ready: Vec<usize> = self.ready.iter().copied().filter(|&module| self.kind(module) == *kind).collect();
        if ready.iter().all(|&module| self.turn(module).is_some()) {
            Vec::new()
        } else {
            let few = 2 * self.request.settings.jobs.count();
            let open = self.open_files(kind);
            let is_new = |&&module: &&usize| self.plan.record(module, None, &self.cache).is_none();
            let are_few = ready.len() <= few && open.iter().filter(is_new).take(few + 1).count() <= few;
            if self.summary.workers == 0 && are_few { ready } else { open }
        }
    }

    fn is_for(&self, kind: &Kind, turn: (usize, usize)) -> impl Fn(usize) -> bool {
        move |module| self.turn(module) == Some(turn) && self.kind(module) == *kind
    }

    /// The next turn that has something to do in a process, or in any if there is none yet.
    fn next_turn(&self, kind: &Kind, after: Option<(usize, usize)>) -> Option<(usize, usize)> {
        let ready =
            self.ready.iter().filter(|&&module| self.kind(module) == *kind).filter_map(|&module| self.turn(module));
        ready.filter(|turn| after.is_none_or(|after| turn.0 == after.0 && turn.1 > after.1)).min()
    }

    /// Everything that Lean reads from a setup file, for one module or for none.
    fn setup(&self, kind: &Kind, module: Option<usize>, artifacts: Value) -> Value {
        json!({
            "name": module.map_or("_loial", |module| self.name(module)),
            "package": module.map_or(Value::Null, |module| self.plan.package(module).id.clone()),
            "isModule": kind.is_module,
            "options": serde_json::from_str::<Value>(&kind.options).unwrap_or_default(),
            "plugins": [],
            "dynlibs": [],
            "importArts": artifacts,
        })
    }

    /// Where the compiled files of some modules of packages are. Those of the project itself are found by their names.
    fn artifacts(&self, modules: &[usize]) -> Value {
        let files = in_parallel_on(modules, &self.cores, |&module| {
            let paths =
                self.plan.locate(module, None, self.plan.record(module, None, &self.cache)?.as_ref(), &self.cache)?;
            let (data, code) = paths.split_at(paths.len().min(3));
            Some((self.name(module).to_string(), json!([data, code])))
        });
        files.into_iter().flatten().collect::<serde_json::Map<_, _>>().into()
    }

    /// The variables that `lean` and the worker need.
    fn set_environment(&self, command: &mut Command, threads: usize) {
        let workspace = &self.plan.workspace;
        let folders = workspace.packages.iter().map(|package| &package.compiled);
        command.current_dir(&workspace.root).env("LEAN_SYSROOT", &workspace.system_root);
        command.env("LEAN_PATH", std::env::join_paths(folders).unwrap_or_default());
        command.env("LEAN_NUM_THREADS", threads.to_string());
    }

    /// Everything that is fixed when a worker starts, except for its kind.
    fn worker_key(&self, worker: &Path) -> String {
        let settings = &self.request.settings;
        let recordings = self.request.recordings == Recorded::Proofs;
        let program = (worker, stamp(worker), settings.jobs.count(), &settings.arguments, recordings);
        format!("{program:?} {}", self.plan.workspace.key)
    }

    /// The modules of packages, with the hashes of what they were made from.
    fn packages(&self) -> HashMap<String, u64> {
        let modules = (0..self.plan.modules.len()).filter(|&module| !self.plan.is_own(module));
        let record =
            |module| Some((self.name(module).to_string(), self.plan.record(module, None, &self.cache)?.inputs));
        modules.filter_map(record).collect()
    }

    fn stop_kept_worker(&mut self) {
        if let Some(kept) = self.kept_worker.take() {
            self.stop_and_count(kept);
        }
    }

    /// Ends a worker, and adds what it used in this build to the summary.
    fn stop_and_count(&mut self, kept: KeptWorker) -> Usage {
        let private_bytes = kept.worker.usage().private_bytes;
        let usage = Usage { private_bytes, ..kept.worker.stop() };
        self.summary.processor_time += usage.processor_time.saturating_sub(kept.used_before);
        let peak = peak_since(kept.peak_before, &usage);
        self.summary.peak_private_bytes = self.summary.peak_private_bytes.max(peak);
        usage
    }

    /// A worker from before, if it fits and only a few files are left. For many, a new one with a plan is better.
    fn take_kept_worker(&mut self, kind: &Kind) -> Result<Option<KeptWorker>, String> {
        let Some(mut kept) = self.kept_worker.take() else { return Ok(None) };
        let few = 2 * self.request.settings.jobs.count();
        let ready: Vec<usize> = self.ready.iter().copied().filter(|&module| self.kind(module) == *kind).collect();
        let is_first = self.summary.built == 0 && self.summary.workers == 0;
        let are_few = ready.len() <= few && (is_first || self.open_files(kind).len() <= few);
        let program = self.request.settings.worker(&self.request.root, &|line| (self.say)(line))?;
        let packages = self.packages();
        let is_same = |(name, inputs): (&String, &u64)| packages.get(name).is_none_or(|now| now == inputs);
        let fits = kept.kind == *kind && kept.key == self.worker_key(&program) && kept.packages.iter().all(is_same);
        if !are_few || !fits {
            *self.kept_worker = Some(kept);
            self.stop_kept_worker();
            return Ok(None);
        }
        let new = |&module: &usize| !self.plan.is_own(module) && !kept.packages.contains_key(self.name(module));
        let new: Vec<usize> = (0..self.plan.modules.len()).filter(new).collect();
        if !new.is_empty() {
            let request =
                json!({"command": "more", "importArts": self.artifacts(&new), "origins": self.package_origins(&new)});
            if kept.worker.ask(&request, LOAD_LIMIT).is_err() {
                return Ok(None);
            }
            kept.packages.extend(packages);
        }
        self.turns.extend(ready.into_iter().map(|module| (module, (0, 0))));
        kept.worker.use_cores(self.cores.clone());
        Ok(Some(kept))
    }

    fn start_worker(&mut self, kind: &Kind) -> Result<KeptWorker, String> {
        let settings = &self.request.settings;
        let jobs = settings.jobs.count();
        (self.say)(&format!("starting a worker for up to {jobs} cores"));
        let start = Instant::now();
        let program = settings.worker(&self.request.root, &|line| (self.say)(line))?;
        let mut command = Command::new(&program);
        let arguments = LeanArguments::parse(&kind.arguments)?;
        command.args(&settings.arguments).args(&arguments.options);
        arguments.set_stack(&mut command);
        self.set_environment(&mut command, jobs);
        // With some options, Lean prints there what each file took.
        let printed_path = self.folder.join("worker.log");
        let printed = at(File::options().create(true).append(true).open(&printed_path), &printed_path)?;
        command.stderr(printed);
        let mut worker = Worker::start(command)?;
        worker.use_cores(self.cores.clone());
        // By what they import from packages.
        let mut same: HashMap<Vec<Import>, Vec<usize>> = HashMap::new();
        for module in self.files_to_plan(kind) {
            same.entry(self.package_imports(module)).or_default().push(module);
            // The plan has another place for most.
            self.turns.insert(module, (0, 0));
        }
        let packages: Vec<usize> = (0..self.plan.modules.len()).filter(|&m| !self.plan.is_own(m)).collect();
        let (lists, files): (Vec<_>, Vec<_>) = same.into_iter().unzip();
        let lists: Vec<Value> = lists.iter().map(|list| list.iter().map(import_to_json).collect()).collect();
        let request = json!({
            "command": "load",
            "setup": self.setup(kind, None, self.artifacts(&packages)),
            "isModule": kind.is_module,
            "recordsProofs": self.request.recordings == Recorded::Proofs,
            "files": lists,
            "origins": self.package_origins(&packages),
        });
        let answer = worker.ask(&request, LOAD_LIMIT)?;
        let version = answer.value["leanVersion"].as_str().unwrap_or("unknown");
        if version != self.plan.workspace.lean_version {
            let expected = &self.plan.workspace.lean_version;
            return Err(format!("the worker was built for Lean {version}, but the project uses {expected}"));
        }
        let mut counts = Vec::new();
        for (process, turns) in answer.value["processes"].as_array().into_iter().flatten().enumerate() {
            for (turn, lists) in turns.as_array().into_iter().flatten().enumerate() {
                let lists =
                    lists.as_array().into_iter().flatten().filter_map(|list| usize::try_from(list.as_u64()?).ok());
                let modules: Vec<usize> = lists.filter_map(|list| files.get(list)).flatten().copied().collect();
                counts.push(json!([process, turn, modules.len()]));
                self.turns.extend(modules.into_iter().map(|module| (module, (process, turn))));
            }
        }
        self.summary.workers += 1;
        self.write_log(&json!({
            "step": "worker",
            "milliseconds": start.elapsed().as_millis() as u64,
            "turns": counts,
        }))?;
        Ok(KeptWorker {
            worker,
            kind: kind.clone(),
            key: self.worker_key(&program),
            packages: self.packages(),
            told: HashMap::new(),
            used_before: Duration::ZERO,
            peak_before: 0,
            is_old: false,
        })
    }

    /// The versions of finished files that a worker doesn't know yet. The same inputs can give other files, for example if
    /// proofs were replayed, so the hashes of the files belong to a version.
    fn new_versions(&self, modules: &[usize], told: &mut HashMap<String, String>) -> Value {
        let version = |&module: &usize| {
            let record = self.plan.record(module, None, &self.cache)?;
            let version = format!("{:016x}-{:016x}", record.inputs, mix_all(record.outputs.parts.iter().copied()));
            let name = self.name(module).to_string();
            let is_new = told.insert(name.clone(), version.clone()).as_ref() != Some(&version);
            is_new.then(|| json!([name, version]))
        };
        modules.iter().filter_map(version).collect()
    }

    /// For each module, the hash of everything that it was made from.
    fn package_origins(&self, modules: &[usize]) -> Value {
        let origin = |&module: &usize| {
            let record = self.plan.record(module, None, &self.cache)?;
            Some(json!([self.name(module), format!("{:016x}", record.inputs)]))
        };
        modules.iter().filter_map(origin).collect()
    }

    /// Lets the worker make states from which many files of a turn can start.
    fn prepare(&mut self, worker: &mut Worker, kind: &Kind, turn: (usize, usize)) -> Result<(), String> {
        let start = Instant::now();
        let files = self.sample(kind, turn);
        let answer = worker.ask(&json!({"command": "prepare", "files": files}), LOAD_LIMIT)?;
        self.write_log(&json!({
            "step": "turn",
            "turn": [turn.0, turn.1],
            "milliseconds": start.elapsed().as_millis() as u64,
            "sharedStates": answer.value["sharedStates"],
        }))
    }

    fn open_files(&self, kind: &Kind) -> Vec<usize> {
        let is_open = |&module: &usize| self.interfaces[module].is_none() && self.kind(module) == *kind;
        (0..self.plan.modules.len()).filter(is_open).collect()
    }

    /// Whether another file that isn't finished could be checked beside this one. Those that import it can't.
    fn has_company(&self, module: usize) -> bool {
        let mut importers = HashSet::from([module]);
        let mut open = vec![module];
        while let Some(module) = open.pop() {
            open.extend(self.importers[module].iter().filter(|&&importer| importers.insert(importer)));
        }
        (0..self.plan.modules.len())
            .any(|other| self.plan.is_own(other) && self.interfaces[other].is_none() && !importers.contains(&other))
    }

    /// What some of the files that are left import from packages, directly or through files of the project. The latter
    /// aren't all compiled yet.
    fn sample(&self, kind: &Kind, turn: (usize, usize)) -> Value {
        let files: Vec<usize> =
            self.open_files(kind).into_iter().filter(|&file| self.turn(file) == Some(turn)).collect();
        let step = files.len().div_ceil(SAMPLE).max(1);
        let mut lists: Vec<Value> = Vec::new();
        for &file in files.iter().step_by(step) {
            let imports: Vec<Value> = self.package_imports(file).iter().map(import_to_json).collect();
            lists.push(imports.into());
        }
        lists.into()
    }

    fn package_imports(&self, file: usize) -> Vec<Import> {
        self.visible_imports(file).1
    }

    /// The project's modules that a file sees, and what these and the file import from packages.
    fn visible_imports(&self, file: usize) -> (HashSet<usize>, Vec<Import>) {
        let mut found: Vec<Import> = Vec::new();
        let mut seen = HashMap::new();
        let mut open = vec![(file, true, false)];
        while let Some((module, sees_all, is_meta)) = open.pop() {
            let module = &self.plan.modules[module];
            let mut next = Vec::new();
            for (import, number) in module.source.header.imports.iter().zip(&module.imports) {
                if !sees_all && !import.is_exported {
                    continue;
                }
                let is_meta = is_meta || import.is_meta;
                match number.filter(|&number| self.plan.is_own(number)) {
                    Some(number) => {
                        let sees_all = !module.source.header.is_module;
                        if seen.insert((number, sees_all, is_meta), ()).is_none() {
                            next.push((number, sees_all, is_meta));
                        }
                    }
                    None => {
                        let import = Import { is_meta, import_all: false, ..import.clone() };
                        if !found.contains(&import) {
                            found.push(import);
                        }
                    }
                }
            }
            open.extend(next.into_iter().rev());
        }
        (seen.into_keys().map(|(number, _, _)| number).collect(), found)
    }

    /// Checks files of one kind until none is ready, or until the worker has to be replaced.
    fn use_worker(&mut self, kind: Kind) -> Result<(), String> {
        self.claim_share();
        let (mut kept, is_prepared) = match self.take_kept_worker(&kind)? {
            Some(kept) => (kept, true),
            None => (self.start_worker(&kind)?, false),
        };
        let mut running: Vec<Running> = Vec::new();
        let mut refused = Vec::new();
        let (mut answers, mut is_full) = (0, false);
        // A kept worker has its states, and isn't prepared again.
        let mut turn = is_prepared.then_some((0, 0));
        let mut told = 0;
        memory::set_in_build(kept.worker.process_id(), true);
        // How many states it keeps for later files.
        let mut states = 0;
        let mut signs = Signs { used: kept.worker.usage().processor_time, last: Instant::now() };
        let result = loop {
            if running.is_empty() && !is_full && answers > 0 {
                match self.make_room(&mut kept.worker) {
                    Ok(has_room) => is_full = !has_room,
                    Err(problem) => break Err(problem),
                }
            }
            let worker = &mut kept.worker;
            if running.is_empty()
                && !is_full
                && turn.is_none_or(|turn| self.best_ready(self.is_for(&kind, turn)).is_none())
            {
                turn = self.next_turn(&kind, turn);
                let Some(turn) = turn else { break Ok(()) };
                if let Err(problem) = self.prepare(worker, &kind, turn) {
                    break Err(problem);
                }
            }
            if let Err(problem) = self.fit_memory(worker, &mut states, running.len()) {
                break Err(problem);
            }
            let mut broken = None;
            // Whether a file isn't started only because of memory. Another build can end at any time, and then there is more.
            let mut is_held_back = false;
            while running.len() < self.request.settings.jobs.count()
                && !is_full
                && let Some(turn) = turn
                && let Some(place) = self.best_ready(self.is_for(&kind, turn))
            {
                if !self.has_room_beside(worker, &running) {
                    is_held_back = true;
                    break;
                }
                let module = self.ready.swap_remove(place);
                let Some(text) = self.text_of(module) else { continue };
                let (check, mut request) = self.start_check(&kind, module, None, &text)?;
                request["origins"] = self.new_versions(&self.finished[told..], &mut kept.told);
                told = self.finished.len();
                running.push(check);
                if let Err(problem) = worker.send(&request) {
                    broken = Some(problem);
                    break;
                }
            }
            if running.is_empty() {
                break Ok(());
            }
            let answer = match broken {
                Some(problem) => Err(problem),
                None => self.receive(
                    worker,
                    &mut signs,
                    Some(if is_held_back { MEMORY_INTERVAL } else { 5 * MEMORY_INTERVAL }),
                ),
            };
            let answer = match answer {
                Ok(None) => continue,
                Ok(Some(answer)) if answer.error().is_none() => answer,
                Ok(Some(answer)) => break Err(answer.error().unwrap_or_default().to_string()),
                Err(problem) => break Err(problem),
            };
            let place = running.iter().position(|check| Some(check.module as u64) == answer.id());
            let Some(place) = place else { break Err("the worker answered for a file that it doesn't have".into()) };
            let check = running.swap_remove(place);
            let details = &answer.value;
            if let Some(reason) = details["refused"].as_str() {
                self.write_log(&json!({"step": "refused", "module": self.name(check.module), "problem": reason}))?;
                let needs_lean = details["needsLean"] == true;
                if details["hasUnwrittenSorry"] == true {
                    if details["replayed"].as_u64().is_some_and(|count| count > 0) {
                        // It can come from a replayed proof, and then the file has none.
                        let Some(text) = self.text_of(check.module) else { continue };
                        let (check, request) = self.start_check(&kind, check.module, Some(Vec::new()), &text)?;
                        running.push(check);
                        if let Err(problem) = worker.send(&request) {
                            break Err(problem);
                        }
                        continue;
                    }
                    self.with_unwritten_sorry.insert(check.module);
                }
                if needs_lean && self.needs_helpers(check.module, details)? {
                    continue;
                }
                if kept.is_old && !needs_lean {
                    // That can come from earlier builds, and a new worker decides.
                    (self.say)(&format!("the worker is replaced: {reason}"));
                    self.ready.push(check.module);
                    // The new one makes its own plan.
                    self.turns.clear();
                    is_full = true;
                    continue;
                }
                self.learn_unknown_state(check.module, details, reason);
                if needs_lean
                    || answers == 0
                    || details["unknownState"].is_string()
                    || self.refused.contains(&check.module)
                {
                    self.leave_to_lean(check.module, reason);
                } else {
                    refused.push(check.module);
                }
                continue;
            }
            answers += 1;
            let is_failed_replay = details["ok"] != true && details["replayed"].as_u64().is_some_and(|count| count > 0);
            if is_failed_replay {
                // A replayed proof may be the reason. Without recordings, everything is searched.
                self.write_log(&json!({"step": "failed replay", "module": self.name(check.module)}))?;
                let Some(text) = self.text_of(check.module) else { continue };
                let (check, request) = self.start_check(&kind, check.module, Some(Vec::new()), &text)?;
                running.push(check);
                if let Err(problem) = worker.send(&request) {
                    break Err(problem);
                }
                continue;
            }
            if !self.needs_helpers(check.module, details)? {
                self.take_answer(check, details)?;
            }
        };
        if result.is_ok() && !is_full && refused.is_empty() {
            *self.kept_worker = Some(kept);
            return Ok(());
        }
        let usage = self.stop_and_count(kept);
        self.write_log(&json!({
            "step": "end of worker",
            "problem": result.as_ref().err(),
            "isFull": is_full,
            "processorMilliseconds": usage.processor_time.as_millis() as u64,
            "privateMegabytes": usage.peak_private_bytes >> 20,
        }))?;
        if let Some(reason) = self.stopped.take() {
            return Err(reason);
        }
        if let Err(problem) = result {
            // One of these can be the reason, and `lean` finds out which one.
            (self.say)(&format!("{problem}; its files are checked by lean now"));
            if running.is_empty()
                && let Some(place) = self.best_ready(|module| self.kind(module) == kind)
            {
                // Nothing was running, so the next worker would have the same problem with it.
                let module = self.ready.swap_remove(place);
                self.leave_to_lean(module, &problem);
            }
            running.iter().for_each(|check| self.leave_to_lean(check.module, &problem));
        }
        self.refused.extend(&refused);
        self.ready.extend(refused);
        Ok(())
    }

    /// Takes part in what all builds on this machine may use together. Without a share, there is still the build's own limit.
    fn claim_share(&mut self) {
        let settings = &self.request.settings;
        if self.share.is_none()
            && let Some(folder) = &settings.usage_folder
        {
            self.share = Share::claim(folder, settings.memory).ok();
        }
    }

    /// With too much memory, the worker drops the states that no running file needs, also during a pause. One file goes on in any
    /// case.
    fn fit_memory(&mut self, worker: &mut Worker, states: &mut usize, running: usize) -> Result<(), String> {
        let used = worker.usage().private_bytes;
        let limit = self.memory_limit(used);
        let is_too_much = used > limit;
        let next = if is_too_much { 1 } else { KEPT_STATES };
        if *states != next && (is_too_much || used + 2 * ROOM_FOR_A_FILE < limit) {
            *states = next;
            worker.limit_memory(next, 1)?;
        }
        if is_too_much && running == 1 && !std::mem::replace(&mut self.has_told_excess, true) {
            (self.say)(&format!(
                "a single file needs more memory than the limit: {} MB of {} MB. It goes on alone",
                used / 1_000_000,
                limit / 1_000_000
            ));
        }
        Ok(())
    }

    /// How much private memory this build may have at the moment.
    fn memory_limit(&mut self, used: u64) -> u64 {
        match self.watched.changed() {
            Some(Ok(settings)) if settings.has_server => {
                if let Some(share) = &mut self.share {
                    share.set_total(settings.memory);
                }
            }
            Some(Err(problem)) => (self.say)(&format!("{problem} This build keeps the earlier settings")),
            _ => {}
        }
        let own = self.request.settings.memory_per_build;
        let limit = self.share.as_mut().map_or(own, |share| share.limit(used).min(own));
        let limit = match memory::pressure() {
            Pressure::None => limit,
            Pressure::Some => limit / 4 * 3,
            Pressure::High => limit.min(SMALL_WORKER),
        };
        if limit < own && used + ROOM_FOR_A_FILE > limit && !std::mem::replace(&mut self.has_told_limit, true) {
            let megabytes = limit / 1_000_000;
            (self.say)(&format!("{megabytes} MB of memory are left for this build, so it checks fewer files at once"));
        }
        limit
    }

    /// Whether another file can be checked beside those that are running. One file can always be checked.
    fn has_room_beside(&mut self, worker: &Worker, running: &[Running]) -> bool {
        if let Some(share) = &mut self.share {
            share.wanted = 0;
        }
        if running.is_empty() {
            return true;
        }
        // What the latest ones need doesn't show yet.
        let new = running.iter().filter(|check| check.sent.elapsed() < Duration::from_secs(3)).count() as u64;
        let used = worker.usage().private_bytes;
        let has_room = used + (new + 1) * ROOM_FOR_A_FILE <= self.memory_limit(used);
        if let Some(share) = &mut self.share
            && !has_room
        {
            share.wanted = ROOM_FOR_A_FILE;
        }
        has_room
    }

    /// For a worker without files: if it has too much memory, it forgets what only saves time. Returns whether it can go on.
    /// A small worker always can, because a new one would soon be as large.
    fn make_room(&mut self, worker: &mut Worker) -> Result<bool, String> {
        let used = worker.usage().private_bytes;
        if used <= self.memory_limit(used) {
            return Ok(true);
        }
        worker.rest()?;
        let left = worker.usage().private_bytes;
        let limit = self.memory_limit(left);
        self.write_log(&json!({
            "step": "less memory",
            "megabytes": used >> 20,
            "leftMegabytes": left >> 20,
            "limitMegabytes": limit >> 20,
        }))?;
        // Just below the limit, it would have to do this after every file.
        Ok(left <= SMALL_WORKER || left <= limit / 5 * 4)
    }

    fn leave_to_lean(&mut self, module: usize, reason: &str) {
        self.for_lean.push(module);
        *self.summary.lean_reasons.entry(reason.into()).or_default() += 1;
    }

    /// Waits for the next answer, or until the build is to stop. Then `stopped` has the reason.
    /// With a limit, there can be none in that time.
    fn receive(
        &mut self,
        worker: &mut Worker,
        signs: &mut Signs,
        time_limit: Option<Duration>,
    ) -> Result<Option<Answer>, String> {
        let start = Instant::now();
        let limit = self.request.settings.stuck_after;
        loop {
            if time_limit.is_some_and(|limit| start.elapsed() > limit) {
                return Ok(None);
            }
            match worker.next_event(LOOK_INTERVAL)? {
                Some(Event::Answer(value)) => {
                    *signs = Signs { used: worker.usage().processor_time, last: Instant::now() };
                    return Ok(Some(Answer { value, printed: Vec::new() }));
                }
                Some(_) => {}
                None => {
                    if let Some(reason) = (self.stop_reason)() {
                        self.stopped = Some(reason.clone());
                        return Err(reason);
                    }
                    let now = worker.usage().processor_time;
                    if self.cores.is_paused() {
                        // It isn't allowed to do anything.
                        *signs = Signs { used: now, last: Instant::now() };
                        let is_first = !std::mem::replace(&mut self.has_told_pause, true);
                        if is_first || self.said.elapsed() > Duration::from_secs(10) {
                            self.said = Instant::now();
                            (self.say)(PAUSED);
                        }
                    } else if now > signs.used + STILL.mul_f64(limit.as_secs_f64() / 100.0) {
                        *signs = Signs { used: now, last: Instant::now() };
                    } else if signs.last.elapsed() > limit {
                        return Err(format!("the worker has done nothing for {} s", limit.as_secs()));
                    }
                }
            }
        }
    }

    /// A folder for the files that belong to one module, until they are finished.
    fn new_folder(&self, module: usize) -> Result<PathBuf, String> {
        let folder = self.folder.join("new").join(module.to_string());
        at(std::fs::create_dir_all(&folder), &folder)?;
        Ok(folder)
    }

    fn recording_path(&self, module: usize) -> PathBuf {
        recordings_folder(&self.request.root).join(relative_module_path(self.name(module), "cbor"))
    }

    /// Gives files that were never built the recordings of theorems with the same names, whichever files these were in. So
    /// proofs that move to a new file are replayed. This happens before anything is built, because the old file loses the
    /// recordings of what it no longer has. What is found is written at once, for the case that the new file has errors at first.
    fn find_moved_recordings(&mut self) -> Result<(), String> {
        let is_new = |&module: &usize| {
            self.interfaces[module].is_none()
                && self.plan.is_own(module)
                && !self.is_fresh(module)
                && !self.notes.contains_key(self.name(module))
                && !self.recording_path(module).exists()
        };
        let mut new: Vec<(usize, HashSet<String>)> = Vec::new();
        for module in (0..self.interfaces.len()).filter(is_new) {
            let names =
                std::fs::read_to_string(&self.plan.modules[module].source.path).map(|text| theorem_names(&text));
            new.extend(names.ok().filter(|names| !names.is_empty()).map(|names| (module, names)));
        }
        if new.is_empty() {
            return Ok(());
        }
        let start = Instant::now();
        let mut files = Vec::new();
        find_recordings(&recordings_folder(&self.request.root), &mut files);
        files.sort();
        let mut found: HashMap<usize, Vec<Recording>> = HashMap::new();
        for path in &files {
            let Ok(declarations) = RecordingFile::declarations(path) else { continue };
            let declarations: HashSet<String> = declarations.iter().map(|name| last_part(name)).collect();
            if new.iter().all(|(_, names)| names.is_disjoint(&declarations)) {
                continue;
            }
            let Some(file) = RecordingFile::read(path).ok().filter(|file| file.fingerprints == FINGERPRINTS) else {
                continue;
            };
            for recording in file.recordings {
                let name = last_part(&recording.declaration);
                for (module, _) in new.iter().filter(|(_, names)| names.contains(&name)) {
                    found.entry(*module).or_default().push(recording.clone());
                }
            }
        }
        let count = found.values().map(Vec::len).sum::<usize>();
        for (module, mut recordings) in found {
            recordings.sort_by_key(|recording| !recording.has_all_uses());
            let mut seen = HashSet::new();
            let recordings = recordings.into_iter().filter(|recording| seen.insert((recording.goal, recording.tactic)));
            let path = self.recording_path(module);
            let file = RecordingFile::new(self.plan.workspace.lean_version.clone(), recordings.collect());
            at(file.write(&path), &path)?;
        }
        self.write_log(&json!({
            "step": "find moved recordings", "files": files.len(), "found": count,
            "milliseconds": start.elapsed().as_millis() as u64
        }))
    }

    /// The recordings of a file, and what another checkout has besides. A file that can't be read has none.
    fn read_recordings(&self, module: usize) -> (Vec<Recording>, Option<u64>) {
        let mut known = RecordingFile::read(&self.recording_path(module)).map_or(Vec::new(), |file| file.recordings);
        let from = self.request.recordings_from.as_ref();
        let path = from.map(|folder| folder.join(relative_module_path(self.name(module), "cbor")));
        let Some(other) = path.and_then(|path| RecordingFile::read(&path).ok()) else { return (known, None) };
        if other.fingerprints == FINGERPRINTS {
            let own: HashSet<_> = known.iter().map(|recording| (recording.goal, recording.tactic)).collect();
            known.extend(other.recordings.into_iter().filter(|other| !own.contains(&(other.goal, other.tactic))));
        }
        (known, Some(other.fingerprints))
    }

    fn incomplete_uses(&self, targets: &[String]) -> Vec<String> {
        let is_named = |module: &str| {
            !matches!(self.request.targets, Targets::Default) && targets.iter().any(|target| target == module)
        };
        let is_meant = |module: &&str| self.built.contains(*module) || is_named(module);
        let has_some = |module: &&str| self.notes.get(*module).is_some_and(|note| note.has_incomplete_uses);
        let finished = self.finished.iter().map(|&module| self.name(module)).filter(has_some).filter(is_meant);
        finished.map(String::from).collect::<BTreeSet<_>>().into_iter().collect()
    }

    fn recordings_problem(&self) -> Option<String> {
        let folder = self.request.recordings_from.as_ref()?.display();
        let old: usize = self.others.iter().filter(|(kind, _)| **kind != FINGERPRINTS).map(|(_, count)| count).sum();
        let kinds: Vec<String> = self.others.keys().filter(|kind| **kind != FINGERPRINTS).map(u64::to_string).collect();
        if old > 0 {
            return Some(format!(
                "{old} files have recordings of another version of Loial in {folder}, which can't be replayed \
                 (fingerprints {}, and this version has {FINGERPRINTS}). `loial build --fresh` in that project replaces them",
                kinds.join(", ")
            ));
        }
        if self.summary.built == 0 || self.summary.replayed > 0 {
            return None;
        }
        Some(match self.others.get(&FINGERPRINTS) {
            None => format!("{folder} has no recordings of the files that were built"),
            Some(count) => {
                format!(
                    "nothing was replayed: {folder} has recordings of {count} built files, but for other goals or texts"
                )
            }
        })
    }

    fn inputs(&self, module: usize) -> Result<Inputs, String> {
        let inputs = self.plan.inputs(module, &self.interfaces);
        inputs.ok_or_else(|| format!("{} was started before its imports", self.name(module)))
    }

    /// The text of a module, if it is still the one that the build began with. The worker gets this one and doesn't read the
    /// file, so the record can't be about another text. Otherwise the module has failed.
    fn text_of(&mut self, module: usize) -> Option<String> {
        let source = self.plan.modules[module].source.clone();
        let text = std::fs::read_to_string(&source.path).ok().filter(|text| source_hash(text) == source.hash);
        if text.is_none() {
            self.fail(module, Some(CHANGED.into()), Vec::new());
        }
        text
    }

    /// Whether another program has built an import since this build has seen it. The files that Lean has read can be others then.
    fn changed_import(&self, module: usize) -> Option<String> {
        let mut imports = self.plan.modules[module].imports.iter().flatten().copied();
        imports.find(|&import| !self.is_as_seen(import)).map(|import| self.name(import).to_string())
    }

    fn is_as_seen(&self, module: usize) -> bool {
        self.stamps.get(&module).is_none_or(|then| stamp(&self.plan.compiled_path(module, "trace")) == *then)
    }

    fn start_check(
        &self,
        kind: &Kind,
        module: usize,
        known: Option<Vec<Recording>>,
        text: &str,
    ) -> Result<(Running, Value), String> {
        // Without recordings, all proofs are to be searched.
        let continues = self.keeps && known.is_none() && !self.is_fresh(module);
        let (known, other_fingerprints) = match known {
            Some(known) => (known, None),
            None if self.is_fresh(module) => (Vec::new(), None),
            None => self.read_recordings(module),
        };
        let new = self.new_folder(module)?;
        let source = &self.plan.modules[module].source;
        let request = json!({
            "command": "check",
            "id": module,
            "source": source.path,
            "text": text,
            "setup": self.setup(kind, Some(module), json!({})),
            "olean": new.join("M.olean"),
            "ilean": new.join("M.ilean"),
            "c": new.join("M.c"),
            "recordings": known.iter().map(recording_to_json).collect::<Vec<_>>(),
            "keeps": self.keeps,
            "continues": continues,
            "threads": self.has_company(module).then(|| self.request.settings.jobs.count()),
        });
        let inputs = self.inputs(module)?;
        Ok((Running { module, inputs, known, other_fingerprints, sent: Instant::now() }, request))
    }

    fn take_answer(&mut self, check: Running, details: &Value) -> Result<(), String> {
        let Running { module, inputs, known, other_fingerprints, sent } = check;
        if let Some(kind) = other_fingerprints {
            *self.others.entry(kind).or_default() += 1;
        }
        let mut entry = details.clone();
        for field in ["messages", "recordings", "axioms"] {
            entry.as_object_mut().map(|entry| entry.remove(field));
        }
        let recordings = recordings_from_answer(&details["recordings"], known)?;
        let milliseconds = sent.elapsed().as_millis() as u64;
        entry["step"] = "check".into();
        entry["module"] = self.name(module).into();
        entry["milliseconds"] = milliseconds.into();
        self.write_log(&entry)?;
        let messages = details["messages"].as_array().cloned().unwrap_or_default();
        let files = details["filesRead"].as_array().into_iter().flatten();
        let files = files.map(|file| Some((PathBuf::from(file[0].as_str()?), file[1].as_str()?.parse().ok()?)));
        let note = Note {
            inputs: inputs.hash,
            milliseconds,
            made_by: FORMAT,
            checked_by: self.request.settings.worker_version(),
            arguments: self.request.settings.arguments.clone(),
            replayed: details["replayed"].as_u64().unwrap_or(0),
            fails: false,
            has_incomplete_uses: !recordings.iter().all(Recording::has_all_uses),
            files_read: files.collect::<Option<_>>().ok_or("unreadable names of files")?,
        };
        if details["ok"] == true {
            add_note(&self.request.root, self.name(module), &note)?;
        }
        let is_accepted = details["ok"] == true;
        let Some((outputs, log)) = self.take_files(module, &inputs, is_accepted, messages)? else { return Ok(()) };
        self.summary.replayed += note.replayed;
        self.built.insert(self.name(module).to_string());
        self.notes.insert(self.name(module).to_string(), note.clone());
        let path = self.recording_path(module);
        let has_recordings = !recordings.is_empty();
        if has_recordings {
            let lean_version = self.plan.workspace.lean_version.clone();
            at(RecordingFile::new(lean_version, recordings).write(&path), &path)?;
        } else {
            let _ = std::fs::remove_file(&path);
        }
        self.put_into_store(module, &inputs, &Entry { outputs, log, note, has_recordings })
    }

    /// Puts the new files of a module where Lake wants them, and goes on with its importers. Returns the hashes of the files and
    /// what Lean has said, or nothing if the module isn't finished.
    fn take_files(
        &mut self,
        module: usize,
        inputs: &Inputs,
        is_accepted: bool,
        messages: Vec<Value>,
    ) -> Result<Option<(Outputs, Vec<Value>)>, String> {
        let new = self.new_folder(module)?;
        let source = self.plan.modules[module].source.clone();
        if std::fs::read_to_string(&source.path).ok().map(|text| source_hash(&text)) != Some(source.hash) {
            self.fail(module, Some(CHANGED.into()), Vec::new());
            return Ok(None);
        }
        if let Some(import) = self.changed_import(module) {
            let reason = format!("another program has built its import {import} at the same time");
            self.fail(module, Some(reason), Vec::new());
            return Ok(None);
        }
        let extensions = if source.header.is_module { &PARTS[..] } else { &PARTS[..1] };
        let is_written = extensions.iter().chain(&["ilean", "c"]).all(|part| new.join(file_name(part)).is_file());
        if !is_accepted || !is_written {
            let is_error = |message: &Value| message["severity"] == "error";
            let reason = (!messages.iter().any(is_error)).then(|| "Lean ended without a result".to_string());
            // If anything had been replayed, the file would have been checked once more without that.
            if reason.is_none() {
                self.note_failure(module, inputs)?;
            }
            self.fail(module, reason, messages);
            return Ok(None);
        }
        self.summary.warnings += messages.iter().filter(|message| message["severity"] == "warning").count();
        let hash = |extension: &&str| {
            let path = new.join(file_name(extension));
            at(std::fs::read(&path), &path).map(|content| hash_of_bytes(&content))
        };
        let parts = extensions.iter().map(hash).collect::<Result<Vec<u64>, _>>()?;
        let outputs = Outputs { parts, ilean: hash(&"ilean")?, c: hash(&"c")? };
        let file = source.path.strip_prefix(&self.plan.package(module).folder).unwrap_or(&source.path);
        let log: Vec<Value> = messages.iter().filter_map(|message| to_log_entry(message, file)).collect();
        self.place_files(module, inputs, &outputs, &log)?;
        self.forget_fault(module, inputs.hash);
        let _ = std::fs::remove_dir_all(&new);
        self.summary.built += 1;
        self.finish(module, inputs.interface(outputs.parts.clone()))?;
        self.say_progress();
        Ok(Some((outputs, log)))
    }

    /// Moves the files of a module from its new folder to where Lake wants them, and writes the record.
    fn place_files(&self, module: usize, inputs: &Inputs, outputs: &Outputs, log: &[Value]) -> Result<(), String> {
        let new = self.new_folder(module)?;
        // As long as there is no record, the module isn't finished.
        let record = self.plan.compiled_path(module, "trace");
        if record.exists() {
            at(std::fs::remove_file(&record), &record)?;
        }
        let place = |extension: &str, hash: u64, path: PathBuf| -> Result<(), String> {
            create_parent(&path)?;
            at(std::fs::rename(new.join(file_name(extension)), &path), &path)?;
            write_hash(&path, hash)
        };
        for (hash, part) in outputs.parts.iter().zip(PARTS) {
            place(part, *hash, self.plan.compiled_path(module, part))?;
        }
        place("ilean", outputs.ilean, self.plan.compiled_path(module, "ilean"))?;
        place("c", outputs.c, self.plan.code_path(module))?;
        let unfinished = new.join(file_name("trace"));
        at(std::fs::write(&unfinished, Record::to_json(inputs, outputs, log).to_string()), &unfinished)?;
        at(std::fs::rename(&unfinished, &record), &record)
    }

    /// A module was built again, or replaced by one from the store.
    fn forget_fault(&mut self, module: usize, inputs: u64) {
        let name = self.name(module).to_string();
        if self.plan.faulty.has(&name, inputs) {
            Arc::make_mut(&mut self.plan).faulty.forget(&name, inputs);
        }
    }

    fn start_empty_worker(&self) -> Result<Worker, String> {
        let settings = &self.request.settings;
        let mut command = Command::new(settings.worker(&self.request.root, &|line| (self.say)(line))?);
        self.set_environment(&mut command, self.request.settings.jobs.count());
        let mut worker = Worker::start(command)?;
        worker.use_cores(self.cores.clone());
        let kind = Kind { is_module: true, options: "{}".into(), arguments: Vec::new() };
        let setup = self.setup(&kind, None, json!({}));
        worker.ask(&json!({"command": "load", "setup": setup, "isModule": true, "files": []}), LOAD_LIMIT)?;
        Ok(worker)
    }

    /// Looks at all finished files of the project, whoever has built them.
    fn look_for_axioms(&mut self) -> Result<(), String> {
        let mut files = Vec::new();
        for &module in &self.finished {
            let record = self.plan.record(module, None, &self.cache);
            let record = record.ok_or_else(|| format!("{} has no record", self.name(module)))?;
            files.push(CompiledFile { module, parts: record.outputs.parts.clone() });
        }
        let is_package = |module: &usize| !self.plan.is_own(*module);
        let file =
            |module: usize| Some(CompiledFile { module, parts: self.interfaces[module].as_ref()?.parts.clone() });
        let packages: Vec<CompiledFile> = (0..self.plan.modules.len()).filter(is_package).filter_map(file).collect();

        let mut findings = std::mem::take(&mut self.findings);
        let result = self.find_axioms(&mut findings, &files, &packages);
        self.findings = findings;
        result?;
        let found: Option<Vec<InFile>> = files.iter().map(|file| self.findings.get(&file.parts)).collect();
        let found = found.ok_or("there are files without findings")?;
        let explained = axioms_in(found.iter().map(|found| &found.own));
        for (CompiledFile { module, .. }, found) in files.into_iter().zip(found) {
            let reason = refusal(&found.settled(&explained), &self.request.settings.axioms);
            let record = self.plan.record(module, None, &self.cache);
            let unnamed = || record.and_then(|record| record.sorry.reason()).map(String::from);
            let reasons: Vec<String> =
                reason.or_else(unnamed).into_iter().chain(self.plan.kernel_skip(module)).collect();
            if !reasons.is_empty() {
                let file = self.plan.modules[module].source.path.clone();
                self.summary.unproved.push((file, reasons.join("; ")));
            }
        }
        Ok(())
    }

    fn find_axioms(
        &mut self,
        findings: &mut KnownFindings,
        files: &[CompiledFile],
        packages: &[CompiledFile],
    ) -> Result<(), String> {
        let open_packages = findings.unknown_packages(packages);
        if open_packages.is_empty() {
            self.set_packages(findings, packages)?;
            if findings.unknown(files).is_empty() {
                return Ok(());
            }
        }
        let shared = self.store.as_ref().map(Store::findings);
        if self.request.settings.store == StoreMode::On
            && let Some(shared) = &shared
        {
            let shared = KnownFindings::read_shared(shared.clone());
            findings.add_known(&[], &open_packages, &shared);
        }
        let new_packages = findings.unknown_packages(packages);
        self.ask_for_axioms(findings, &new_packages, true)?;
        self.set_packages(findings, packages)?;
        if self.request.settings.store == StoreMode::On
            && let Some(shared) = &shared
        {
            findings.add_known(&findings.unknown(files), &[], &KnownFindings::read_shared(shared.clone()));
        }
        let new_files = findings.unknown(files);
        self.ask_for_axioms(findings, &new_files, false)?;
        findings.write();
        if let Some(shared) = shared.filter(|_| !new_files.is_empty() || !new_packages.is_empty()) {
            // Read again, because looking for them takes long.
            let mut shared = KnownFindings::read_shared(shared);
            findings.copy_to(&mut shared, &new_files, &new_packages);
            shared.write_shared();
        }
        Ok(())
    }

    /// Says which files of packages count, and reads those as a whole for which what Lean has written down isn't enough.
    fn set_packages(&self, findings: &mut KnownFindings, packages: &[CompiledFile]) -> Result<(), String> {
        findings.set_packages(packages);
        let opened = self.plan.opened_packages();
        let writes_axioms = self.plan.workspace.writes_axioms();
        let mut worker = None;
        let mut ask = |request: &Value| {
            let worker = match &mut worker {
                Some(worker) => worker,
                none => none.insert(self.start_empty_worker()?),
            };
            let answer = worker.ask(request, LOAD_LIMIT)?;
            found_in(&answer.value, 1)?.pop().ok_or_else(|| "no answer about a package".to_string())
        };
        let mut add_all = || {
            for file in packages {
                let is_whole = opened.contains(&file.module) || findings.is_incomplete(file);
                if is_whole || !writes_axioms && findings.has_foreign() {
                    findings.add_whole(file, !is_whole, &mut ask, || self.data_of(file.module))?;
                }
            }
            Ok(())
        };
        let result = add_all();
        if let Some(worker) = worker {
            worker.stop();
        }
        result
    }

    /// The parts with data of a compiled file.
    fn data_of(&self, module: usize) -> Result<Vec<PathBuf>, String> {
        let record = self.plan.record(module, None, &self.cache);
        let found = record.and_then(|record| self.plan.locate(module, None, &record, &self.cache));
        let found = found.ok_or_else(|| format!("{} has no compiled files", self.name(module)))?;
        Ok(found.into_iter().take(3).collect())
    }

    fn ask_for_axioms(
        &mut self,
        findings: &mut KnownFindings,
        open: &[CompiledFile],
        in_packages: bool,
    ) -> Result<(), String> {
        if open.is_empty() {
            return Ok(());
        }
        // Any worker can do this.
        let mut kept = self.kept_worker.take();
        let mut started = if kept.is_none() { Some(self.start_empty_worker()?) } else { None };
        let worker = kept.as_mut().map(|kept| &mut kept.worker).or(started.as_mut()).ok_or("there is no worker")?;
        for open in open.chunks(if in_packages { PACKAGE_FILES_AT_ONCE } else { SAMPLE }) {
            let mut paths = Vec::new();
            for CompiledFile { module, .. } in open {
                paths.push(self.data_of(*module)?);
            }
            let request = if in_packages {
                request_for_packages(&paths, self.plan.workspace.writes_axioms(), self.cores.now().max(1))
            } else {
                request_for(&paths, findings, self.cores.now().max(1))
            };
            let found = found_in(&worker.ask(&request, LOAD_LIMIT)?.value, open.len())?;
            for (file, found) in open.iter().zip(found) {
                if in_packages { findings.add_package(file, found) } else { findings.add(file, found) }
            }
        }
        if let Some(worker) = started {
            let usage = worker.stop();
            self.summary.processor_time += usage.processor_time;
            self.summary.peak_private_bytes = self.summary.peak_private_bytes.max(usage.peak_private_bytes);
        }
        *self.kept_worker = kept;
        Ok(())
    }

    /// Checks files with one `lean` process for each, as Lake does it.
    fn check_with_lean(&mut self) -> Result<(), String> {
        let modules = std::mem::take(&mut self.for_lean);
        if modules.is_empty() {
            return Ok(());
        }
        let packages: Vec<usize> = (0..self.plan.modules.len()).filter(|&m| !self.plan.is_own(m)).collect();
        let artifacts = self.artifacts(&packages);
        let jobs = self.request.settings.jobs.count();
        let processes = Processes::new(self.cores.clone());
        self.claim_share();
        let most = usize::try_from(self.memory_limit(0) / MEMORY_OF_LEAN).unwrap_or(jobs).clamp(1, jobs);
        let at_once = most.min(modules.len());
        // The others see how much this build is going to need.
        self.memory_limit(at_once as u64 * MEMORY_OF_LEAN);
        let results = in_parallel(&modules, at_once, |&module| self.run_lean(module, &artifacts, &processes));
        for (module, result) in modules.into_iter().zip(results) {
            let (is_accepted, mut messages, usage) = result?;
            self.summary.checked_by_lean += 1;
            self.summary.processor_time += usage.processor_time;
            self.summary.peak_private_bytes = self.summary.peak_private_bytes.max(usage.peak_private_bytes);
            self.write_log(&json!({"step": "lean", "module": self.name(module), "ok": is_accepted}))?;
            let Some(is_accepted) = is_accepted else {
                self.fail(module, Some(CHANGED.into()), Vec::new());
                continue;
            };
            if is_accepted {
                let was_seen = self.with_unwritten_sorry.contains(&module);
                let is_argument = |argument: &String| argument.contains("warn.sorry");
                let can_be_silent =
                    self.plan.can_hide_sorry(module) || self.request.settings.arguments.iter().any(is_argument);
                messages.extend(Sorry::missing_message(&messages, was_seen, can_be_silent));
            }
            let inputs = self.inputs(module)?;
            let name = self.name(module).to_string();
            let milliseconds = self.notes.get(&name).map_or(0, |note| note.milliseconds);
            // `lean` doesn't say which other files it has read. So the store doesn't get the file, and if this one or an import
            // could have read some, the next build checks it again: the note is for no inputs then.
            let could_read = |&m: &usize| self.plan.is_own(m) && self.plan.modules[m].source.hides_something;
            let is_known = !self.plan.closure(module).iter().any(could_read);
            let hash = if is_known { inputs.hash } else { 0 };
            let note = Note {
                inputs: hash,
                made_by: FORMAT,
                checked_by: "lean".into(),
                arguments: self.request.settings.arguments.clone(),
                milliseconds,
                ..Note::default()
            };
            if self.take_files(module, &inputs, is_accepted, messages)?.is_some() {
                self.notes.insert(name, note);
            }
        }
        Ok(())
    }

    fn run_lean(
        &self,
        module: usize,
        artifacts: &Value,
        processes: &Processes,
    ) -> Result<(Option<bool>, Vec<Value>, Usage), String> {
        let kind = self.kind(module);
        let new = self.new_folder(module)?;
        let setup = new.join("M.setup.json");
        at(std::fs::write(&setup, self.setup(&kind, Some(module), artifacts.clone()).to_string()), &setup)?;
        let output_path = new.join("M.messages");
        let output = at(File::create(&output_path), &output_path)?;
        let mut command = Command::new(self.plan.workspace.system_root.join("bin/lean"));
        command
            .args(&self.request.settings.arguments)
            .args(&kind.arguments)
            .arg(&self.plan.modules[module].source.path);
        for (flag, extension) in [("-o", "olean"), ("-i", "ilean"), ("-c", "c")] {
            command.arg(flag).arg(new.join(format!("M.{extension}")));
        }
        command.arg("--setup").arg(&setup).arg("--json").stdin(Stdio::null()).stdout(output);
        self.set_environment(&mut command, 1);
        let source = &self.plan.modules[module].source;
        let is_the_same = || stamp(&source.path) == Some(source.stamp);
        let was_the_same = is_the_same();
        let mut process = processes.start(|| {
            let process = command.spawn().map_err(|problem| format!("can't start lean: {problem}"))?;
            Ok((process.id(), process))
        })?;
        let result = wait_with_usage(&mut process);
        processes.end(process.id());
        let (status, usage) = result.map_err(|problem| problem.to_string())?;
        let text = at(std::fs::read(&output_path), &output_path)?;
        let text = String::from_utf8_lossy(&text);
        // `lean` reads the file itself.
        if !was_the_same || !is_the_same() {
            return Ok((None, Vec::new(), usage));
        }
        let messages = text.lines().filter_map(|line| serde_json::from_str(line).ok()).collect();
        Ok((Some(status.success()), messages, usage))
    }
}

fn open_store(request: &BuildRequest) -> Option<Store> {
    let settings = &request.settings;
    let folder = settings.store_folder.as_ref().filter(|_| settings.store != StoreMode::Off)?;
    let has_proofs = request.recordings == Recorded::Proofs;
    let version = |worker: String| {
        let everything = json!([worker, settings.arguments, has_proofs]);
        (worker, everything)
    };
    let current = settings.worker_version();
    let earlier = settings.earlier_workers.accepted_by(&current).iter().cloned().map(version).collect();
    Some(Store::new(folder, version(current.clone()), earlier, settings.store_size))
}

fn create_parent(path: &Path) -> Result<(), String> {
    let folder = path.parent().unwrap_or(path);
    at(std::fs::create_dir_all(folder), folder)
}

/// Lake reads the hash of a file from here.
fn write_hash(path: &Path, hash: u64) -> Result<(), String> {
    let beside = hash_path(path);
    at(std::fs::write(&beside, format!("{hash:016x}")), &beside)
}

fn are_current(files: &[(PathBuf, u64)]) -> bool {
    files.iter().all(|(path, hash)| std::fs::read(path).is_ok_and(|bytes| string_hash(&bytes) == *hash))
}

/// A message as Lake keeps it.
fn to_log_entry(message: &Value, file: &Path) -> Option<Value> {
    if message["isSilent"] == true {
        return None;
    }
    let level = match message["severity"].as_str()? {
        "information" => "info",
        other => other,
    };
    let text = message["data"].as_str()?.trim();
    let caption = message["caption"].as_str().unwrap_or_default().trim();
    let caption = if caption.is_empty() { String::new() } else { format!("{caption}:\n") };
    let (line, column) = (&message["pos"]["line"], &message["pos"]["column"]);
    Some(json!({"level": level, "message": format!("{}:{line}:{column}: {caption}{text}", file.display())}))
}
