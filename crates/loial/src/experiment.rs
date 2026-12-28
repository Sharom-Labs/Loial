//! Checks the same files with Lean alone and with Loial, and writes down what each way cost.
//!
//! Every file is checked against compiled imports that a standard build has written before, so that all ways start
//! from the same input and can run in any order.

use crate::header::Import;
use crate::jobs::{Jobs, VARIABLE};
use crate::lake::{Trace, source_hash};
use crate::module_graph::{ModuleGraph, ModuleIndex, relative_module_path};
use crate::recordings::{Fingerprint, Kind, Recording, RecordingFile};
use crate::setup::{add_private_parts, merge_setups, read_setup};
use crate::usage::wait_with_usage;
use crate::worker::{Answer, Worker};
use serde_json::{Value, json};
use std::collections::{HashSet, VecDeque};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::time::{Duration, Instant};

/// What an experiment works on, read from a JSON file. Relative paths start at `directory`.
pub struct Configuration {
    /// The `lean` program itself, not a launcher that chooses a version.
    pub lean: PathBuf,
    pub worker: PathBuf,
    /// The project, where Lean runs.
    pub directory: PathBuf,
    pub source_roots: Vec<PathBuf>,
    /// Where the standard build has put its setup files.
    pub setup_root: PathBuf,
    pub lean_path: String,
    /// Options for Lean and for the worker, such as `-DmaxHeartbeats=0`.
    pub arguments: Vec<String>,
    /// Libraries with compiled tactics, loaded in addition to those of the setup files.
    pub libraries: Vec<String>,
    pub jobs: Jobs,
    pub recordings: Recorded,
    pub time_limit: Duration,
    pub modules: Vec<String>,
    pub output: PathBuf,
    /// Lake has just found the project up to date. Files from its artifact cache have records that don't name what
    /// they were made from. Without this promise they count as outdated.
    pub is_up_to_date: bool,
}

impl Configuration {
    /// `jobs` and `recordings` are what the command line says.
    pub fn read(path: &Path, jobs: Option<&str>, recordings: Option<&str>) -> Result<Configuration, String> {
        let settings = read_setup(path)?;
        let text = |key: &str| settings[key].as_str().ok_or_else(|| format!("{}: {key} is missing", path.display()));
        let number = |key: &str| settings[key].as_u64().ok_or_else(|| format!("{}: {key} is missing", path.display()));
        let list = |key: &str| -> Result<Vec<String>, String> {
            let items = settings[key].as_array().ok_or_else(|| format!("{}: {key} is missing", path.display()))?;
            items
                .iter()
                .map(|item| Some(item.as_str()?.to_string()))
                .collect::<Option<_>>()
                .ok_or(format!("{key}: not text"))
        };
        let directory = PathBuf::from(text("directory")?);
        Ok(Configuration {
            lean: directory.join(text("lean")?),
            worker: directory.join(text("worker")?),
            source_roots: list("source_roots")?.iter().map(|root| directory.join(root)).collect(),
            setup_root: directory.join(text("setup_root")?),
            lean_path: text("lean_path")?.into(),
            arguments: list("arguments")?,
            libraries: list("libraries")?,
            jobs: Jobs::choose(jobs, std::env::var(VARIABLE).ok().as_deref(), &settings["jobs"])?,
            recordings: Recorded::choose(recordings.or(settings["recordings"].as_str()))?,
            time_limit: Duration::from_secs(number("time_limit_seconds")?),
            modules: list("modules")?,
            output: directory.join(text("output")?),
            is_up_to_date: settings["is_up_to_date"] == true,
            directory,
        })
    }

    /// A program that runs in the project with its paths and options.
    pub fn command(&self, program: &Path) -> Command {
        let mut command = Command::new(program);
        command.current_dir(&self.directory);
        command.env("LEAN_PATH", &self.lean_path);
        // Beside a worker, `lean` runs alone. Otherwise, as many run as there are cores.
        let threads = if program == self.worker { self.jobs.count() } else { 1 };
        command.env("LEAN_NUM_THREADS", threads.to_string());
        if let Some(system_root) = self.lean.parent().and_then(Path::parent) {
            command.env("LEAN_SYSROOT", system_root);
        }
        command.args(&self.arguments);
        command
    }
}

/// What a worker says about its work, copied into the results: how it made the state for the file, and how many blocks
/// it replayed and searched, and why.
const WORKER_DETAILS: [&str; 14] = [
    "tactics",
    "refused",
    "steps",
    "axioms",
    "addedModules",
    "widenedModules",
    "resolveMilliseconds",
    "buildMilliseconds",
    "extensionProblem",
    "replayed",
    "searched",
    "replayMilliseconds",
    "searchMilliseconds",
    "reasons",
];

/// A file that waits for the worker or is being checked there.
struct Check {
    file: ModuleIndex,
    setup: Value,
    known: Vec<Recording>,
    sent: Instant,
    /// The hash of the source when it was sent.
    source: Option<u64>,
}

/// The files that a worker can check, in groups that it has to take one after the other.
type Groups = Vec<Vec<Check>>;

/// What is written down about a proof. Where the chosen form isn't possible, the worker takes the other one or none.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Recorded {
    /// The finished proofs of whole `by` blocks. Large, and the fastest to replay.
    Proofs,
    /// What single searches found, such as `simp only [a, b]`. Small, but everything else in a block runs again.
    Searches,
}

impl Recorded {
    pub fn choose(name: Option<&str>) -> Result<Recorded, String> {
        match name {
            None | Some("proofs") => Ok(Recorded::Proofs),
            Some("searches") => Ok(Recorded::Searches),
            Some(name) => Err(format!("recordings are \"proofs\" or \"searches\", not {name:?}")),
        }
    }
}

/// How the files of a run are checked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Method {
    /// One `lean` process per file, as Lake starts it.
    Standard,
    /// One worker for all files, several at once. It extends the state that fits best, replays recordings, and records what it searches.
    Loial,
}

impl Method {
    pub fn from_name(name: &str) -> Option<Method> {
        match name {
            "standard" => Some(Method::Standard),
            "loial" => Some(Method::Loial),
            _ => None,
        }
    }
}

pub struct Experiment<'configuration> {
    configuration: &'configuration Configuration,
    graph: ModuleGraph,
    /// Where this run puts everything that it writes.
    output: PathBuf,
    results: Mutex<std::fs::File>,
}

impl Experiment<'_> {
    /// Checks all files in the given way. Writes a line of JSON for each step to `results.jsonl` in the run's folder.
    pub fn run(configuration: &Configuration, name: &str, method: Method) -> Result<(), String> {
        let graph = ModuleGraph::read(&configuration.source_roots, &configuration.modules)?;
        let mut files: Vec<ModuleIndex> =
            configuration.modules.iter().filter_map(|module| graph.find(module)).collect();
        // Imports come first, and files that import much of the same are close to each other.
        files.sort_unstable();
        let output = configuration.output.join(name);
        create(std::fs::create_dir_all(&configuration.output), &configuration.output)?;
        // A name stands for one run: results of two runs in one folder couldn't be told apart.
        create(std::fs::create_dir(&output), &output)?;
        let results_path = output.join("results.jsonl");
        let results = create(std::fs::File::create(&results_path), &results_path)?;
        let experiment = Experiment { configuration, graph, output, results: Mutex::new(results) };
        let start = Instant::now();
        match method {
            Method::Standard => experiment.check_all_standard(files)?,
            Method::Loial => experiment.check_with_worker(&files)?,
        }
        experiment.write_result(&json!({
            "step": "run",
            "jobs": configuration.jobs.count(),
            "elapsed_ms": milliseconds(start.elapsed()),
        }))
    }

    fn write_result(&self, result: &Value) -> Result<(), String> {
        let mut results = self.results.lock().map_err(|_| "another thread has failed")?;
        writeln!(results, "{result}").map_err(|problem| format!("can't write a result: {problem}"))
    }

    fn name(&self, file: ModuleIndex) -> &str {
        &self.graph.modules[file].name
    }

    /// The path of one of a module's files below the folder of this run.
    fn output_path(&self, file: ModuleIndex, extension: &str) -> Result<PathBuf, String> {
        let path = self.output.join(relative_module_path(self.name(file), extension));
        let folder = path.parent().unwrap_or(&self.output);
        create(std::fs::create_dir_all(folder), folder)?;
        Ok(path)
    }

    /// Writes the file's setup for this run, and returns its path and content.
    fn write_setup(&self, file: ModuleIndex) -> Result<(PathBuf, Value), String> {
        let original = self.configuration.setup_root.join(relative_module_path(self.name(file), "setup.json"));
        let mut setup = read_setup(&original)?;
        if let Some(libraries) = setup["dynlibs"].as_array_mut() {
            libraries.extend(self.configuration.libraries.iter().cloned().map(Value::from));
        }
        let path = self.output_path(file, "setup.json")?;
        write_file(&path, setup.to_string().as_bytes())?;
        Ok((path, setup))
    }

    /// Runs `lean` and writes what it cost, as a result of the given kind.
    fn run_lean(&self, step: &str, file: ModuleIndex, mut command: Command) -> Result<bool, String> {
        let messages_path = self.output_path(file, "messages")?;
        let messages = create(std::fs::File::create(&messages_path), &messages_path)?;
        let start = Instant::now();
        let mut process = command
            .stdin(Stdio::null())
            .stdout(messages)
            .spawn()
            .map_err(|problem| format!("can't start {}: {problem}", self.configuration.lean.display()))?;
        let (status, usage) = wait_with_usage(&mut process).map_err(|problem| problem.to_string())?;
        // Code in a file can end the process without an error, before everything is checked.
        let ok = status.success() && self.output_path(file, "olean")?.is_file();
        let result = json!({
            "step": step,
            "module": self.name(file),
            "ok": ok,
            "elapsed_ms": milliseconds(start.elapsed()),
            "processor_ms": milliseconds(usage.processor_time),
            "resident_bytes": usage.peak_resident_bytes,
            "private_bytes": usage.peak_private_bytes,
        });
        self.write_result(&result)?;
        Ok(ok)
    }

    /// As many files side by side as there are cores. Each `lean` has the fewest threads that it can have, but these are
    /// already more than one, so this can be faster than the limit allows.
    fn check_all_standard(&self, files: Vec<ModuleIndex>) -> Result<(), String> {
        let waiting = Mutex::new(VecDeque::from(files));
        let next = || waiting.lock().ok()?.pop_front();
        let work = || std::iter::from_fn(next).try_for_each(|file| self.check_standard(file).map(drop));
        std::thread::scope(|scope| {
            let threads: Vec<_> = (0..self.configuration.jobs.count()).map(|_| scope.spawn(work)).collect();
            threads.into_iter().try_for_each(|thread| thread.join().map_err(|_| "a thread has failed")?)
        })
    }

    /// Runs `lean` with the arguments that Lake gives it.
    fn check_standard(&self, file: ModuleIndex) -> Result<bool, String> {
        if let Some(import) = self.stale_import(file) {
            self.write_stale(file, &import)?;
            return Ok(false);
        }
        let (setup, _) = self.write_setup(file)?;
        let mut command = self.configuration.command(&self.configuration.lean);
        command.arg(&self.graph.modules[file].source);
        for (flag, extension) in [("-o", "olean"), ("-i", "ilean"), ("-c", "c")] {
            command.arg(flag).arg(self.output_path(file, extension)?);
        }
        command.arg("--setup").arg(setup).arg("--json");
        self.run_lean("check", file, command)
    }

    /// Files that a worker had when it failed are checked by `lean`, and a new worker goes on with the others.
    fn check_with_worker(&self, files: &[ModuleIndex]) -> Result<(), String> {
        let mut setups =
            files.iter().map(|&file| Ok(self.write_setup(file)?.1)).collect::<Result<Vec<Value>, String>>()?;
        setups.iter_mut().for_each(add_private_parts);
        let mut refused = Vec::new();
        let mut waiting: VecDeque<Check> = files
            .iter()
            .zip(&setups)
            .map(|(&file, setup)| {
                // Without a readable file, everything is searched.
                let known = RecordingFile::read(&self.recording_path(file)).map(|file| file.recordings);
                Check {
                    file,
                    setup: setup.clone(),
                    known: known.unwrap_or_default(),
                    sent: Instant::now(),
                    source: None,
                }
            })
            .collect();
        let mut stale = Vec::new();
        waiting.retain(|check| {
            let import = self.stale_import(check.file);
            stale.extend(import.as_ref().map(|import| (check.file, import.clone())));
            import.is_none()
        });
        for (file, import) in stale {
            self.write_stale(file, &import)?;
        }
        while let Some(first) = waiting.front() {
            let first = first.file;
            let mut running = Vec::new();
            let problem = match self.start_worker(first, &setups, &mut waiting) {
                Err(problem) => {
                    running.extend(waiting.pop_front());
                    problem
                }
                Ok((mut worker, mut groups)) => {
                    let loading = worker.usage().processor_time;
                    let result = groups.iter_mut().try_for_each(|group| {
                        let mut group_waiting = VecDeque::from(std::mem::take(group));
                        let result = self.prepare_group(&mut worker, &group_waiting).and_then(|()| {
                            self.use_worker(&mut worker, &mut group_waiting, &mut running, &mut refused)
                        });
                        *group = group_waiting.into();
                        result
                    });
                    self.stop_worker(worker, first, loading)?;
                    // The next worker takes what this one has left.
                    for check in groups.into_iter().flatten().rev() {
                        waiting.push_front(check);
                    }
                    match result {
                        Ok(()) => continue,
                        Err(problem) => problem,
                    }
                }
            };
            if running.is_empty() {
                running.extend(waiting.pop_front());
            }
            for check in running {
                let module = self.name(check.file);
                self.write_result(&json!({"step": "fallback", "module": module, "problem": problem}))?;
                self.check_standard(check.file)?;
            }
        }
        self.check_all_standard(refused)
    }

    /// Checks files until none is left. The worker has at most as many files at once as it has threads; their proofs
    /// share these threads. After an error, `running` has the files that it didn't finish.
    fn use_worker(
        &self,
        worker: &mut Worker,
        waiting: &mut VecDeque<Check>,
        running: &mut Vec<Check>,
        refused: &mut Vec<ModuleIndex>,
    ) -> Result<(), String> {
        loop {
            while running.len() < self.configuration.jobs.count()
                && let Some(mut check) = waiting.pop_front()
            {
                check.sent = Instant::now();
                check.source = self.source_hash(check.file);
                let request = self.request(&check)?;
                running.push(check);
                worker.send(&request)?;
            }
            let Some(oldest) = running.iter().map(|check| check.sent).min() else { return Ok(()) };
            let answer = worker.receive(self.configuration.time_limit.saturating_sub(oldest.elapsed()))?;
            if let Some(problem) = answer.error() {
                return Err(problem.into());
            }
            let position = running.iter().position(|check| Some(check.file as u64) == answer.id());
            let check = running.remove(position.ok_or("the worker answered for a file that it doesn't have")?);
            if let Some(reason) = answer.value["refused"].as_str() {
                // It could notice what other files have left in the process. So it gets a process of its own.
                let module = self.name(check.file);
                self.write_result(&json!({"step": "refused", "module": module, "problem": reason}))?;
                refused.push(check.file);
                continue;
            }
            // A file that has to be checked again is the next one.
            if let Some(again) = self.take_answer(check, &answer)? {
                waiting.push_front(again);
            }
        }
    }

    /// `loading` is the part of the worker's processor time that is in another result.
    fn stop_worker(&self, worker: Worker, file: ModuleIndex, loading: Duration) -> Result<(), String> {
        let usage = worker.stop();
        self.write_result(&json!({
            "step": "worker",
            "module": self.name(file),
            "processor_ms": milliseconds(usage.processor_time.saturating_sub(loading)),
            "resident_bytes": usage.peak_resident_bytes,
            "private_bytes": usage.peak_private_bytes,
        }))
    }

    /// Starts a worker, and takes those files out of `waiting` that it can check. `first` is the file that needs it now.
    fn start_worker(
        &self,
        first: ModuleIndex,
        setups: &[Value],
        waiting: &mut VecDeque<Check>,
    ) -> Result<(Worker, Groups), String> {
        let start = Instant::now();
        let mut worker = Worker::start(self.configuration.command(&self.configuration.worker))?;
        worker.limit_threads(self.configuration.jobs.count());
        let header = &self.graph.modules[first].header;
        let request = json!({
            "command": "load",
            "setup": merge_setups(setups)?,
            "isModule": header.is_module,
            "recordsProofs": self.configuration.recordings == Recorded::Proofs,
            "files": waiting.iter().map(|check| self.imports_to_json(check.file)).collect::<Vec<_>>(),
        });
        let answer = match worker.ask(&request, self.configuration.time_limit) {
            Ok(answer) => answer,
            Err(problem) => {
                self.stop_worker(worker, first, Duration::ZERO)?;
                return Err(problem);
            }
        };
        self.write_result(&json!({
            "step": "load",
            "module": self.name(first),
            "ok": true,
            "elapsed_ms": milliseconds(start.elapsed()),
            "processor_ms": milliseconds(worker.usage().processor_time),
        }))?;
        let mut checks: Vec<Option<Check>> = waiting.drain(..).map(Some).collect();
        let processes = answer.value["processes"].as_array();
        let groups = processes.and_then(|processes| processes.first()?.as_array()).cloned().unwrap_or_default();
        let mut take = |number: &Value| checks.get_mut(usize::try_from(number.as_u64()?).ok()?)?.take();
        let groups: Groups =
            groups.iter().map(|group| group.as_array().into_iter().flatten().filter_map(&mut take).collect()).collect();
        waiting.extend(checks.into_iter().flatten());
        if groups.iter().all(Vec::is_empty) {
            self.stop_worker(worker, first, Duration::ZERO)?;
            return Err("the worker takes no file".into());
        }
        Ok((worker, groups))
    }

    /// Lets the worker make states from which many files of a group can start.
    fn prepare_group(&self, worker: &mut Worker, group: &VecDeque<Check>) -> Result<(), String> {
        let Some(first) = group.front() else { return Ok(()) };
        let start = Instant::now();
        let files: Vec<ModuleIndex> = group.iter().map(|check| check.file).collect();
        let files: Vec<Value> = some_of(&files, SAMPLE).map(|file| self.imports_to_json(file)).collect();
        let answer = worker.ask(&json!({"command": "prepare", "files": files}), self.configuration.time_limit)?;
        self.write_result(&json!({
            "step": "prepare",
            "module": self.name(first.file),
            "elapsed_ms": milliseconds(start.elapsed()),
            "files": group.len(),
            "sharedStates": answer.value["sharedStates"],
        }))
    }

    fn source_hash(&self, file: ModuleIndex) -> Option<u64> {
        std::fs::read_to_string(&self.graph.modules[file].source).ok().map(|text| source_hash(&text))
    }

    /// An import of the project itself, direct or not, whose compiled file belongs to another version of its source.
    fn stale_import(&self, file: ModuleIndex) -> Option<String> {
        let mut seen = HashSet::from([file]);
        let mut open = vec![file];
        while let Some(module) = open.pop() {
            for import in &self.graph.modules[module].header.imports {
                if let Some(import) = self.graph.find(&import.module)
                    && seen.insert(import)
                {
                    open.push(import);
                }
            }
        }
        seen.remove(&file);
        let mut stale: Vec<ModuleIndex> = seen.into_iter().filter(|&import| self.is_stale(import)).collect();
        stale.sort_unstable();
        stale.first().map(|&import| self.name(import).to_string())
    }

    /// Whether a compiled file belongs to another version of its source or of its imports. Only Lake's record says that:
    /// times can lie, so a file without a record counts as stale.
    fn is_stale(&self, module: ModuleIndex) -> bool {
        let trace = match self.own_trace(module) {
            None => return false,
            Some(None) => return true,
            Some(Some(trace)) => trace,
        };
        if trace.source.is_none() {
            return !self.configuration.is_up_to_date;
        }
        let is_other = |import: &str| {
            let Some(import) = self.graph.find(import) else { return false };
            self.own_trace(import).is_some_and(|other| !other.is_some_and(|other| trace.saw(self.name(import), &other)))
        };
        self.source_hash(module) != trace.source
            || self.graph.modules[module].header.imports.iter().any(|import| is_other(&import.module))
    }

    /// Lake's record of a module of the project. The outer `None` says that there is nothing to look at: the module
    /// belongs to a package, or it has no compiled file, which Lean says itself.
    fn own_trace(&self, module: ModuleIndex) -> Option<Option<Trace>> {
        let source = &self.graph.modules[module].source;
        source.strip_prefix(&self.configuration.directory).ok().filter(|path| !path.starts_with(".lake"))?;
        let name = self.name(module);
        let compiled = std::env::split_paths(&self.configuration.lean_path)
            .map(|folder| folder.join(relative_module_path(name, "olean")))
            .find(|path| path.is_file())?;
        Some(Trace::read(&compiled.with_extension("trace"), name))
    }

    fn write_stale(&self, file: ModuleIndex, import: &str) -> Result<(), String> {
        let problem = format!("its import {import} has changed since it was compiled");
        self.write_result(&json!({"step": "check", "module": self.name(file), "ok": false, "problem": problem}))
    }

    fn imports_to_json(&self, file: ModuleIndex) -> Value {
        self.graph.modules[file].header.imports.iter().map(import_to_json).collect()
    }

    fn request(&self, check: &Check) -> Result<Value, String> {
        let source = &self.graph.modules[check.file].source;
        let text = std::fs::read_to_string(source).map_err(|problem| format!("{}: {problem}", source.display()))?;
        Ok(json!({
            "command": "check",
            "id": check.file,
            "source": source,
            "text": text,
            "setup": check.setup,
            "olean": self.output_path(check.file, "olean")?,
            "ilean": self.output_path(check.file, "ilean")?,
            "c": self.output_path(check.file, "c")?,
            "recordings": check.known.iter().map(recording_to_json).collect::<Vec<_>>(),
        }))
    }

    /// Writes down what the worker says about a file. Returns the file if it has to be checked again.
    fn take_answer(&self, mut check: Check, answer: &Answer) -> Result<Option<Check>, String> {
        let details = &answer.value;
        if self.source_hash(check.file) != check.source {
            let problem = "the file has changed during the check";
            self.write_result(
                &json!({"step": "check", "module": self.name(check.file), "ok": false, "problem": problem}),
            )?;
            return Ok(None);
        }
        let ok = details["ok"] == true;
        if ok && !self.output_path(check.file, "olean")?.is_file() {
            return Err("the worker has written no compiled file".into());
        }
        if !ok && details["replayed"].as_u64().is_some_and(|count| count > 0) {
            // A replayed proof may be the reason. Without recordings, everything is searched.
            self.write_result(&check_result("failed replay", self.name(check.file), &check, details))?;
            check.known.clear();
            return Ok(Some(check));
        }
        self.write_result(&check_result("check", self.name(check.file), &check, details))?;
        let messages: String = details["messages"].as_array().into_iter().flatten().map(|m| format!("{m}\n")).collect();
        write_file(&self.output_path(check.file, "messages")?, messages.as_bytes())?;
        if ok {
            let path = self.recording_path(check.file);
            let recordings = recordings_from_answer(&details["recordings"], check.known)?;
            let lean_version = details["leanVersion"].as_str().unwrap_or("unknown").to_string();
            create(RecordingFile::new(lean_version, recordings).write(&path), &path)?;
        }
        Ok(None)
    }

    /// Runs of one experiment share their recordings: one run writes them, and others use them.
    fn recording_path(&self, file: ModuleIndex) -> PathBuf {
        self.configuration.output.join(".loial").join(relative_module_path(self.name(file), "cbor"))
    }
}

/// The processor time of a file isn't known: others run beside it. That of all files is in the worker's result.
fn check_result(step: &str, module: &str, check: &Check, details: &Value) -> Value {
    let mut result = json!({
        "step": step,
        "module": module,
        "ok": details["ok"] == true,
        "elapsed_ms": milliseconds(check.sent.elapsed()),
    });
    for detail in WORKER_DETAILS {
        if !details[detail].is_null() {
            result[detail] = details[detail].clone();
        }
    }
    result
}

/// How many files a worker looks at to find out what most of them import.
const SAMPLE: usize = 60;

/// At most `count` items, spread evenly.
fn some_of(files: &[ModuleIndex], count: usize) -> impl Iterator<Item = ModuleIndex> {
    files.iter().copied().step_by(files.len().div_ceil(count).max(1))
}

/// The field names are those of `Lean.Import`.
pub fn import_to_json(import: &Import) -> Value {
    json!({
        "module": import.module,
        "isExported": import.is_exported,
        "isMeta": import.is_meta,
        "importAll": import.import_all,
    })
}

pub fn recording_to_json(recording: &Recording) -> Value {
    json!({
        "declaration": recording.declaration,
        "goal": recording.goal.to_string(),
        "tactic": recording.tactic.to_string(),
        "remaining": recording.remaining.to_string(),
        "kind": recording.kind.name(),
        "text": recording.text,
        "microseconds": recording.search_microseconds,
    })
}

/// The worker names a recording that it has replayed by its number in the request, so that the text isn't sent again.
pub fn recordings_from_answer(answer: &Value, known: Vec<Recording>) -> Result<Vec<Recording>, String> {
    let read = |entry: &Value| -> Option<Recording> {
        if let Some(number) = entry.as_u64() {
            return known.get(usize::try_from(number).ok()?).cloned();
        }
        let fingerprint = |field: &str| entry[field].as_str()?.parse::<Fingerprint>().ok();
        Some(Recording {
            declaration: entry["declaration"].as_str()?.into(),
            goal: fingerprint("goal")?,
            tactic: fingerprint("tactic")?,
            remaining: fingerprint("remaining")?,
            kind: Kind::from_name(entry["kind"].as_str()?)?,
            text: entry["text"].as_str()?.into(),
            search_microseconds: entry["microseconds"].as_u64()?,
        })
    };
    let entries = answer.as_array().ok_or("the worker sent no recordings")?;
    entries.iter().map(read).collect::<Option<_>>().ok_or_else(|| "the worker sent a broken recording".into())
}

fn milliseconds(duration: Duration) -> f64 {
    duration.as_micros() as f64 / 1000.0
}

fn create<T>(result: std::io::Result<T>, path: &Path) -> Result<T, String> {
    result.map_err(|problem| format!("{}: {problem}", path.display()))
}

fn write_file(path: &Path, content: &[u8]) -> Result<(), String> {
    create(std::fs::write(path, content), path)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::report::report;
    use crate::test_support::SourceTree;
    use std::os::unix::fs::PermissionsExt;

    /// Writes its output files and a message, as `lean` does. Refuses a header that was saved for another file.
    const FAKE_LEAN: &str = r#"#!/bin/sh
while [ $# -gt 0 ]; do
  case $1 in
    -o) echo compiled > "$2"; shift ;;
    -i|-c) echo other > "$2"; shift ;;
    --incr-header-save) echo state > "$2"; echo deps > "$2.deps"; shift ;;
    --incr-load) cat "$2" > /dev/null || exit 1; shift ;;
    --setup) shift ;;
  esac
  shift
done
echo '{"severity":"warning"}'
"#;

    /// Ends when it is asked to check `Broken`. Can't replay the recording of `Second`.
    const FAKE_WORKER: &str = r#"#!/bin/sh
exec 3> "$LOIAL_ANSWERS"
answer() { printf '%s\n' "$1" >&3; }
while read -r request; do
  case $request in
    *'"command":"load"'*) answer '{"processes":[[[0,1],[2,3]]]}'; continue ;;
    *'"command":"prepare"'*) answer '{}'; continue ;;
    *'"command":"busy"'*) continue ;;
    *Broken.lean*) exit 1 ;;
  esac
  id=$(printf '%s' "$request" | sed 's/.*"id":\([0-9]*\).*/\1/')
  echo compiled > "$(printf '%s' "$request" | sed 's/.*"olean":"\([^"]*\)".*/\1/')"
  case $request in
    *'"recordings":[]'*)
      prints=$(printf '"goal":"%032d","tactic":"%032d","remaining":"%032d"' 1 2 3)
      recording="{\"declaration\":\"d\",$prints,\"kind\":\"proof\",\"text\":\"p\",\"microseconds\":5}"
      answer "{\"id\":$id,\"ok\":true,\"replayed\":0,\"searched\":1,\"leanVersion\":\"4\",\"recordings\":[$recording]}" ;;
    *Second.lean*) answer "{\"id\":$id,\"ok\":false,\"replayed\":1}" ;;
    *) answer "{\"id\":$id,\"ok\":true,\"replayed\":1,\"leanVersion\":\"4\",\"recordings\":[0]}" ;;
  esac
done
"#;

    struct Project {
        tree: SourceTree,
        configuration: Configuration,
    }

    fn project() -> Project {
        let tree = SourceTree::new(&[
            ("Init", "module\nprelude"),
            ("Extra", "module"),
            ("First", "module\nimport Extra"),
            ("Second", "module\nimport Extra"),
            ("Without", "module"),
            ("Broken", "module"),
        ]);
        let root = tree.root().to_path_buf();
        let modules = ["First", "Second", "Without", "Broken"].map(String::from).to_vec();
        for module in &modules {
            let setup = json!({"name": module, "isModule": true, "options": {}, "plugins": [], "dynlibs": [], "importArts": {}});
            std::fs::write(root.join(format!("{module}.setup.json")), setup.to_string()).unwrap();
        }
        for (name, script) in [("lean", FAKE_LEAN), ("worker", FAKE_WORKER)] {
            std::fs::write(root.join(name), script).unwrap();
            std::fs::set_permissions(root.join(name), std::fs::Permissions::from_mode(0o755)).unwrap();
        }
        let settings = json!({
            "directory": root, "lean": "lean", "worker": "worker", "source_roots": ["."], "setup_root": ".",
            "lean_path": "", "arguments": [], "libraries": ["tactics.so"], "jobs": 1, "time_limit_seconds": 20,
            "modules": modules, "output": "output",
        });
        std::fs::write(root.join("experiment.json"), settings.to_string()).unwrap();
        let configuration = Configuration::read(&root.join("experiment.json"), None, None).unwrap();
        Project { tree, configuration }
    }

    /// The steps of a run, such as `check First`. Failed ones have a `!`.
    fn steps(project: &Project, name: &str, method: Method) -> Vec<String> {
        Experiment::run(&project.configuration, name, method).unwrap();
        let results = std::fs::read_to_string(project.configuration.output.join(name).join("results.jsonl")).unwrap();
        let show = |line: &str| {
            let result: Value = serde_json::from_str(line).unwrap();
            let mark = if result["ok"] == false { "!" } else { "" };
            format!("{} {}{mark}", result["step"].as_str().unwrap(), result["module"].as_str().unwrap())
        };
        results
            .lines()
            .filter(|line| !line.contains(r#""step":"run""#) && !line.contains(r#""step":"prepare""#))
            .map(show)
            .collect()
    }

    #[test]
    fn standard_checks_every_file_and_adds_the_libraries() {
        let project = project();
        // They run side by side, so on a busy machine, any can be the first to end.
        let mut found = steps(&project, "one", Method::Standard);
        found.sort_unstable();
        assert_eq!(found, ["check Broken", "check First", "check Second", "check Without"]);
        let setup = read_setup(&project.tree.root().join("output/one/First.setup.json")).unwrap();
        assert_eq!(setup["dynlibs"], json!(["tactics.so"]));
        // A name can't be used twice.
        assert!(Experiment::run(&project.configuration, "one", Method::Standard).is_err());
    }

    #[test]
    fn the_first_run_records_and_the_next_one_replays() {
        let project = project();
        let first = steps(&project, "first", Method::Loial).join(", ");
        // A lost worker leaves its file to Lean.
        let end = "worker First, fallback Broken, check Broken";
        assert_eq!(first, format!("load First, check First, check Second, check Without, {end}"));
        let path = project.configuration.output.join(".loial/First.cbor");
        let recorded = RecordingFile::read(&path).unwrap();
        assert_eq!(recorded.recordings[0].text, "p");
        let second = steps(&project, "second", Method::Loial).join(", ");
        // Where a replay leads to errors, the file is searched again.
        let middle = "check First, failed replay Second!, check Second, check Without";
        assert_eq!(second, format!("load First, {middle}, {end}"));
        assert_eq!(RecordingFile::read(&path).unwrap(), recorded);
        // A damaged recording is only a missing one.
        std::fs::write(&path, "damaged").unwrap();
        steps(&project, "third", Method::Loial);
        assert_eq!(RecordingFile::read(&path).unwrap(), recorded);
    }

    #[test]
    fn the_report_compares_runs() {
        let project = project();
        steps(&project, "standard", Method::Standard);
        steps(&project, "loial", Method::Loial);
        let (text, is_same) = report(&project.configuration.output, "standard", &["loial".into()]).unwrap();
        assert!(text.contains("| loial | 4 |"), "{text}");
        // `loial facts` hasn't run.
        assert!(text.contains("no facts for Broken, First"), "{text}");
        assert!(!is_same);
    }
}
