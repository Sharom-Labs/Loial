//! `loial check`: answers for the files of one project folder while they are being edited.
//!
//! An answer is about the sources as they were when the check began. Nothing is taken from memory unless its source and
//! everything that it sees have the same content as at that time.

use crate::inputs::{Input, Inputs, Made, mentions};
use crate::lake::source_hash;
use crate::module_graph::relative_module_path;
use crate::project::{Cache, Compiled, Project, Stamp, module_name, stamp};
use crate::settings::Settings;
use crate::setup::read_setup;
use crate::usage::Usage;
use crate::worker::{Event, Worker};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

/// How long a worker may take after a request to stop, before it is ended.
const STOP_LIMIT: Duration = Duration::from_secs(3);
/// How long loading imports may take. It has no commands that a time limit could count for.
const LOAD_LIMIT: Duration = Duration::from_secs(300);
/// How often a running check looks whether it is still wanted.
const LOOK_INTERVAL: Duration = Duration::from_millis(50);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Passed,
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
    /// Imported files that were compiled before something changed in what they import. They don't name it.
    pub assumed: Vec<String>,
    pub importers_checked: u64,
    pub importers_failed: Vec<String>,
    /// Files that import this one but don't name what has changed. They weren't checked.
    pub importers_open: u64,
    /// Something changed that has effects without being named, such as a `simp` lemma or an instance.
    pub silent_changes: Vec<String>,
}

impl Report {
    fn new(file: &Path) -> Report {
        Report {
            file: file.into(),
            verdict: Verdict::Incomplete,
            reason: None,
            messages: Vec::new(),
            declarations: 0,
            reused: 0,
            anew: 0,
            own_milliseconds: 0,
            milliseconds: 0,
            changed: Vec::new(),
            added: Vec::new(),
            removed: Vec::new(),
            assumed: Vec::new(),
            importers_checked: 0,
            importers_failed: Vec::new(),
            importers_open: 0,
            silent_changes: Vec::new(),
        }
    }
}

pub struct CheckRequest {
    pub files: Vec<PathBuf>,
    /// For each command of a file.
    pub limit: Duration,
    /// Reuse no proofs.
    pub fresh: bool,
    /// Go on with the files that import the given ones.
    pub dependents: bool,
    pub settings: Settings,
    /// When the user started the command, in milliseconds since 1970.
    pub started: u64,
}

/// The one who asked.
pub trait Asker {
    /// Says what is going on. This isn't part of the answer.
    fn say(&mut self, line: &str);
    /// A reason to stop, for example because the same file was asked for again.
    fn stop_reason(&mut self) -> Option<String>;
}

struct Running {
    worker: Worker,
    /// Everything that is fixed when a worker starts.
    key: String,
}

pub struct Service {
    root: PathBuf,
    /// For files that the worker writes.
    scratch: PathBuf,
    cache: Cache,
    running: Option<Running>,
    /// What the running worker has in memory. It ends with the worker.
    made: BTreeMap<String, Made>,
    /// The folder of the Lean version that a `lean-toolchain` file names.
    system_root: Option<(String, PathBuf)>,
    /// What Lake says about files, for one configuration of the project.
    setups: (Vec<Option<Stamp>>, HashMap<String, Value>),
}

/// Why a file has no result.
enum Problem {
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

/// One request while it is worked on.
struct Check<'a> {
    project: Project,
    request: &'a CheckRequest,
    asker: &'a mut dyn Asker,
    report: &'a mut Report,
}

impl Service {
    pub fn new(root: &Path, scratch: &Path) -> Service {
        Service {
            root: root.into(),
            scratch: scratch.into(),
            cache: Cache::default(),
            running: None,
            made: BTreeMap::new(),
            system_root: None,
            setups: Default::default(),
        }
    }

    pub fn worker_usage(&self) -> Option<Usage> {
        self.running.as_ref().map(|running| running.worker.usage())
    }

    pub fn stop_worker(&mut self) {
        self.made.clear();
        if let Some(running) = self.running.take() {
            running.worker.stop();
        }
    }

    /// Answers for each file of the request.
    pub fn check(&mut self, request: &CheckRequest, asker: &mut dyn Asker) -> Vec<Report> {
        let mut reports = Vec::new();
        let mut started = request.started;
        for file in &request.files {
            let mut report = Report::new(file);
            report.verdict = match self.check_file(file, request, asker, &mut report) {
                Ok(()) => Verdict::Passed,
                Err(Problem::Failed(reason)) => {
                    report.reason = reason;
                    Verdict::Failed
                }
                Err(Problem::Stopped(reason)) => {
                    report.reason = Some(reason);
                    Verdict::Incomplete
                }
            };
            let now = milliseconds_since_1970();
            report.milliseconds = now.saturating_sub(started);
            started = now;
            reports.push(report);
        }
        let used = self.worker_usage().unwrap_or_default().private_bytes / 1_000_000;
        if used > request.settings.megabytes {
            // The states of a worker stay in its memory until it ends.
            self.stop_worker();
            asker.say(&format!("the worker had {used} MB, so the next check starts a new one"));
        }
        reports
    }

    fn check_file(
        &mut self,
        file: &Path,
        request: &CheckRequest,
        asker: &mut dyn Asker,
        report: &mut Report,
    ) -> Result<(), Problem> {
        let mut trees = vec![self.root.clone()];
        trees.extend(request.settings.compiled.iter().cloned());
        let project = Project::read(&self.root, &trees, &mut self.cache)?;
        let path = file.strip_prefix(&self.root).map_err(|_| "it isn't in this project".to_string())?;
        let target = module_name(path);
        if !project.sources.contains_key(&target) {
            // This says why.
            self.cache.source(file)?;
            return Err(Problem::Stopped("it isn't one of the project's files".into()));
        }
        let mut check = Check { project, request, asker, report };
        if let Some(reason) = check.project.missing_import(&target) {
            return Err(Problem::Failed(Some(reason)));
        }
        self.start_worker(&mut check, &target)?;
        let mut seen: HashSet<String> = check.project.closure(&target).into_iter().map(String::from).collect();
        let result = self.check_target(&mut check, &target, &mut seen);
        // A file that was changed meanwhile isn't rejected either: the errors are about a text that is gone.
        let changed = check.project.changed_since(&seen, &mut self.cache);
        if !changed.is_empty() {
            return Err(Problem::Stopped(format!("changed during the check: {}", changed.join(", "))));
        }
        result
    }

    fn check_target(&mut self, check: &mut Check, target: &str, seen: &mut HashSet<String>) -> Result<(), Problem> {
        let inputs = self.inputs_of(check, target)?;
        check.report.assumed = inputs.assumed().into_iter().map(String::from).collect();
        let made = self.check_module(check, target, &inputs, true)?;
        let answer = &made.answer;
        check.report.declarations = answer["declarations"].as_u64().unwrap_or(0);
        if made.baseline.is_some() {
            check.report.changed = texts_in(&answer["changed"]);
            check.report.added = texts_in(&answer["added"]);
            check.report.removed = texts_in(&answer["removed"]);
        }
        if let Some(reason) = refusal(answer) {
            return Err(Problem::Failed(Some(reason)));
        }
        if check.request.dependents {
            self.check_dependents(check, target, inputs, made, seen)?;
        }
        Ok(())
    }

    /// Versions of all modules that `target` sees. What has no compiled file for its source is checked first.
    fn inputs_of(&mut self, check: &mut Check, target: &str) -> Result<Inputs, Problem> {
        let mut inputs = Inputs::default();
        let closure: HashSet<String> = check.project.closure(target).into_iter().map(String::from).collect();
        for module in check.project.order.clone() {
            if module == target || !closure.contains(&module) {
                continue;
            }
            let input = match inputs.find(&check.project, &module, &self.made, &mut self.cache) {
                Some(input) => input,
                None => {
                    let made = self.check_module(check, &module, &inputs, false).map_err(|problem| match problem {
                        Problem::Failed(reason) => {
                            let reason = reason.map_or(String::new(), |reason| format!(": {reason}"));
                            Problem::Failed(Some(format!("its import {module} has errors{reason}")))
                        }
                        stopped => stopped,
                    })?;
                    if let Some(reason) = refusal(&made.answer) {
                        return Err(Problem::Failed(Some(format!("its import {module} has {reason}"))));
                    }
                    Input::Made(made)
                }
            };
            inputs.0.insert(module, input);
        }
        Ok(inputs)
    }

    /// Checks the files that import `target`, directly or not, and name something that has changed. The others only
    /// count, unless a build of them fits.
    fn check_dependents(
        &mut self,
        check: &mut Check,
        target: &str,
        mut inputs: Inputs,
        made: Made,
        seen: &mut HashSet<String>,
    ) -> Result<(), Problem> {
        let importers = check.project.importers(target);
        if importers.is_empty() {
            return Ok(());
        }
        let needed = check.project.closure_of(importers.iter().map(String::as_str));
        let needed: HashSet<String> = needed.into_iter().map(String::from).collect();
        let mut silent_changes = made.silent_changes.clone();
        let mut names = if made.same_interface { BTreeSet::new() } else { made.changed.clone() };
        inputs.0.insert(target.into(), Input::Made(made));
        let mut failed: HashSet<String> = HashSet::new();
        for module in check.project.order.clone() {
            if !needed.contains(&module) || inputs.0.contains_key(&module) {
                continue;
            }
            // Checking a file again for each importer wouldn't tell more.
            let import = check.project.imports(&module).find(|import| failed.contains(*import)).map(String::from);
            if let Some(import) = import {
                check.report.importers_failed.push(format!("{module} (its import {import} has errors)"));
                failed.insert(module);
                continue;
            }
            let found = inputs.find(&check.project, &module, &self.made, &mut self.cache);
            if !importers.contains(&module) {
                inputs.0.extend(found.map(|input| (module, input)));
                continue;
            }
            if let Some(input) = found {
                match &input {
                    Input::Compiled { is_assumed, .. } => check.report.importers_open += u64::from(*is_assumed),
                    Input::Made(made) => {
                        if let Some(reason) = refusal(&made.answer) {
                            check.report.importers_failed.push(format!("{module} ({reason})"));
                        }
                    }
                }
                inputs.0.insert(module, input);
                continue;
            }
            let path = &check.project.sources[&module].path;
            let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
            if !mentions(&text, names.iter()) {
                check.report.importers_open += 1;
                continue;
            }
            check.report.importers_checked += 1;
            seen.extend(check.project.closure(&module).into_iter().map(String::from));
            let own_inputs = self.inputs_of(check, &module);
            let result = own_inputs.and_then(|inputs| self.check_module(check, &module, &inputs, false));
            match result {
                Ok(made) => {
                    if let Some(reason) = refusal(&made.answer) {
                        check.report.importers_failed.push(format!("{module} ({reason})"));
                    }
                    silent_changes.extend(made.silent_changes.iter().cloned());
                    names.extend(made.changed.iter().cloned());
                    inputs.0.insert(module, Input::Made(made));
                }
                Err(Problem::Failed(reason)) => {
                    let reason = reason.map_or(String::new(), |reason| format!(" ({reason})"));
                    check.report.importers_failed.push(format!("{module}{reason}"));
                    failed.insert(module);
                }
                Err(stopped) => return Err(stopped),
            }
        }
        silent_changes.sort_unstable();
        silent_changes.dedup();
        check.report.silent_changes = silent_changes;
        let failed = &check.report.importers_failed;
        if failed.is_empty() {
            return Ok(());
        }
        Err(Problem::Failed(Some(format!(
            "it has no errors itself, but files that import it do: {}",
            failed.join(", ")
        ))))
    }

    /// Checks one module, or takes the result for the same content.
    fn check_module(
        &mut self,
        check: &mut Check,
        module: &str,
        inputs: &Inputs,
        is_target: bool,
    ) -> Result<Made, Problem> {
        let source = check.project.sources[module].clone();
        let keys = inputs.keys_of_imports(&check.project, module);
        if let Some(made) = self.made.get(module)
            && made.source == source.hash
            && made.inputs == keys
            && !check.request.fresh
        {
            return Ok(made.clone());
        }
        if !is_target {
            check.asker.say(&format!("checking {module}, too"));
        }
        let text = std::fs::read_to_string(&source.path).map_err(|problem| problem.to_string())?;
        if source_hash(&text) != source.hash {
            return Err(Problem::Stopped("the file was changed during the check".into()));
        }
        let compiled = check.project.compiled(module, &mut self.cache).into_iter().next();
        // With other options, the same text could mean something else.
        let same_options = compiled
            .as_ref()
            .filter(|compiled| is_configured_alike(&self.root, &compiled.tree, &compiled.record(module)));
        let compiled_text = same_options.and_then(|compiled| text_of(compiled, &text, &source.path));
        // What has changed in other files is known only from the versions that they were compared with.
        let is_comparable = compiled.as_ref().is_some_and(|compiled| {
            source.header.imports.iter().all(|import| match inputs.0.get(&import.module) {
                None => true,
                Some(Input::Compiled { trace, .. }) => compiled.trace.saw(&import.module, trace),
                Some(Input::Made(made)) => {
                    made.baseline.as_ref().is_none_or(|trace| compiled.trace.saw(&import.module, trace))
                }
            })
        });
        let compiled_source = compiled.as_ref().map(|compiled| {
            let (parts, code) = compiled.paths(module);
            json!({"key": compiled.key(), "parts": parts, "irParts": code})
        });
        let interface = self.scratch.join("interface.olean");
        let setup = self.setup(check, module)?;
        let quick = json!({
            "command": "quick",
            "name": module,
            "file": source.path,
            "text": text,
            "package": setup["package"],
            "sources": inputs.to_json(),
            "compiled": compiled_source,
            "compiledText": compiled_text.filter(|_| is_comparable),
            "changed": inputs.changed_names(),
            "fresh": check.request.fresh,
            "limitMilliseconds": check.request.limit.as_millis() as u64,
            "interface": interface,
        });
        let mut answer = self.exchange(check, module, &quick, is_target)?;
        if answer["refused"].is_string() {
            // Another file has left something in the process that this one could notice.
            self.stop_worker();
            self.start_worker(check, module)?;
            answer = self.exchange(check, module, &quick, is_target)?;
        }
        if let Some(reason) = answer["refused"].as_str() {
            return Err(Problem::Stopped(reason.into()));
        }
        if let Some(problem) = answer["problem"].as_str() {
            return Err(Problem::Failed(Some(problem.into())));
        }
        if answer["stopped"] == true {
            let limit = check.request.limit.as_secs();
            let reason = check.report.reason.take().unwrap_or_else(|| "a command has no result".into());
            return Err(Problem::Stopped(format!("{reason} within {limit} s (--limit SECONDS allows more)")));
        }
        if answer["ok"] != true {
            return Err(Problem::Failed(None));
        }
        let same_interface = compiled.as_ref().is_some_and(|compiled| {
            let parts = compiled.paths(module).0;
            let (Some(first), Ok(now)) = (parts.first(), std::fs::read(&interface)) else { return false };
            std::fs::read(first).is_ok_and(|before| before == now)
        });
        let mut changed = BTreeSet::new();
        for field in ["changed", "removed", "added", "affected"] {
            changed.extend(texts_in(&answer[field]));
        }
        let made = Made {
            source: source.hash,
            inputs: keys,
            key: answer["key"].as_str().ok_or_else(|| "the answer has no key".to_string())?.into(),
            baseline: compiled.map(|compiled| compiled.trace),
            same_interface,
            changed,
            silent_changes: texts_in(&answer["extensions"]),
            answer,
        };
        self.made.insert(module.into(), made.clone());
        Ok(made)
    }

    /// Sends a request to the worker, passes on what it says about each command, and returns its answer. A worker that
    /// is lost or doesn't stop is ended, so that no late answer can be taken for one to a later request.
    fn exchange(&mut self, check: &mut Check, module: &str, quick: &Value, is_target: bool) -> Result<Value, Problem> {
        let mut running = self.running.take().ok_or_else(|| "there is no worker".to_string())?;
        match self.wait_for_answer(&mut running.worker, check, module, quick, is_target) {
            Ok(result) => {
                self.running = Some(running);
                result.map_err(Problem::Stopped)
            }
            Err(problem) => {
                self.made.clear();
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
        module: &str,
        quick: &Value,
        is_target: bool,
    ) -> Result<Result<Value, String>, String> {
        worker.send(quick)?;
        let own = HashSet::from([module.to_string()]);
        let path = check.project.sources[module].path.clone();
        let path = path.strip_prefix(&self.root).unwrap_or(&path);
        let mut last_sign = Instant::now();
        let mut allowed = LOAD_LIMIT + check.request.limit;
        let mut stopping: Option<(Instant, String)> = None;
        let mut last_look = Instant::now();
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
                    last_sign = Instant::now();
                    allowed = check.request.limit + STOP_LIMIT;
                    if stopping.is_none() {
                        note(&command, path, is_target, check.report);
                    }
                }
                Some(Event::Printed(_) | Event::Ready) | None => {}
            }
            if let Some((since, reason)) = &stopping {
                if since.elapsed() > STOP_LIMIT {
                    return Err(reason.clone());
                }
                continue;
            }
            if last_look.elapsed() < LOOK_INTERVAL {
                continue;
            }
            last_look = Instant::now();
            let mut reason = check.asker.stop_reason();
            if reason.is_none() && !check.project.changed_since(&own, &mut self.cache).is_empty() {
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

    /// Makes sure that a worker runs that fits the file's options, the packages, and the number of cores.
    fn start_worker(&mut self, check: &mut Check, module: &str) -> Result<(), Problem> {
        let settings = &check.request.settings;
        let read = |name: &str| std::fs::read_to_string(self.root.join(name)).unwrap_or_default();
        let (toolchain, manifest) = (read("lean-toolchain"), read("lake-manifest.json"));
        let mut setup = self.setup(check, module)?;
        setup["name"] = "_loial".into();
        setup["package"] = Value::Null;
        let is_module = check.project.sources[module].header.is_module;
        let jobs = settings.jobs.count();
        let packages = package_folders(&self.root, &manifest);
        let stamps: Vec<_> = packages.iter().chain([&settings.worker]).map(|path| stamp(path)).collect();
        let arguments = &settings.arguments;
        let key = json!([toolchain, manifest, setup, is_module, jobs, arguments, format!("{stamps:?}")]).to_string();
        if self.running.as_ref().is_some_and(|running| running.key == key) {
            return Ok(());
        }
        self.stop_worker();
        check.asker.say(&format!("starting a worker for up to {jobs} cores"));
        let system_root = self.find_system_root(&toolchain)?;
        let mut command = match settings.run_with.split_first() {
            Some((program, arguments)) => {
                let mut command = Command::new(program);
                command.args(arguments).arg(&settings.worker);
                command
            }
            None => Command::new(&settings.worker),
        };
        let lean_path = std::env::join_paths(&packages).map_err(|problem| problem.to_string())?;
        command.current_dir(&self.root).args(arguments).env("LEAN_PATH", lean_path);
        command.env("LEAN_SYSROOT", &system_root).env("LEAN_NUM_THREADS", jobs.to_string());
        let mut worker = Worker::start(command)?;
        let load = json!({"command": "load", "setup": setup, "isModule": is_module, "files": []});
        let answer = worker.ask(&load, LOAD_LIMIT)?;
        let expected = output_of(Command::new(system_root.join("bin/lean")).arg("--short-version"))?;
        let version = answer.value["leanVersion"].as_str().unwrap_or("unknown");
        if version != expected {
            let text = format!("the worker was built for Lean {version}, but the project uses {expected}");
            return Err(Problem::Stopped(text));
        }
        self.running = Some(Running { worker, key });
        Ok(())
    }

    fn find_system_root(&mut self, toolchain: &str) -> Result<PathBuf, String> {
        if let Some((known, path)) = &self.system_root
            && known == toolchain
        {
            return Ok(path.clone());
        }
        let path = PathBuf::from(output_of(Command::new("lean").arg("--print-prefix").current_dir(&self.root))?);
        self.system_root = Some((toolchain.into(), path.clone()));
        Ok(path)
    }

    /// What Lake would tell Lean about a file, without its imports. The project's options are in it.
    fn setup(&mut self, check: &Check, module: &str) -> Result<Value, String> {
        let trees: Vec<PathBuf> =
            std::iter::once(&self.root).chain(&check.request.settings.compiled).map(|tree| tree.join("")).collect();
        let stamps: Vec<_> = PROJECT_FILES.iter().map(|name| stamp(&self.root.join(name))).collect();
        if self.setups.0 != stamps {
            self.setups = (stamps, HashMap::new());
        }
        if let Some(setup) = self.setups.1.get(module) {
            return Ok(setup.clone());
        }
        let known = trees.iter().find_map(|tree| known_setup(&self.root, tree, module));
        let mut setup = match known {
            Some(setup) => setup,
            None => ask_lake(&self.root, &check.project.sources[module].path)?,
        };
        setup["importArts"] = json!({});
        self.setups.1.insert(module.into(), setup.clone());
        Ok(setup)
    }
}

/// Everything that Lake takes a file's options from.
const PROJECT_FILES: [&str; 4] = ["lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain"];

/// What Lake has written for the last build of a file, if the project was configured in the same way then.
fn known_setup(root: &Path, tree: &Path, module: &str) -> Option<Value> {
    let path = tree.join(".lake/build/ir").join(relative_module_path(module, "setup.json"));
    if is_configured_alike(root, tree, &path) { read_setup(&path).ok() } else { None }
}

/// Whether Lake would give files in `tree` the same options as those in `root`, and also did when it wrote `file`.
fn is_configured_alike(root: &Path, tree: &Path, file: &Path) -> bool {
    let changed = |path: &Path| std::fs::metadata(path).and_then(|data| data.modified()).ok();
    let Some(written) = changed(file) else { return false };
    PROJECT_FILES.iter().all(|name| {
        let file = tree.join(name);
        changed(&file).is_none_or(|time| time < written)
            && std::fs::read(&file).ok() == std::fs::read(root.join(name)).ok()
    })
}

/// Lake doesn't build anything for this, since it is told that the file has no imports.
fn ask_lake(root: &Path, file: &Path) -> Result<Value, String> {
    let mut command = Command::new("lake");
    command.args(["--no-build", "setup-file"]).arg(file).arg(r#"{"imports": [], "isModule": true}"#).current_dir(root);
    serde_json::from_str(&output_of(&mut command)?).map_err(|problem| format!("unreadable answer from Lake: {problem}"))
}

fn output_of(command: &mut Command) -> Result<String, String> {
    let program = command.get_program().to_string_lossy().into_owned();
    let output = command.output().map_err(|problem| format!("can't run {program}: {problem}"))?;
    if !output.status.success() {
        return Err(format!("{program}: {}", String::from_utf8_lossy(&output.stderr).trim()));
    }
    Ok(String::from_utf8_lossy(&output.stdout).trim().to_string())
}

/// The text that a module was compiled from: the file as it is now, or as it is in the last commit.
fn text_of(compiled: &Compiled, now: &str, path: &Path) -> Option<String> {
    if source_hash(now) == compiled.trace.source {
        return Some(now.into());
    }
    let name = format!("HEAD:./{}", path.file_name()?.to_str()?);
    let output = Command::new("git").arg("show").arg(name).current_dir(path.parent()?).output().ok()?;
    let text = String::from_utf8(output.stdout).ok()?;
    (source_hash(&text) == compiled.trace.source).then_some(text)
}

/// Where the compiled files of the packages are. The project's own aren't among them: they can be out of date.
fn package_folders(root: &Path, manifest: &str) -> Vec<PathBuf> {
    let manifest: Value = serde_json::from_str(manifest).unwrap_or_default();
    let packages = root.join(manifest["packagesDir"].as_str().unwrap_or(".lake/packages"));
    let folder = |package: &Value| {
        let folder = match package["type"].as_str() {
            Some("path") => root.join(package["dir"].as_str()?),
            _ => packages.join(package["name"].as_str()?),
        };
        Some(folder.join(".lake/build/lib/lean"))
    };
    manifest["packages"].as_array().into_iter().flatten().filter_map(folder).collect()
}

/// Why a file without errors still doesn't count as checked.
fn refusal(answer: &Value) -> Option<String> {
    let entries = |field: &str| answer[field].as_array().cloned().unwrap_or_default();
    let name = |entry: &Value| entry[0].as_str().unwrap_or_default().to_string();
    let is_open = |entry: &Value| texts_in(&entry[1]).iter().any(|axiom| axiom == "sorryAx");
    let open: Vec<String> = entries("axioms").iter().filter(|entry| is_open(entry)).map(name).collect();
    if !open.is_empty() {
        return Some(format!("`sorry` in {}", open.join(", ")));
    }
    let new = entries("newAxioms");
    let new: Vec<String> =
        new.iter().map(|entry| format!("{} ({})", name(entry), texts_in(&entry[1]).join(", "))).collect();
    (!new.is_empty()).then(|| format!("rests on additional axioms: {}", new.join(", ")))
}

fn texts_in(list: &Value) -> Vec<String> {
    list.as_array().into_iter().flatten().filter_map(|name| name.as_str().map(String::from)).collect()
}

fn milliseconds_since_1970() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default().as_millis() as u64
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
