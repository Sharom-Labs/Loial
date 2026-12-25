//! `loial check`: answers for the files of one project folder while they are being edited.
//!
//! An answer is about the sources as they were when the check began. Nothing is taken from memory unless its source and
//! everything that it sees have the same content as at that time.

use crate::inputs::{Input, Inputs, Made, mentions};
use crate::lake::source_hash;
use crate::module_graph::relative_module_path;
use crate::project::{Cache, Compiled, Project, module_name, stamp};
use crate::settings::Settings;
use crate::setup::read_setup;
use crate::usage::Usage;
use crate::worker::{Event, Worker};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashSet};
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

impl Verdict {
    pub fn exit_code(self) -> u8 {
        match self {
            Verdict::Passed => 0,
            Verdict::Failed => 1,
            Verdict::Incomplete => 2,
        }
    }

    fn and(self, other: Verdict) -> Verdict {
        match (self, other) {
            (Verdict::Failed, _) | (_, Verdict::Failed) => Verdict::Failed,
            (Verdict::Incomplete, _) | (_, Verdict::Incomplete) => Verdict::Incomplete,
            _ => Verdict::Passed,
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
}

/// Why a file has no result.
enum Problem {
    /// The file is wrong, and what is wrong was said already.
    Failed,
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

    pub fn check(&mut self, request: &CheckRequest, asker: &mut dyn Asker) -> Verdict {
        let mut verdict = Verdict::Passed;
        for file in &request.files {
            let result = match self.check_file(file, request, asker) {
                Ok(()) => Verdict::Passed,
                Err(Problem::Failed) => Verdict::Failed,
                Err(Problem::Stopped(reason)) => {
                    asker.say(&format!("NOT CHECKED: {}: {reason}", file.display()));
                    Verdict::Incomplete
                }
            };
            verdict = verdict.and(result);
        }
        let used = self.worker_usage().unwrap_or_default().private_bytes / 1_000_000;
        if used > request.settings.megabytes {
            // The states of a worker stay in its memory until it ends.
            self.stop_worker();
            asker.say(&format!("the worker had {used} MB, so the next check starts a new one"));
        }
        verdict
    }

    fn check_file(&mut self, file: &Path, request: &CheckRequest, asker: &mut dyn Asker) -> Result<(), Problem> {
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
        let mut check = Check { project, request, asker };
        self.start_worker(&mut check, &target)?;
        let inputs = self.inputs_of(&mut check, &target)?;
        let made = self.check_module(&mut check, &target, &inputs, true)?;
        let mut seen: HashSet<String> = check.project.closure(&target).into_iter().map(String::from).collect();
        let own_result = say_result(&mut check, &target, &inputs, &made);
        let result = if request.dependents && !made.same_interface {
            self.check_dependents(&mut check, &target, made, &mut seen)
        } else {
            Ok(())
        };
        let changed = check.project.changed_since(&seen, &mut self.cache);
        if !changed.is_empty() {
            return Err(Problem::Stopped(format!("changed during the check: {}", changed.join(", "))));
        }
        result.and(own_result)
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
                    let made = self.check_module(check, &module, &inputs, false)?;
                    if let Some(reason) = refusal(&made.answer) {
                        check.asker.say(&format!("{module}: REFUSED: {reason}"));
                        return Err(Problem::Failed);
                    }
                    Input::Made(made)
                }
            };
            inputs.0.insert(module, input);
        }
        Ok(inputs)
    }

    /// Checks the files that name something that has changed. The others are only counted.
    fn check_dependents(
        &mut self,
        check: &mut Check,
        target: &str,
        made: Made,
        seen: &mut HashSet<String>,
    ) -> Result<(), Problem> {
        let mut has_silent_changes = made.has_silent_changes;
        let mut names = made.changed;
        let (mut checked, mut failed, mut open) = (0, 0, 0);
        for module in check.project.order.clone() {
            if module == target || !check.project.closure(&module).contains(target) {
                continue;
            }
            let path = &check.project.sources[&module].path;
            let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
            if !mentions(&text, names.iter()) {
                open += 1;
                continue;
            }
            checked += 1;
            seen.extend(check.project.closure(&module).into_iter().map(String::from));
            let inputs = self.inputs_of(check, &module);
            let result = inputs.and_then(|inputs| self.check_module(check, &module, &inputs, false));
            match result {
                Ok(made) => {
                    if let Some(reason) = refusal(&made.answer) {
                        check.asker.say(&format!("{module}: REFUSED: {reason}"));
                        failed += 1;
                    }
                    has_silent_changes |= made.has_silent_changes;
                    names.extend(made.changed);
                }
                Err(Problem::Failed) => failed += 1,
                Err(stopped) => return Err(stopped),
            }
        }
        if checked > 0 {
            check.asker.say(&format!("files that import it and name a change: {checked} checked, {failed} failed"));
        }
        if open > 0 {
            let silent = if has_silent_changes {
                " `simp` lemmas, instances, notation, or the like have changed, though, which matter without a name."
            } else {
                ""
            };
            check
                .asker
                .say(&format!("still open: {open} more files import it, but name nothing that has changed.{silent}"));
        }
        if failed > 0 { Err(Problem::Failed) } else { Ok(()) }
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
        let compiled_text = compiled.as_ref().and_then(|compiled| text_of(compiled, &text, &source.path));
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
        let answer = self.exchange(check, module, &quick, is_target)?;
        if let Some(problem) = answer["problem"].as_str() {
            check.asker.say(&format!("{module}: FAILED: {problem}"));
            return Err(Problem::Failed);
        }
        if answer["stopped"] == true {
            return Err(Problem::Stopped("a command had no result in time".into()));
        }
        if answer["ok"] != true {
            check.asker.say(&format!("{module}: FAILED, errors: {}", answer["errors"]));
            return Err(Problem::Failed);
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
            has_silent_changes: !texts_in(&answer["extensions"]).is_empty(),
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
                        for line in describe(&command, path, is_target.then_some(check.request.started)) {
                            check.asker.say(&line);
                        }
                    }
                }
                Some(Event::Printed(_)) | None => {}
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
        setup["importArts"] = json!({});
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

    /// The options that Lake gives to a file, from the last build of it, or else of the file that is nearest to it.
    fn setup(&self, check: &Check, module: &str) -> Result<Value, String> {
        let trees: Vec<&PathBuf> = std::iter::once(&self.root).chain(&check.request.settings.compiled).collect();
        let find = |module: &str| {
            let name = relative_module_path(module, "setup.json");
            trees.iter().map(|tree| tree.join(".lake/build/ir").join(&name)).find(|path| path.is_file())
        };
        if let Some(path) = find(module) {
            return read_setup(&path);
        }
        let common = |other: &str| module.split('.').zip(other.split('.')).take_while(|(a, b)| a == b).count();
        let mut others: Vec<&String> = check.project.sources.keys().collect();
        others.sort_by_key(|other| std::cmp::Reverse(common(other)));
        let path = others.into_iter().find_map(|other| find(other));
        read_setup(&path.ok_or("Lake hasn't built any file here yet, so the project's options aren't known")?)
    }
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

fn short_list(names: &[String]) -> String {
    const SHOWN: usize = 8;
    let mut text = names.iter().take(SHOWN).cloned().collect::<Vec<_>>().join(", ");
    if names.len() > SHOWN {
        text.push_str(&format!(", and {} more", names.len() - SHOWN));
    }
    text
}

fn say_result(check: &mut Check, module: &str, inputs: &Inputs, made: &Made) -> Result<(), Problem> {
    let answer = &made.answer;
    let reason = refusal(answer);
    let verdict = reason.as_ref().map_or("passed".to_string(), |reason| format!("REFUSED: {reason}"));
    let reused = texts_in(&answer["reusedProofs"]).len();
    check.asker.say(&format!("{module}: {verdict}. {} declarations, {reused} proofs reused", answer["declarations"]));
    if made.baseline.is_some() {
        for (field, text) in [("changed", "says something else now"), ("added", "new"), ("removed", "gone")] {
            let names = texts_in(&answer[field]);
            if !names.is_empty() {
                check.asker.say(&format!("  {text}: {}", short_list(&names)));
            }
        }
    }
    let assumed: Vec<String> = inputs.assumed().into_iter().map(String::from).collect();
    if !assumed.is_empty() {
        check.asker.say(&format!(
            "  assumed to be right, since they name nothing that has changed: {} imported files: {}",
            assumed.len(),
            short_list(&assumed)
        ));
    }
    if reason.is_some() { Err(Problem::Failed) } else { Ok(()) }
}

/// What to say about one command. Errors are always said, everything else only for commands that were checked now.
/// `started` is given for the file that was asked for, whose times matter.
fn describe(command: &Value, path: &Path, started: Option<u64>) -> Vec<String> {
    let name = command["name"].as_str().unwrap_or("command");
    let is_known = command["unchanged"] == true || command["reused"] == true;
    let own = command["ownMilliseconds"].as_u64().unwrap_or(0);
    if command["stopped"] == true {
        return vec![format!("{}:{}: {name}: no result after {own} ms", path.display(), command["line"])];
    }
    let mut lines = Vec::new();
    for message in command["messages"].as_array().into_iter().flatten() {
        let severity = message["severity"].as_str().unwrap_or("message");
        if severity == "error" || !is_known {
            let place = format!("{}:{}:{}", path.display(), message["line"], message["column"]);
            lines.push(format!("{place}: {severity}: {}", message["text"].as_str().unwrap_or_default().trim_end()));
        }
    }
    if let Some(started) = started
        && !is_known
        && command["name"].is_string()
    {
        let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default().as_millis() as u64;
        let overhead = now.saturating_sub(started).saturating_sub(own);
        let result = if command["errors"] == 0 { "ok" } else { "failed" };
        lines.push(format!("{name}: {result}, {own} ms, after {overhead} ms of preparation"));
    }
    lines
}
