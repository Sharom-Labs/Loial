//! Checks the same files in different ways, and writes down what each way cost.
//!
//! Every file is checked against compiled imports that a standard build has written before, so that all ways start
//! from the same input and can run in any order.

use crate::header::Import;
use crate::module_graph::{ModuleGraph, ModuleIndex, relative_module_path};
use crate::plan::{Group, plan_same_imports, plan_shared_superset, visible_with};
use crate::recordings::{Fingerprint, Kind, Recording, RecordingFile};
use crate::setup::{merge_setups, read_setup};
use crate::usage::wait_with_usage;
use crate::visibility::Visibility;
use crate::worker::{Answer, Worker};
use serde_json::{Value, json};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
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
    pub threads: u64,
    pub time_limit: Duration,
    /// How many modules a shared set of imports may load beyond what a file needs.
    pub extra_modules: usize,
    pub modules: Vec<String>,
    pub output: PathBuf,
}

impl Configuration {
    pub fn read(path: &Path) -> Result<Configuration, String> {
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
            threads: number("threads")?,
            time_limit: Duration::from_secs(number("time_limit_seconds")?),
            extra_modules: number("extra_modules")? as usize,
            modules: list("modules")?,
            output: directory.join(text("output")?),
            directory,
        })
    }
}

/// What a worker says about its work, copied into the results: how it made the state for the file, and how many blocks
/// it replayed, couldn't replay, and searched.
const WORKER_DETAILS: [&str; 7] = [
    "addedModules",
    "hasLeanOrder",
    "resolveMilliseconds",
    "buildMilliseconds",
    "replayed",
    "failedReplays",
    "searched",
];

/// How the files of a run are checked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Method {
    /// One `lean` process per file, as Lake starts it.
    Standard,
    /// One `lean` process per file, which starts from the saved state after the imports.
    SavedHeader,
    /// One worker process per file. Shows what the worker itself costs, and what recordings alone save.
    WorkerPerFile,
    /// A worker checks all files that have the same import lines.
    SameImports,
    /// A worker loads what several files need, and checks each file against all of it.
    SharedSuperset,
    /// The worker builds a state with exactly the file's own imports, from modules that it has read before.
    ExactImports,
    /// As before, but the worker keeps such states, and adds what is missing to the one that fits best.
    KeptStates,
}

impl Method {
    pub const NAMES: [(&'static str, Method); 7] = [
        ("standard", Method::Standard),
        ("saved-header", Method::SavedHeader),
        ("worker-per-file", Method::WorkerPerFile),
        ("same-imports", Method::SameImports),
        ("shared-superset", Method::SharedSuperset),
        ("exact-imports", Method::ExactImports),
        ("kept-states", Method::KeptStates),
    ];

    pub fn from_name(name: &str) -> Option<Method> {
        Method::NAMES.iter().find(|(known, _)| *known == name).map(|(_, method)| *method)
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Recordings {
    #[default]
    Off,
    /// Search everything, and write down what was found.
    Record,
    /// Use what was written down, and search only where that fails.
    Replay,
}

pub struct Experiment<'configuration> {
    configuration: &'configuration Configuration,
    graph: ModuleGraph,
    recordings: Recordings,
    /// Where this run puts everything that it writes.
    output: PathBuf,
    results: std::fs::File,
}

impl Experiment<'_> {
    /// Checks all files in the given way. Writes a line of JSON for each step to `results.jsonl` in the run's folder.
    pub fn run(
        configuration: &Configuration,
        name: &str,
        method: Method,
        recordings: Recordings,
    ) -> Result<(), String> {
        if recordings != Recordings::Off && matches!(method, Method::Standard | Method::SavedHeader) {
            return Err("only a worker can record or replay".into());
        }
        let graph = ModuleGraph::read(&configuration.source_roots, &configuration.modules)?;
        let files: Vec<ModuleIndex> = configuration.modules.iter().filter_map(|module| graph.find(module)).collect();
        let output = configuration.output.join(name);
        create(std::fs::create_dir_all(&configuration.output), &configuration.output)?;
        // A name stands for one run: results of two runs in one folder couldn't be told apart.
        create(std::fs::create_dir(&output), &output)?;
        let results_path = output.join("results.jsonl");
        let results = create(std::fs::File::create(&results_path), &results_path)?;
        let mut experiment = Experiment { configuration, graph, recordings, output, results };
        let rounds = match method {
            Method::Standard => {
                for file in files {
                    experiment.check_standard(file, None)?;
                }
                return Ok(());
            }
            // One worker for everything. It reads each module when a file needs it for the first time.
            Method::KeptStates | Method::ExactImports => {
                let mut files = files;
                files.sort_unstable();
                let first = files.first().ok_or("there are no files to check")?;
                let header = experiment.graph.modules[*first].header.clone();
                vec![vec![Group { header, files }]]
            }
            Method::SharedSuperset => plan_shared_superset(&experiment.graph, &files, configuration.extra_modules),
            Method::SavedHeader | Method::WorkerPerFile | Method::SameImports => {
                plan_same_imports(&experiment.graph, &files)
            }
        };
        for group in rounds.into_iter().flatten() {
            match method {
                Method::SavedHeader => experiment.check_from_saved_header(&group)?,
                Method::WorkerPerFile => {
                    for file in group.files {
                        let alone = Group { header: group.header.clone(), files: vec![file] };
                        experiment.check_with_worker(&alone, method)?;
                    }
                }
                _ => experiment.check_with_worker(&group, method)?,
            }
        }
        Ok(())
    }

    fn write_result(&mut self, result: &Value) -> Result<(), String> {
        writeln!(self.results, "{result}").map_err(|problem| format!("can't write a result: {problem}"))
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

    fn command(&self, program: &Path) -> Command {
        let configuration = self.configuration;
        let mut command = Command::new(program);
        command.current_dir(&configuration.directory);
        command.env("LEAN_PATH", &configuration.lean_path);
        command.env("LEAN_NUM_THREADS", configuration.threads.to_string());
        if let Some(system_root) = configuration.lean.parent().and_then(Path::parent) {
            command.env("LEAN_SYSROOT", system_root);
        }
        command.args(&configuration.arguments);
        command
    }

    /// Runs `lean` and writes what it cost, as a result of the given kind.
    fn run_lean(&mut self, step: &str, file: ModuleIndex, mut command: Command) -> Result<bool, String> {
        let messages_path = self.output_path(file, "messages")?;
        let messages = create(std::fs::File::create(&messages_path), &messages_path)?;
        let start = Instant::now();
        let mut process = command
            .stdin(Stdio::null())
            .stdout(messages)
            .spawn()
            .map_err(|problem| format!("can't start {}: {problem}", self.configuration.lean.display()))?;
        let (status, usage) = wait_with_usage(&mut process).map_err(|problem| problem.to_string())?;
        let result = json!({
            "step": step,
            "module": self.name(file),
            "ok": status.success(),
            "elapsed_ms": milliseconds(start.elapsed()),
            "processor_ms": milliseconds(usage.processor_time),
            "resident_bytes": usage.peak_resident_bytes,
            "private_bytes": usage.peak_private_bytes,
        });
        self.write_result(&result)?;
        Ok(status.success())
    }

    /// Runs `lean` with the arguments that Lake gives it, and with `saved_header` if there is one.
    fn check_standard(&mut self, file: ModuleIndex, saved_header: Option<&Path>) -> Result<bool, String> {
        let (setup, _) = self.write_setup(file)?;
        let mut command = self.command(&self.configuration.lean);
        command.arg(&self.graph.modules[file].source);
        for (flag, extension) in [("-o", "olean"), ("-i", "ilean"), ("-c", "c")] {
            command.arg(flag).arg(self.output_path(file, extension)?);
        }
        command.arg("--setup").arg(setup).arg("--json");
        if let Some(saved) = saved_header {
            command.arg("--incr-load").arg(saved);
        }
        self.run_lean("check", file, command)
    }

    /// Lean uses a saved state only for a header with the same text, so the group is split by that first.
    fn check_from_saved_header(&mut self, group: &Group) -> Result<(), String> {
        let mut texts: Vec<(String, Vec<ModuleIndex>)> = Vec::new();
        for &file in &group.files {
            let text = &self.graph.modules[file].header_text;
            match texts.iter_mut().find(|(known, _)| known == text) {
                Some((_, files)) => files.push(file),
                None => texts.push((text.clone(), vec![file])),
            }
        }
        for (text, files) in texts {
            let first = files[0];
            let (setup, _) = self.write_setup(first)?;
            let header = self.output_path(first, "header.lean")?;
            write_file(&header, text.as_bytes())?;
            let saved = self.output_path(first, "header.saved")?;
            let mut command = self.command(&self.configuration.lean);
            command.arg(&header).arg("--setup").arg(setup).arg("--json").arg("--incr-header-save").arg(&saved);
            let is_saved = self.run_lean("load", first, command)?;
            for file in files {
                self.check_standard(file, is_saved.then_some(&*saved))?;
            }
            // These files are large, and nothing reads them anymore. A failed run may not have written them.
            let _ = std::fs::remove_file(&saved);
            let _ = std::fs::remove_file(saved.with_extension("saved.deps"));
        }
        Ok(())
    }

    /// Checks a group in one worker. A file that the worker can't check, or not reliably, is checked by `lean`.
    fn check_with_worker(&mut self, group: &Group, method: Method) -> Result<(), String> {
        let setups = group.files.iter().map(|&file| self.write_setup(file)).collect::<Result<Vec<_>, _>>()?;
        let mut worker = match self.start_worker(group, &setups) {
            Ok(worker) => Some(worker),
            Err(reason) => {
                self.write_result(&json!({"step": "load", "module": self.name(group.files[0]), "problem": reason}))?;
                None
            }
        };
        for (&file, (setup, _)) in group.files.iter().zip(&setups) {
            let problem = match &mut worker {
                None => Some("no worker".to_string()),
                Some(running) => match self.check_in_worker(running, file, setup, method) {
                    Ok(problem) => problem,
                    Err(problem) => {
                        // Its state is unknown now. The rest of the group is checked by `lean`.
                        self.stop_worker(worker.take(), group)?;
                        Some(problem)
                    }
                },
            };
            if let Some(problem) = problem {
                self.write_result(&json!({"step": "fallback", "module": self.name(file), "problem": problem}))?;
                self.check_standard(file, None)?;
            }
        }
        self.stop_worker(worker, group)
    }

    fn stop_worker(&mut self, worker: Option<Worker>, group: &Group) -> Result<(), String> {
        let Some(worker) = worker else { return Ok(()) };
        let usage = worker.stop();
        self.write_result(&json!({
            "step": "worker",
            "module": self.name(group.files[0]),
            "processor_ms": milliseconds(usage.processor_time),
            "resident_bytes": usage.peak_resident_bytes,
            "private_bytes": usage.peak_private_bytes,
        }))
    }

    fn start_worker(&mut self, group: &Group, setups: &[(PathBuf, Value)]) -> Result<Worker, String> {
        let setups: Vec<Value> = setups.iter().map(|(_, setup)| setup.clone()).collect();
        let merged = self.output_path(group.files[0], "group.setup.json")?;
        write_file(&merged, merge_setups(&setups)?.to_string().as_bytes())?;
        let start = Instant::now();
        let mut worker = Worker::start(self.command(&self.configuration.worker))?;
        let request = json!({
            "command": "load",
            "setup": merged,
            "isModule": group.header.is_module,
            "imports": group.header.imports.iter().map(import_to_json).collect::<Vec<_>>(),
        });
        let answer = worker.ask(&request, self.configuration.time_limit);
        let problem = match &answer {
            Ok(answer) => answer.value["error"].as_str().map(String::from),
            Err(problem) => Some(problem.clone()),
        };
        let (None, Ok(answer)) = (&problem, answer) else {
            self.stop_worker(Some(worker), group)?;
            return Err(problem.unwrap_or_default());
        };
        self.write_result(&json!({
            "step": "load",
            "module": self.name(group.files[0]),
            "ok": true,
            "elapsed_ms": milliseconds(start.elapsed()),
            "processor_ms": milliseconds(answer.processor_time),
        }))?;
        Ok(worker)
    }

    /// Returns why the result can't be used, if it can't. An error means that the worker can't be used anymore.
    fn check_in_worker(
        &mut self,
        worker: &mut Worker,
        file: ModuleIndex,
        setup: &Path,
        method: Method,
    ) -> Result<Option<String>, String> {
        let recording_path = self.recording_path(file);
        let known = match self.recordings {
            Recordings::Replay => RecordingFile::read(&recording_path)?.recordings,
            _ => Vec::new(),
        };
        let request = json!({
            "command": "check",
            "source": self.graph.modules[file].source,
            "setup": setup,
            "olean": self.output_path(file, "olean")?,
            "ilean": self.output_path(file, "ilean")?,
            "c": self.output_path(file, "c")?,
            "exactImports": matches!(method, Method::ExactImports | Method::KeptStates),
            "keepState": method == Method::KeptStates,
            "reportUses": method == Method::SharedSuperset,
            "record": self.recordings != Recordings::Off,
            "recordings": known.iter().map(recording_to_json).collect::<Vec<_>>(),
        });
        let answer = worker.ask(&request, self.configuration.time_limit)?;
        if let Some(problem) = answer.value["error"].as_str() {
            return Err(problem.into());
        }
        let mut problem = (answer.value["ok"] != true).then(|| "the file has errors".to_string());
        if method == Method::SharedSuperset && problem.is_none() {
            problem = self.find_foreign_use(file, &answer.value["uses"])?;
        }
        self.write_result(&self.check_result(file, &answer, problem.is_none()))?;
        write_file(&self.output_path(file, "messages")?, joined_lines(&answer.messages).as_bytes())?;
        if self.recordings != Recordings::Off && problem.is_none() {
            let recordings = recordings_from_answer(&answer.value["recordings"], known)?;
            let lean_version = answer.value["leanVersion"].as_str().unwrap_or("unknown").to_string();
            let written = RecordingFile { lean_version, recordings }.write(&recording_path);
            create(written, &recording_path)?;
        }
        Ok(problem)
    }

    /// Runs of one experiment share their recordings: one run writes them, and others use them.
    fn recording_path(&self, file: ModuleIndex) -> PathBuf {
        self.configuration.output.join(".loial").join(relative_module_path(self.name(file), "cbor"))
    }

    fn check_result(&self, file: ModuleIndex, answer: &Answer, ok: bool) -> Value {
        let mut result = json!({
            "step": "check",
            "module": self.name(file),
            "ok": ok,
            "elapsed_ms": milliseconds(answer.elapsed),
            "processor_ms": milliseconds(answer.processor_time),
        });
        for detail in WORKER_DETAILS {
            if !answer.value[detail].is_null() {
                result[detail] = answer.value[detail].clone();
            }
        }
        result
    }

    /// Looks for something that the file used but doesn't import.
    fn find_foreign_use(&self, file: ModuleIndex, uses: &Value) -> Result<Option<String>, String> {
        let visible = visible_with(&self.graph, &self.graph.modules[file].header);
        for used in uses.as_array().ok_or("the worker didn't say what the file used")? {
            let module = used["module"].as_str().ok_or("a used module has no name")?;
            let sight = self.graph.find(module).map(|index| visible[index]).unwrap_or_default();
            if !allows(sight, used["exported"] == true, used["meta"] == true) {
                return Ok(Some(format!("uses {module} without importing it")));
            }
        }
        Ok(None)
    }
}

fn allows(sight: Visibility, in_statement: bool, in_running_code: bool) -> bool {
    if in_running_code { sight.code } else { sight.data && (sight.exported || !in_statement) }
}

/// The field names are those of `Lean.Import`.
fn import_to_json(import: &Import) -> Value {
    json!({
        "module": import.module,
        "isExported": import.is_exported,
        "isMeta": import.is_meta,
        "importAll": import.import_all,
    })
}

fn recording_to_json(recording: &Recording) -> Value {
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
fn recordings_from_answer(answer: &Value, known: Vec<Recording>) -> Result<Vec<Recording>, String> {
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

fn joined_lines(lines: &[String]) -> String {
    lines.iter().map(|line| format!("{line}\n")).collect()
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

    /// Says that every file used `Extra`. Ends when it is asked to check `Broken`.
    const FAKE_WORKER: &str = r#"#!/bin/sh
while read -r request; do
  case $request in
    *'"command":"load"'*) printf '\036loial {}\n' ;;
    *Broken.lean*) exit 1 ;;
    *)
      echo compiled > "$(printf '%s' "$request" | sed 's/.*"olean":"\([^"]*\)".*/\1/')"
      echo '{"severity":"warning"}'
      printf '\036loial {"ok":true,"uses":[{"module":"Extra","exported":false,"meta":false}],"leanVersion":"4","searched":1,"recordings":['
      case $request in
        *'"recordings":[]'*) printf '{"declaration":"d","goal":"%032d","tactic":"%032d","remaining":"%032d","kind":"proof","text":"p","microseconds":5}' 1 2 3 ;;
        *) printf 0 ;;
      esac
      printf ']}\n' ;;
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
            "lean_path": "", "arguments": [], "libraries": ["tactics.so"], "threads": 1, "time_limit_seconds": 20,
            "extra_modules": 10, "modules": modules, "output": "output",
        });
        std::fs::write(root.join("experiment.json"), settings.to_string()).unwrap();
        let configuration = Configuration::read(&root.join("experiment.json")).unwrap();
        Project { tree, configuration }
    }

    /// The steps of a run, such as `check First`. Failed ones have a `!`.
    fn steps(project: &Project, name: &str, method: Method, recordings: Recordings) -> Vec<String> {
        Experiment::run(&project.configuration, name, method, recordings).unwrap();
        let results = std::fs::read_to_string(project.configuration.output.join(name).join("results.jsonl")).unwrap();
        let show = |line: &str| {
            let result: Value = serde_json::from_str(line).unwrap();
            let mark = if result["ok"] == false { "!" } else { "" };
            format!("{} {}{mark}", result["step"].as_str().unwrap(), result["module"].as_str().unwrap())
        };
        results.lines().map(show).collect()
    }

    #[test]
    fn standard_checks_every_file_and_adds_the_libraries() {
        let project = project();
        let expected = ["check First", "check Second", "check Without", "check Broken"];
        assert_eq!(steps(&project, "one", Method::Standard, Recordings::Off), expected);
        let setup = read_setup(&project.tree.root().join("output/one/First.setup.json")).unwrap();
        assert_eq!(setup["dynlibs"], json!(["tactics.so"]));
        // A name can't be used twice.
        assert!(Experiment::run(&project.configuration, "one", Method::Standard, Recordings::Off).is_err());
    }

    #[test]
    fn saved_headers_are_shared_and_removed() {
        let project = project();
        let steps = steps(&project, "saved", Method::SavedHeader, Recordings::Off);
        let expected = "load First, check First, check Second, load Without, check Without, check Broken";
        assert_eq!(steps.join(", "), expected);
        assert!(!project.tree.root().join("output/saved/First.header.saved").exists());
        assert!(!project.tree.root().join("output/saved/First.header.saved.deps").exists());
    }

    #[test]
    fn a_lost_worker_leaves_its_file_to_lean() {
        let project = project();
        let steps = steps(&project, "same", Method::SameImports, Recordings::Off);
        let expected = "load First, check First, check Second, worker First, \
                        load Without, check Without, worker Without, fallback Broken, check Broken";
        assert_eq!(steps.join(", "), expected);
    }

    #[test]
    fn kept_states_need_only_one_worker() {
        let project = project();
        let steps = steps(&project, "kept", Method::KeptStates, Recordings::Off);
        let expected = "load First, check First, check Second, check Without, \
                        worker First, fallback Broken, check Broken";
        assert_eq!(steps.join(", "), expected);
    }

    #[test]
    fn a_foreign_use_leads_to_a_standard_check() {
        let project = project();
        let steps = steps(&project, "shared", Method::SharedSuperset, Recordings::Off);
        // All files share one worker here. `Without` uses `Extra` but doesn't import it.
        let expected = "load First, check First, check Second, check Without!, fallback Without, check Without, \
                        worker First, fallback Broken, check Broken";
        assert_eq!(steps.join(", "), expected);
    }

    #[test]
    fn recordings_are_written_and_replayed() {
        let project = project();
        steps(&project, "record", Method::SameImports, Recordings::Record);
        let path = project.configuration.output.join(".loial/First.cbor");
        let recorded = RecordingFile::read(&path).unwrap();
        assert_eq!(recorded.recordings[0].text, "p");
        // `Broken` has no recordings, because the worker never finished it.
        let without_broken = Configuration { modules: vec!["First".into(), "Second".into()], ..project.configuration };
        Experiment::run(&without_broken, "replay", Method::SameImports, Recordings::Replay).unwrap();
        assert_eq!(RecordingFile::read(&path).unwrap(), recorded);
    }

    #[test]
    fn the_report_compares_runs() {
        let project = project();
        steps(&project, "standard", Method::Standard, Recordings::Off);
        steps(&project, "shared", Method::SharedSuperset, Recordings::Off);
        let text = report(&project.configuration.output, "standard", &["shared".into()]).unwrap();
        assert!(text.contains("shared"), "{text}");
        // The fake worker writes no `.ilean` files for the two files that it checks completely.
        assert!(text.contains(".olean: 4 equal"), "{text}");
        assert!(text.contains(".ilean: 2 equal, 2 different or missing (First, Second)"), "{text}");
    }
}
