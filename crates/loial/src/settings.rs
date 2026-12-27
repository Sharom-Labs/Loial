//! What a project and a machine set for `loial check`.

use crate::install::{EarlierWorkers, cache_folder, worker_for, worker_version};
use crate::jobs::{Jobs, VARIABLE, all_cores};
use crate::project::{Stamp, stamp};
use crate::setup::read_setup;
use crate::share::half_of_memory;
use crate::store::StoreMode;
use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The project's own file. All of it is optional.
pub const PROJECT_FILE: &str = "loial.json";

/// Names a file with settings for this machine. Otherwise, `.config/loial/settings.json` in the home folder is read.
pub const MACHINE_FILE_VARIABLE: &str = "LOIAL_SETTINGS";

/// What builds do with the store, if it isn't what the settings say: `on`, `write`, or `off`.
pub const STORE_VARIABLE: &str = "LOIAL_STORE";

/// Whether one process serves all worktrees, if it isn't what the settings say: `on` or `off`.
pub const SERVER_VARIABLE: &str = "LOIAL_SERVER";

/// The files of an entry share their blocks with those in the worktrees, so less than this is taken from the disk.
const DEFAULT_STORE_MEGABYTES: u64 = 40_000;

const DEFAULT_MEGABYTES: u64 = 2000;

/// A build keeps several files in memory at once.
const DEFAULT_BUILD_MEGABYTES: u64 = 6000;
pub const DEFAULT_REST_SECONDS: u64 = 180;
/// The process of one folder has a worker that serves nobody else.
pub const DEFAULT_IDLE_MINUTES: u64 = 10;
/// One server for all folders is small once its workers have ended.
const DEFAULT_SERVER_IDLE_MINUTES: u64 = 240;
const DEFAULT_STILL_SECONDS: u64 = 120;

#[derive(Clone, Debug)]
pub struct Settings {
    pub jobs: Jobs,
    /// Options for every file, such as `-DmaxHeartbeats=0`.
    pub arguments: Vec<String>,
    /// Axioms that proofs may rest on, besides the three of Lean's library. A `*` at the end stands for any rest.
    pub axioms: Vec<String>,
    /// Other folders in which Lake has built a version of the project. Only their compiled files are read.
    pub compiled: Vec<PathBuf>,
    /// Otherwise, the worker for the project's version of Lean is built when it is needed.
    pub worker: Option<PathBuf>,
    /// A command that starts the worker, for machines that limit how much runs at once.
    pub run_with: Vec<String>,
    /// The worker is replaced once more memory than this belongs to it alone.
    pub megabytes: u64,
    /// The same for `loial build`.
    pub build_megabytes: u64,
    /// All builds of this user on the machine together share this much, and each has at most `build_megabytes` of it.
    pub all_builds_megabytes: u64,
    /// With a server, everything that Loial runs for this user together keeps to this number, as far as it can.
    pub memory_megabytes: u64,
    /// Where builds see each other.
    pub share_folder: Option<PathBuf>,
    /// A worker that uses no processor time for so long during a build is ended, and `lean` checks its files.
    pub still_seconds: u64,
    /// Workers that nobody has asked for so long forget what only saves time.
    pub rest_seconds: u64,
    /// After so much time without any request, a resident process ends.
    pub idle_minutes: u64,
    /// How many workers of this user may be busy at the same time. Zero means any number.
    pub busy_workers: u64,
    /// Whether one process serves all worktrees of this user, and not one for each of them.
    pub has_server: bool,
    /// With a server, everything that Loial runs for this user together keeps to this number.
    pub cores: usize,
    /// What builds do with the files that all worktrees share.
    pub store: StoreMode,
    pub store_folder: Option<PathBuf>,
    /// Beyond this, the entries that weren't used for longest are removed.
    pub store_megabytes: u64,
    /// No file sets this.
    pub earlier_workers: EarlierWorkers,
}

impl Settings {
    /// `jobs` is what the command line says.
    pub fn read(root: &Path, jobs: Option<&str>) -> Result<Settings, String> {
        let project = read_optional(&root.join(PROJECT_FILE))?;
        let home = std::env::var_os("HOME").map(|home| Path::new(&home).join(".config/loial/settings.json"));
        let machine = match (std::env::var_os(MACHINE_FILE_VARIABLE), home) {
            (Some(path), _) => read_setup(Path::new(&path))?,
            (None, Some(path)) => read_optional(&path)?,
            (None, None) => Value::Null,
        };
        let texts = |settings: &Value, key: &str| -> Result<Vec<String>, String> {
            let Some(items) = settings.get(key) else { return Ok(Vec::new()) };
            let items = items.as_array().and_then(|items| items.iter().map(|i| i.as_str().map(String::from)).collect());
            items.ok_or_else(|| format!("\"{key}\" has to be a list of texts"))
        };
        let number = |settings: &Value, key: &str, default: u64| match settings.get(key) {
            None => Ok(default),
            Some(value) => value.as_u64().ok_or_else(|| format!("\"{key}\" has to be a number")),
        };
        let store = std::env::var(STORE_VARIABLE).ok().filter(|name| !name.is_empty());
        let store = StoreMode::from_name(store.as_deref().or(machine["store"].as_str()).unwrap_or("on"))?;
        let server = std::env::var(SERVER_VARIABLE).ok().filter(|name| !name.is_empty());
        let has_server = match server.as_deref().or(machine["server"].as_str()).unwrap_or("off") {
            "on" => true,
            "off" => false,
            other => return Err(format!("the server can be on or off, but not {other:?}")),
        };
        // A project whose files are to be checked in its own folder stays one, whatever the variable says.
        let only_writes = texts(&machine, "store_only_write")?;
        let is_this = |folder: &String| Path::new(folder).canonicalize().is_ok_and(|folder| folder == root);
        let only_writes = store == StoreMode::On && only_writes.iter().any(is_this);
        let all_builds_megabytes =
            number(&machine, "all_builds_megabytes", half_of_memory().unwrap_or(2 * DEFAULT_BUILD_MEGABYTES))?;
        Ok(Settings {
            store: if only_writes { StoreMode::Write } else { store },
            store_folder: (machine["store_folder"].as_str().map(PathBuf::from))
                .or_else(|| Some(cache_folder().ok()?.join("store"))),
            store_megabytes: number(&machine, "store_megabytes", DEFAULT_STORE_MEGABYTES)?,
            earlier_workers: EarlierWorkers::decided(),
            jobs: Jobs::choose(jobs, std::env::var(VARIABLE).ok().as_deref(), &project["jobs"])?,
            arguments: texts(&project, "arguments")?,
            axioms: texts(&project, "axioms")?,
            compiled: texts(&machine, "compiled")?.into_iter().map(PathBuf::from).collect(),
            worker: machine["worker"].as_str().map(PathBuf::from),
            run_with: texts(&machine, "run_with")?,
            megabytes: number(&machine, "megabytes", number(&project, "megabytes", DEFAULT_MEGABYTES)?)?,
            build_megabytes: number(
                &machine,
                "build_megabytes",
                number(&project, "build_megabytes", DEFAULT_BUILD_MEGABYTES)?,
            )?,
            all_builds_megabytes,
            memory_megabytes: number(&machine, "memory_megabytes", all_builds_megabytes)?,
            share_folder: (machine["share_folder"].as_str().map(PathBuf::from))
                .or_else(|| Some(cache_folder().ok()?.join("builds"))),
            still_seconds: number(&machine, "still_seconds", DEFAULT_STILL_SECONDS)?,
            rest_seconds: number(&machine, "rest_seconds", DEFAULT_REST_SECONDS)?,
            idle_minutes: number(
                &machine,
                "idle_minutes",
                if has_server { DEFAULT_SERVER_IDLE_MINUTES } else { DEFAULT_IDLE_MINUTES },
            )?
            .max(1),
            has_server,
            cores: match machine.get("cores") {
                None => all_cores().saturating_sub(1).max(1),
                Some(value) => (value.as_u64().filter(|cores| *cores > 0))
                    .ok_or_else(|| format!("\"cores\" is {value}, but it has to be a number of cores, at least 1"))?
                    as usize,
            },
            busy_workers: number(&machine, "busy_workers", 0)?,
        })
    }

    pub fn worker(&self, root: &Path, say: &dyn Fn(&str)) -> Result<PathBuf, String> {
        self.worker.clone().map_or_else(|| worker_for(root, say), Ok)
    }

    /// Which worker makes the compiled files. A chosen one can change without a change of Loial.
    pub fn worker_version(&self) -> String {
        self.worker.as_ref().map_or_else(worker_version, |path| format!("{path:?} {:?}", stamp(path)))
    }

    /// A command that is started as this machine wants it.
    pub fn command(&self, program: &Path) -> Command {
        let Some((first, arguments)) = self.run_with.split_first() else { return Command::new(program) };
        let mut command = Command::new(first);
        command.args(arguments).arg(program);
        command
    }
}

/// The settings of the machine for something that runs for hours, so that a change of the file counts.
pub struct Watched {
    root: PathBuf,
    path: Option<PathBuf>,
    stamp: Option<Stamp>,
}

impl Watched {
    pub fn new(root: &Path) -> Watched {
        let path = machine_file();
        Watched { root: root.into(), stamp: path.as_deref().and_then(stamp), path }
    }

    /// The settings, if the file has changed since the last call. With a mistake in it, the earlier ones go on to count.
    pub fn changed(&mut self) -> Option<Settings> {
        let now = self.path.as_deref().and_then(stamp);
        if now == self.stamp {
            return None;
        }
        self.stamp = now;
        Settings::read(&self.root, None).ok()
    }
}

/// Where the settings of the machine are, whether or not there is a file.
fn machine_file() -> Option<PathBuf> {
    std::env::var_os(MACHINE_FILE_VARIABLE).map(PathBuf::from).or_else(|| {
        let home = std::env::var_os("HOME")?;
        Some(Path::new(&home).join(".config/loial/settings.json"))
    })
}

fn read_optional(path: &Path) -> Result<Value, String> {
    if path.exists() { read_setup(path) } else { Ok(Value::Null) }
}

/// The folder of the project that a file belongs to.
pub fn project_root(file: &Path) -> Result<PathBuf, String> {
    let is_root = |folder: &&Path| ["lakefile.toml", "lakefile.lean"].iter().any(|name| folder.join(name).is_file());
    let root = file.ancestors().skip(1).find(is_root);
    root.map(Path::to_path_buf).ok_or_else(|| {
        let folder = file.parent().unwrap_or(file);
        format!("{} is in no Lake project: there is no lakefile there or above", folder.display())
    })
}
