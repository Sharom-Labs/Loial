//! What a project and a machine set for Loial.

use crate::install::{EarlierWorkers, worker_for, worker_version};
use crate::jobs::{Jobs, VARIABLE};
use crate::machine_settings::{MachineSettings, machine_file};
use crate::old_settings;
use crate::project::{Stamp, stamp};
use crate::settings_file::{self, Found, Kind, Name, Value};
use crate::store::StoreMode;
use serde_json::json;
use std::path::{Path, PathBuf};
use std::time::Duration;

/// The project's own file. All of it is optional.
pub const PROJECT_FILE: &str = "loial.toml";

const PROJECT_NAMES: &[Name] = &[
    Name { table: "", key: "strict", kind: Kind::Flag },
    Name { table: "", key: "allowed_axioms", kind: Kind::Texts },
    Name { table: "", key: "lean_arguments", kind: Kind::Texts },
    Name { table: "", key: "jobs", kind: Kind::Count },
];

#[derive(Clone, Debug)]
pub struct Settings {
    pub jobs: Jobs,
    /// Options for every file, such as `-DmaxHeartbeats=0`.
    pub arguments: Vec<String>,
    /// Whether `sorry` and axioms that aren't allowed are errors. The project can set it, and a command can add it, but none can
    /// take it away.
    pub strict: bool,
    /// Axioms that proofs may rest on, besides the three of Lean's library. A `*` at the end stands for any rest.
    pub axioms: Vec<String>,
    /// Other folders in which Lake has built a version of the project. Only their compiled files are read.
    pub compiled: Vec<PathBuf>,
    /// Otherwise, the worker for the project's version of Lean is built when it is needed.
    pub worker: Option<PathBuf>,
    /// Without a server, the workers of one worktree keep no more than this between two commands. Like all sizes here, in bytes.
    pub memory_per_worktree: u64,
    /// One build has at most this much of `memory`.
    pub memory_per_build: u64,
    /// What all builds of this user on the machine share. With a server, it is for everything that Loial runs for this user
    /// together. It is kept to as far as possible.
    pub memory: u64,
    /// Where builds see each other.
    pub usage_folder: Option<PathBuf>,
    /// A worker that uses no processor time for so long during a build is ended, and `lean` checks its files.
    pub stuck_after: Duration,
    /// Workers that nobody has asked for so long forget what only saves time.
    pub keep_ready: Duration,
    /// How many files a worker keeps ready for the next edit, if there is memory for them.
    pub most_ready_files: usize,
    /// After so much time without any request, a resident process ends.
    pub stop_after_idle: Duration,
    /// Whether one process serves all worktrees of this user, and not one for each of them.
    pub has_server: bool,
    /// With a server, everything that Loial runs for this user together keeps to this number.
    pub cores: usize,
    /// What builds do with the files that all worktrees share.
    pub store: StoreMode,
    pub store_folder: Option<PathBuf>,
    /// Beyond this, the entries that weren't used for longest are removed.
    pub store_size: u64,
    /// No file sets this.
    pub earlier_workers: EarlierWorkers,
}

impl Settings {
    /// `jobs` is what the command line says.
    pub fn read(root: &Path, jobs: Option<&str>) -> Result<Settings, String> {
        Settings::with_machine(root, jobs, &MachineSettings::read()?)
    }

    pub fn with_machine(root: &Path, jobs: Option<&str>, machine: &MachineSettings) -> Result<Settings, String> {
        let mut project = read_project(root)?;
        let mut texts = |key| match project.remove(&("", key)) {
            Some(Value::Texts(texts)) => texts,
            _ => Vec::new(),
        };
        let (axioms, arguments) = (texts("allowed_axioms"), texts("lean_arguments"));
        let project_jobs = match project.get(&("", "jobs")) {
            Some(Value::Count(count)) => json!(count),
            _ => json!(null),
        };
        let strict = matches!(project.get(&("", "strict")), Some(Value::Flag(true)));
        let store = StoreMode::from_name(&machine.text("store", "mode").unwrap_or_default())?;
        // A project whose files are to be checked in its own folder stays one, whatever the variable says.
        let is_this = |folder: &String| Path::new(folder).canonicalize().is_ok_and(|folder| folder == root);
        let only_writes = store == StoreMode::On && machine.texts("store", "write_only_worktrees").iter().any(is_this);
        let folder = |table, key| machine.text(table, key).map(PathBuf::from);
        Ok(Settings {
            store: if only_writes { StoreMode::WriteOnly } else { store },
            store_folder: folder("store", "folder"),
            store_size: machine.number("store", "max_size"),
            earlier_workers: EarlierWorkers::decided(),
            jobs: Jobs::choose(jobs, std::env::var(VARIABLE).ok().as_deref(), &project_jobs)?,
            arguments,
            strict,
            axioms,
            compiled: machine.texts("checks", "use_compiled_files_of").into_iter().map(PathBuf::from).collect(),
            worker: folder("worker", "program"),
            memory_per_worktree: machine.number("ready_files", "memory_per_worktree"),
            memory_per_build: machine.number("builds", "memory_per_build"),
            memory: machine.number("limits", "memory"),
            usage_folder: folder("limits", "usage_folder"),
            stuck_after: machine.time("builds", "end_stuck_worker_after"),
            keep_ready: machine.time("ready_files", "keep_for"),
            most_ready_files: machine.number("ready_files", "max_per_worker") as usize,
            stop_after_idle: machine.time("server", "stop_after_idle"),
            has_server: machine.has_server(),
            cores: machine.number("limits", "cores") as usize,
        })
    }

    pub fn worker(&self, root: &Path, say: &dyn Fn(&str)) -> Result<PathBuf, String> {
        self.worker.clone().map_or_else(|| worker_for(root, say), Ok)
    }

    /// Which worker makes the compiled files. A chosen one can change without a change of Loial.
    pub fn worker_version(&self) -> String {
        self.worker.as_ref().map_or_else(worker_version, |path| format!("{path:?} {:?}", stamp(path)))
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

    /// The settings, if the file has changed since the last call. With a mistake in it, the earlier ones should go on to count.
    pub fn changed(&mut self) -> Option<Result<Settings, String>> {
        let now = self.path.as_deref().and_then(stamp);
        if now == self.stamp {
            return None;
        }
        self.stamp = now;
        Some(Settings::read(&self.root, None))
    }
}

fn read_project(root: &Path) -> Result<Found, String> {
    let path = root.join(PROJECT_FILE);
    if path.exists() {
        return settings_file::read(&path, PROJECT_NAMES);
    }
    let old = root.join(old_settings::PROJECT_FILE);
    if old.exists() { Err(old_settings::project_problem(&old, &path)) } else { Ok(Found::new()) }
}

/// The folder of the project that a file belongs to.
pub fn project_root(file: &Path) -> Result<PathBuf, String> {
    let is_root = |folder: &&Path| ["lakefile.toml", "lakefile.lean"].iter().any(|name| folder.join(name).is_file());
    let root = file.ancestors().skip(1).find(is_root);
    root.map(Path::to_path_buf).ok_or_else(|| {
        let folder = file.parent().unwrap_or(file);
        format!(
            "{} is in no Lake project: neither it nor a folder above has a lakefile. Go to the project's folder, or name a file \
             in it",
            folder.display()
        )
    })
}
