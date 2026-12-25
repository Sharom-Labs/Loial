//! What a project and a machine set for `loial check`.

use crate::jobs::{Jobs, VARIABLE};
use crate::setup::read_setup;
use serde_json::Value;
use std::path::{Path, PathBuf};

/// The project's own file. All of it is optional.
pub const PROJECT_FILE: &str = "loial.json";

/// Names a file with settings for this machine. Otherwise, `.config/loial/settings.json` in the home folder is read.
pub const MACHINE_FILE_VARIABLE: &str = "LOIAL_SETTINGS";

const DEFAULT_MEGABYTES: u64 = 2000;

#[derive(Clone, Debug)]
pub struct Settings {
    pub jobs: Jobs,
    /// Options for every file, such as `-DmaxHeartbeats=0`.
    pub arguments: Vec<String>,
    /// Other folders in which Lake has built a version of the project. Only their compiled files are read.
    pub compiled: Vec<PathBuf>,
    pub worker: PathBuf,
    /// A command that starts the worker, for machines that limit how much runs at once.
    pub run_with: Vec<String>,
    /// The worker is replaced once more memory than this belongs to it alone.
    pub megabytes: u64,
    /// How many workers of this user may be busy at the same time. Zero means any number.
    pub busy_workers: u64,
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
        let beside = std::env::current_exe().map(|path| path.with_file_name("loial-worker")).unwrap_or_default();
        Ok(Settings {
            jobs: Jobs::choose(jobs, std::env::var(VARIABLE).ok().as_deref(), &project["jobs"])?,
            arguments: texts(&project, "arguments")?,
            compiled: texts(&machine, "compiled")?.into_iter().map(PathBuf::from).collect(),
            worker: machine["worker"].as_str().map_or(beside, PathBuf::from),
            run_with: texts(&machine, "run_with")?,
            megabytes: number(&machine, "megabytes", number(&project, "megabytes", DEFAULT_MEGABYTES)?)?,
            busy_workers: number(&machine, "busy_workers", 0)?,
        })
    }
}

fn read_optional(path: &Path) -> Result<Value, String> {
    if path.exists() { read_setup(path) } else { Ok(Value::Null) }
}

/// The folder of the project that a file belongs to.
pub fn project_root(file: &Path) -> Result<PathBuf, String> {
    let is_root = |folder: &&Path| ["lakefile.toml", "lakefile.lean"].iter().any(|name| folder.join(name).is_file());
    let root = file.ancestors().skip(1).find(is_root);
    root.map(Path::to_path_buf).ok_or_else(|| format!("{} is in no project with a lakefile", file.display()))
}
