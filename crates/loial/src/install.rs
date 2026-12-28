//! The worker for a project's version of Lean.
//!
//! The worker has to be built with exactly that version. Its sources are part of this program, and it is built when a
//! project needs it for the first time. All projects and worktrees of a user share the result.

use crate::lake::hash_of_text;
use crate::resident::{folder_of_user, private_folder};
use crate::workspace::Toolchain;
use serde_json::json;
use std::fs::File;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

macro_rules! sources {
    ($($name:literal),* $(,)?) => { [$(($name, include_str!(concat!("../../../worker/", $name)))),*] };
}

const SOURCES: [(&str, &str); 17] = sources![
    "LoialWorker/Above.lean",
    "LoialWorker/Check.lean",
    "LoialWorker/Facts.lean",
    "LoialWorker/Fingerprint.lean",
    "LoialWorker/Imports.lean",
    "LoialWorker/Initializers.lean",
    "LoialWorker/Passed.lean",
    "LoialWorker/Places.lean",
    "LoialWorker/ProofText.lean",
    "LoialWorker/Quick.lean",
    "LoialWorker/Recording.lean",
    "LoialWorker/Replay.lean",
    "LoialWorker/ShortForm.lean",
    "LoialWorker/Versions.lean",
    "Main.lean",
    "lake-manifest.json",
    "lakefile.toml",
];

/// The version of Lean that the worker was written for.
const TOOLCHAIN: &str = include_str!("../../../worker/lean-toolchain");

/// The version of the worker, for whatever depends on what it does. It doesn't contain the version of Lean.
pub fn worker_version() -> String {
    format!("{:016x}", hash_of_text(&json!(SOURCES).to_string()))
}

/// Earlier versions of the worker whose entries in the store also count, because somebody has decided that nothing about
/// checking and about the compiled files has changed since. The decision is for one version of the worker: with any other, the
/// list has no effect. So whoever changes the worker decides again, or the new version starts with an empty store.
#[derive(Clone, Debug, Default)]
pub struct EarlierWorkers {
    pub decided_for: String,
    pub versions: Vec<String>,
}

impl EarlierWorkers {
    /// What was decided for the worker of this program. `docs/design.md` has the reasons.
    pub fn decided() -> EarlierWorkers {
        let versions = [
            // That of 09a8be6. Since then, a worker can forget states, and it closes files that it has looked through.
            "88f43031f728c62b",
        ];
        EarlierWorkers { decided_for: "45990d5c0255f9a3".into(), versions: versions.map(String::from).into() }
    }

    pub fn accepted_by(&self, worker: &str) -> &[String] {
        if self.decided_for == worker { &self.versions } else { &[] }
    }
}

/// Everything that Loial keeps for all projects of a user is below this folder.
pub fn cache_folder() -> Result<PathBuf, String> {
    let home = || std::env::home_dir().filter(|home| !home.as_os_str().is_empty());
    let chosen = std::env::var_os("XDG_CACHE_HOME").filter(|path| !path.is_empty()).map(PathBuf::from);
    let folder = chosen.or_else(|| Some(home()?.join(".cache")));
    Ok(folder.ok_or("there is no home folder, and XDG_CACHE_HOME isn't set")?.join("loial"))
}

/// The worker in its folder, if its build came to the end.
fn finished(folder: &Path) -> Option<PathBuf> {
    let worker = folder.join(".lake/build/bin/loial-worker");
    (folder.join("done").is_file() && worker.is_file()).then_some(worker)
}

/// Finds the worker for the project, and builds it if it isn't there.
pub fn worker_for(root: &Path, say: &dyn Fn(&str)) -> Result<PathBuf, String> {
    let Toolchain { version, is_named, .. } = Toolchain::of(root)?;
    let key = format!("{:016x}", hash_of_text(&json!([version, SOURCES]).to_string()));
    // Every compiled worker has a folder of its own.
    let usual = cache_folder().map(|folder| folder.join("workers"));
    if let Ok(cache) = &usual
        && let Some(worker) = finished(&cache.join(&key))
    {
        return Ok(worker);
    }
    let open =
        |cache: &Path| std::fs::create_dir_all(cache).and_then(|()| File::create(cache.join(format!("{key}.lock"))));
    let opened = usual.and_then(|cache| match open(&cache) {
        Ok(lock) => Ok((cache, lock)),
        Err(problem) => Err(format!("{}: {problem}", cache.display())),
    });
    // For example in a container that can't write there. Then the worker stays as long as other temporary files.
    let (cache, lock) = opened.or_else(|reason| {
        let cache = private_folder(&folder_of_user(&std::env::temp_dir())).map(|folder| folder.join("workers"));
        let opened = cache.ok().and_then(|cache| Some((open(&cache).ok()?, cache)));
        opened.map(|(lock, cache)| (cache, lock)).ok_or(format!("there is no folder for the worker: {reason}"))
    })?;
    let folder = cache.join(&key);
    let at = |problem: std::io::Error| format!("{}: {problem}", folder.display());
    lock.lock().map_err(at)?;
    if let Some(worker) = finished(&folder) {
        return Ok(worker);
    }
    say(&format!("building the worker for this version of Lean ({version}), once for all projects"));
    for (name, text) in SOURCES {
        let path = folder.join(name);
        std::fs::create_dir_all(path.parent().unwrap_or(&folder)).map_err(at)?;
        std::fs::write(path, text).map_err(at)?;
    }
    let mut command = Command::new("lake");
    if is_named {
        std::fs::write(folder.join("lean-toolchain"), &version).map_err(at)?;
    } else {
        // What `elan` chooses for the project's folder isn't what it would choose here.
        let output = Command::new("lean").arg("--print-prefix").current_dir(root).output();
        let output = output.map_err(|problem| format!("can't run lean: {problem}"))?;
        let prefix = PathBuf::from(String::from_utf8_lossy(&output.stdout).trim());
        command = Command::new(prefix.join("bin/lake"));
        let path = std::env::var_os("PATH").unwrap_or_default();
        let folders = std::iter::once(prefix.join("bin")).chain(std::env::split_paths(&path));
        command.env("PATH", std::env::join_paths(folders).map_err(|problem| problem.to_string())?);
    }
    let output = command.arg("build").current_dir(&folder).stdin(Stdio::null()).output();
    let output = output.map_err(|problem| format!("can't run lake: {problem}"))?;
    let worker = folder.join(".lake/build/bin/loial-worker");
    if !output.status.success() || !worker.is_file() {
        let text = [output.stdout, output.stderr].concat();
        let text = String::from_utf8_lossy(&text);
        let errors: Vec<&str> = text.lines().filter(|line| line.contains("error")).take(5).collect();
        let written_for = TOOLCHAIN.trim();
        let hint = if version == written_for { "" } else { ". Loial doesn't support other versions yet" };
        return Err(format!(
            "the worker can't be built with {version}; it was written for {written_for}{hint}\n{}",
            errors.join("\n")
        ));
    }
    std::fs::write(folder.join("done"), "").map_err(at)?;
    Ok(worker)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::project::find_sources;
    use std::path::Path;

    #[test]
    fn a_decision_about_earlier_workers_is_for_one_version() {
        let earlier = EarlierWorkers { decided_for: "new".into(), versions: vec!["old".into()] };
        assert_eq!(earlier.accepted_by("new"), ["old"]);
        assert!(earlier.accepted_by("newer").is_empty());
        assert!(earlier.accepted_by("old").is_empty());
        assert!(!EarlierWorkers::decided().versions.contains(&worker_version()));
    }

    #[test]
    fn all_sources_are_included() {
        let mut files = Vec::new();
        find_sources(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../../worker"), Path::new(""), &mut files);
        let mut names: Vec<_> = files.iter().map(|file| file.to_str().unwrap()).collect();
        names.sort_unstable();
        let included = SOURCES.map(|(name, _)| name).into_iter().filter(|name| name.ends_with(".lean"));
        assert_eq!(names, included.collect::<Vec<_>>());
    }
}
