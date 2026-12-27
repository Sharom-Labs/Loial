//! The worker for a project's version of Lean.
//!
//! The worker has to be built with exactly that version. Its sources are part of this program, and it is built when a
//! project needs it for the first time. All projects and worktrees of a user share the result.

use crate::lake::hash_of_text;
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

/// Everything that Loial keeps for all projects of a user is below this folder.
pub fn cache_folder() -> Result<PathBuf, String> {
    let of = |name: &str| std::env::var_os(name).filter(|path| !path.is_empty()).map(PathBuf::from);
    let folder = of("XDG_CACHE_HOME").or_else(|| Some(of("HOME")?.join(".cache")));
    Ok(folder.ok_or("there is no home folder for the worker")?.join("loial"))
}

/// Finds the worker for the project, and builds it if it isn't there.
pub fn worker_for(root: &Path, say: &dyn Fn(&str)) -> Result<PathBuf, String> {
    let toolchain = std::fs::read_to_string(root.join("lean-toolchain")).unwrap_or_default().trim().to_string();
    // The name of a release always means the same, and asking Lean takes longer than reading a file.
    let is_fixed = toolchain.starts_with("leanprover/lean4:") && std::env::var_os("ELAN_TOOLCHAIN").is_none();
    let version = if is_fixed { toolchain.clone() } else { version_of_lean(root)? };
    let key = format!("{:016x}", hash_of_text(&json!([version, SOURCES]).to_string()));
    // Every compiled worker has a folder of its own.
    let cache = cache_folder()?.join("workers");
    let folder = cache.join(&key);
    let worker = folder.join(".lake/build/bin/loial-worker");
    let done = folder.join("done");
    if done.is_file() && worker.is_file() {
        return Ok(worker);
    }
    let at = |problem: std::io::Error| format!("{}: {problem}", folder.display());
    std::fs::create_dir_all(&cache).map_err(at)?;
    let lock = File::create(cache.join(format!("{key}.lock"))).map_err(at)?;
    lock.lock().map_err(at)?;
    if done.is_file() && worker.is_file() {
        return Ok(worker);
    }
    say(&format!("building the worker for this version of Lean ({version}), once for all projects"));
    for (name, text) in SOURCES {
        let path = folder.join(name);
        std::fs::create_dir_all(path.parent().unwrap_or(&folder)).map_err(at)?;
        std::fs::write(path, text).map_err(at)?;
    }
    if !toolchain.is_empty() {
        std::fs::write(folder.join("lean-toolchain"), &toolchain).map_err(at)?;
    }
    let output = Command::new("lake").arg("build").current_dir(&folder).stdin(Stdio::null()).output();
    let output = output.map_err(|problem| format!("can't run lake: {problem}"))?;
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
    std::fs::write(&done, "").map_err(at)?;
    Ok(worker)
}

fn version_of_lean(root: &Path) -> Result<String, String> {
    let output = Command::new("lean").arg("--version").current_dir(root).output();
    let output = output.map_err(|problem| format!("can't run lean: {problem}"))?;
    Ok(String::from_utf8_lossy(&output.stdout).trim().to_string())
}

#[cfg(test)]
mod tests {
    use super::SOURCES;
    use crate::project::find_sources;
    use std::path::Path;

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
