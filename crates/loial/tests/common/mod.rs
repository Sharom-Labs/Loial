//! The worker that the tests use.

pub mod project;
pub mod server;
pub mod settings;
pub mod worktrees;

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

pub fn worker_folder() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../worker").canonicalize().unwrap()
}

/// The built worker. One that was built from other sources fails in ways that look like faults of these, so Lake is asked
/// first.
pub fn worker_path() -> PathBuf {
    static IS_CURRENT: OnceLock<bool> = OnceLock::new();
    let folder = worker_folder();
    let ask =
        || Command::new("lake").args(["build", "--no-build", "loial-worker"]).current_dir(&folder).output().unwrap();
    assert!(
        *IS_CURRENT.get_or_init(|| ask().status.success()),
        "the worker wasn't built from the current sources: run `lake build` in `worker` first"
    );
    folder.join(".lake/build/bin/loial-worker")
}
