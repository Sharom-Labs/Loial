//! Settings of the machine for tests, and a place for the processes that stay.
#![allow(dead_code)] // No test uses all of it.

use super::worker_path;
use serde_json::{Value, json};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::Command;

/// Runs the tests without a server if it is `off`. Tests for which that matters choose it themselves.
const CHOICE: &str = "LOIAL_TEST_SERVER";

pub fn has_server() -> bool {
    std::env::var(CHOICE).map_or(true, |choice| choice != "off")
}

/// A file with the worker of this checkout, nothing from the store, and what `more` says for each table.
pub fn settings(usage_folder: &Path, more: &Value) -> String {
    let mut all = json!({
        "server": {"enabled": has_server()}, "worker": {"program": worker_path()}, "store": {"mode": "off"},
        "limits": {"usage_folder": usage_folder},
    });
    for (table, entries) in more.as_object().unwrap() {
        for (key, value) in entries.as_object().unwrap() {
            all[table][key] = value.clone();
        }
    }
    let mut text = String::new();
    for (table, entries) in all.as_object().unwrap() {
        text += &format!("[{table}]\n");
        // Simple values are the same in JSON and in TOML.
        entries.as_object().unwrap().iter().for_each(|(key, value)| text += &format!("{key} = {value}\n"));
    }
    text
}

/// The settings for one project folder of a test.
pub fn usual_settings(project: &Path, more: &Value) -> String {
    settings(&place(project).join("builds"), more)
}

/// Where the processes that stay for a test have their sockets. Nobody else finds them there, and the path is short.
fn place(project: &Path) -> PathBuf {
    let mut hasher = DefaultHasher::new();
    project.hash(&mut hasher);
    Path::new("/tmp").join(format!("loial-{}-{:08x}", std::process::id(), hasher.finish() as u32))
}

/// The command `loial` for a test, which sees nothing of the user's settings and processes.
pub fn isolated(program: impl AsRef<std::ffi::OsStr>, project: &Path, settings: &Path) -> Command {
    let mut command = Command::new(program);
    let place = place(project);
    std::fs::create_dir_all(&place).unwrap();
    command.env("TMPDIR", place).env("LOIAL_SETTINGS", settings).current_dir(project);
    for variable in ["LOIAL_JOBS", "LOIAL_SERVER", "LOIAL_STORE"] {
        command.env_remove(variable);
    }
    command
}

/// Ends the processes of a test.
pub fn end(project: &Path, settings: &Path) {
    for arguments in [&["stop"][..], &["stop", "--all"]] {
        let _ = isolated(env!("CARGO_BIN_EXE_loial"), project, settings).args(arguments).output();
    }
    let _ = std::fs::remove_dir_all(place(project));
}
