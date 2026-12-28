//! Settings of the machine for tests.
#![allow(dead_code)] // No test uses all of it.

use super::worker_path;
use serde_json::{Value, json};
use std::path::Path;

/// A file with the worker of this checkout, nothing from the store, and what `more` says for each table.
pub fn settings(account_folder: &Path, more: &Value) -> String {
    let mut all = json!({
        "worker": {"program": worker_path()}, "store": {"mode": "off"}, "limits": {"account_folder": account_folder},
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

/// The settings of tests that share a folder to see each other's builds.
pub fn usual_settings(more: &Value) -> String {
    settings(&std::env::temp_dir().join("loial-test-builds"), more)
}
