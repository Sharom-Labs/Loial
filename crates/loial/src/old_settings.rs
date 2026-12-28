//! Settings were in JSON files once. They don't count anymore, but Loial says how to write the same today.

use crate::settings_file::Name;
use serde_json::{Map, Value};
use std::fmt::Write;
use std::path::Path;

pub const PROJECT_FILE: &str = "loial.json";

/// What a number has counted.
#[derive(Clone, Copy)]
enum Unit {
    /// The value stays as it is.
    Same,
    Switch,
    Megabytes,
    Seconds,
    Minutes,
}

/// If two old names have become one, the first that is there counts.
const MACHINE: &[(&str, &str, &str, Unit)] = &[
    ("server", "server", "enabled", Unit::Switch),
    ("idle_minutes", "server", "stop_after_idle", Unit::Minutes),
    ("cores", "limits", "cores", Unit::Same),
    ("memory_megabytes", "limits", "memory", Unit::Megabytes),
    ("all_builds_megabytes", "limits", "memory", Unit::Megabytes),
    ("share_folder", "limits", "account_folder", Unit::Same),
    ("rest_seconds", "ready_files", "keep_for", Unit::Seconds),
    ("megabytes", "ready_files", "memory_per_worktree", Unit::Megabytes),
    ("build_megabytes", "builds", "memory_per_build", Unit::Megabytes),
    ("still_seconds", "builds", "end_stuck_worker_after", Unit::Seconds),
    ("compiled", "checks", "use_compiled_files_of", Unit::Same),
    ("store", "store", "mode", Unit::Same),
    ("store_folder", "store", "folder", Unit::Same),
    ("store_megabytes", "store", "max_size", Unit::Megabytes),
    ("store_only_write", "store", "write_only_worktrees", Unit::Same),
    ("worker", "worker", "program", Unit::Same),
];

const PROJECT: &[(&str, &str, &str, Unit)] = &[
    ("axioms", "", "allowed_axioms", Unit::Same),
    ("arguments", "", "lean_arguments", Unit::Same),
    ("jobs", "", "jobs", Unit::Same),
];

pub fn machine_problem(old: &Path, new: &Path, names: &[Name]) -> String {
    debug_assert!(MACHINE.iter().all(|(_, table, key, _)| names.iter().any(|n| n.table == *table && n.key == *key)));
    problem(old, new, MACHINE)
}

pub fn project_problem(old: &Path, new: &Path) -> String {
    problem(old, new, PROJECT)
}

fn problem(old: &Path, new: &Path, names: &[(&str, &str, &str, Unit)]) -> String {
    let start = format!("the settings in {} have to move to {}", old.display(), new.display());
    let read =
        std::fs::read_to_string(old).ok().and_then(|text| serde_json::from_str::<Map<String, Value>>(&text).ok());
    match read {
        Some(settings) => format!("{start}. Write this there:\n\n{}", converted(&settings, names)),
        None => format!("{start}. The old file can't be read."),
    }
}

fn converted(settings: &Map<String, Value>, names: &[(&str, &str, &str, Unit)]) -> String {
    let (mut text, mut last, mut done) = (String::new(), "", Vec::new());
    for (old, table, key, unit) in names {
        let Some(value) = settings.get(*old) else { continue };
        if done.contains(&(table, key)) {
            continue;
        }
        done.push((table, key));
        if *table != last {
            let _ = writeln!(text, "[{table}]");
            last = table;
        }
        // Simple values are the same in JSON and in TOML.
        let value = match unit {
            Unit::Same if value == "write" => "\"write_only\"".into(),
            Unit::Same => value.to_string(),
            Unit::Switch => (value == "on").to_string(),
            Unit::Megabytes => format!("\"{value}MB\""),
            Unit::Seconds => format!("\"{value}s\""),
            Unit::Minutes => format!("\"{value}min\""),
        };
        let _ = writeln!(text, "{key} = {value}");
    }
    let gone: Vec<String> =
        settings.keys().filter(|key| !names.iter().any(|name| name.0 == *key)).map(|k| format!("\"{k}\"")).collect();
    match &gone[..] {
        [] => {}
        [one] => drop(writeln!(text, "# {one} doesn't exist anymore")),
        [others @ .., last] => drop(writeln!(text, "# {} and {last} don't exist anymore", others.join(", "))),
    }
    text
}
