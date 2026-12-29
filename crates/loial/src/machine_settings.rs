//! What a user sets for all projects on a machine: the names in `settings.toml`, what they mean, and which values count.

use crate::install::cache_folder;
use crate::jobs::all_cores;
use crate::memory::MOST_OPEN_FILES;
use crate::old_settings;
use crate::settings_file::{self, Found, Kind, Name, Value};
use crate::share::half_of_memory;
use std::collections::BTreeMap;
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::time::Duration;

/// Names a file with settings for this machine. Otherwise, `.config/loial/settings.toml` in the home folder is read.
pub const MACHINE_FILE_VARIABLE: &str = "LOIAL_SETTINGS";

/// What builds do with the store, if it isn't what the settings say: `on`, `write_only`, or `off`.
pub const STORE_VARIABLE: &str = "LOIAL_STORE";

/// Whether one process serves all worktrees, if it isn't what the settings say: `on` or `off`.
pub const SERVER_VARIABLE: &str = "LOIAL_SERVER";

const MEGABYTE: u64 = 1_000_000;

struct Known {
    name: Name,
    /// Counts more than the file.
    variable: Option<&'static str>,
    /// Whether one process serves all worktrees can matter. `None` if there is no value by default.
    default: fn(bool) -> Option<Value>,
    meaning: &'static str,
}

const fn known(
    table: &'static str,
    key: &'static str,
    kind: Kind,
    default: fn(bool) -> Option<Value>,
    meaning: &'static str,
) -> Known {
    Known { name: Name { table, key, kind }, variable: None, default, meaning }
}

fn minutes(count: u64) -> Option<Value> {
    Some(Value::Time(Duration::from_secs(60 * count)))
}

fn in_cache(name: &str) -> Option<Value> {
    Some(Value::Text(cache_folder().ok()?.join(name).to_str()?.into()))
}

/// In the order in which they are printed. Those of a table stand together.
const KNOWN: &[Known] = &[
    Known {
        variable: Some(SERVER_VARIABLE),
        ..known(
            "server",
            "enabled",
            Kind::Flag,
            |_| Some(Value::Flag(true)),
            "one process for all worktrees; without it, each worktree has its own",
        )
    },
    known(
        "server",
        "stop_after_idle",
        Kind::Time(60),
        |has_server| minutes(if has_server { 240 } else { 10 }),
        "this process ends after so long without a command; default: 4h, or 10min without the server",
    ),
    known(
        "limits",
        "cores",
        Kind::Count,
        |_| Some(Value::Count(all_cores().saturating_sub(1).max(1) as u64)),
        "for all commands together, but only with the server; default: one less than the machine has",
    ),
    known(
        "limits",
        "memory",
        Kind::Size(MEGABYTE),
        |_| Some(Value::Bytes(half_of_memory().unwrap_or(12_000 * MEGABYTE).max(MEGABYTE) / MEGABYTE * MEGABYTE)),
        "for everything together, or without the server, for all builds; default: half of the machine's",
    ),
    known(
        "limits",
        "usage_folder",
        Kind::Folder,
        |_| in_cache("builds"),
        "where running commands record what they use, to keep to the limits together",
    ),
    known(
        "ready_files",
        "max_per_worker",
        Kind::Count,
        |_| Some(Value::Count(MOST_OPEN_FILES as u64)),
        "files that a worker keeps ready for a fast next edit; the memory limits count first, so it can be fewer",
    ),
    known("ready_files", "keep_for", Kind::Time(0), |_| minutes(3), "after a worker's last command"),
    known(
        "ready_files",
        "memory_per_worktree",
        Kind::Size(0),
        |_| Some(Value::Bytes(2000 * MEGABYTE)),
        "what its workers keep between commands, only without the server",
    ),
    known(
        "builds",
        "memory_per_build",
        Kind::Size(MEGABYTE),
        |_| Some(Value::Bytes(6000 * MEGABYTE)),
        "the most that one build takes of the memory in [limits]",
    ),
    known(
        "builds",
        "end_stuck_worker_after",
        Kind::Time(1),
        |_| minutes(2),
        "after so long without any work, lean checks the worker's files",
    ),
    known(
        "checks",
        "use_compiled_files_of",
        Kind::Folders,
        |_| Some(Value::Texts(Vec::new())),
        "other checkouts whose compiled files `loial check` may read if they fit",
    ),
    Known {
        variable: Some(STORE_VARIABLE),
        ..known(
            "store",
            "mode",
            Kind::Choice(&["on", "write_only", "off"]),
            |_| Some(Value::Text("on".into())),
            "on, off, or write_only: put built files there, but take none",
        )
    },
    known("store", "folder", Kind::Folder, |_| in_cache("store"), "built files that worktrees share"),
    known(
        "store",
        "max_size",
        Kind::Size(0),
        |_| Some(Value::Bytes(40_000 * MEGABYTE)),
        "beyond this, files that weren't used for longest are removed",
    ),
    known(
        "store",
        "write_only_worktrees",
        Kind::Folders,
        |_| Some(Value::Texts(Vec::new())),
        "worktrees that take nothing from the store, whatever the mode is",
    ),
    known("worker", "program", Kind::Folder, |_| None, "default: Loial builds one for the project's version of Lean"),
];

#[derive(Clone, Debug, PartialEq)]
enum Origin {
    Default,
    File,
    Variable(&'static str),
}

/// The values that count, and where they come from.
pub struct MachineSettings {
    values: BTreeMap<(&'static str, &'static str), (Option<Value>, Origin)>,
    path: Option<PathBuf>,
}

/// Where the settings of the machine are, whether or not there is a file.
pub fn machine_file() -> Option<PathBuf> {
    std::env::var_os(MACHINE_FILE_VARIABLE).map(PathBuf::from).or_else(|| {
        let home = std::env::var_os("HOME")?;
        Some(Path::new(&home).join(".config/loial/settings.toml"))
    })
}

impl MachineSettings {
    pub fn read() -> Result<MachineSettings, String> {
        MachineSettings::from_file(machine_file(), std::env::var_os(MACHINE_FILE_VARIABLE).is_some())
    }

    /// A chosen file has to be there.
    pub fn from_file(path: Option<PathBuf>, is_chosen: bool) -> Result<MachineSettings, String> {
        let found = path.as_deref().map_or(Ok(Found::new()), |path| read_file(path, is_chosen))?;
        MachineSettings::new(found, path, &|name| std::env::var(name).ok().filter(|value| !value.is_empty()))
    }

    fn new(
        mut found: Found,
        path: Option<PathBuf>,
        variable: &dyn Fn(&str) -> Option<String>,
    ) -> Result<MachineSettings, String> {
        let mut machine = MachineSettings { values: BTreeMap::new(), path };
        for known in KNOWN {
            let place = (known.name.table, known.name.key);
            let of_variable = known.variable.and_then(|name| Some((name, variable(name)?)));
            let value = if let Some((name, text)) = of_variable {
                (Some(from_variable(known.name.kind, name, &text)?), Origin::Variable(name))
            } else if let Some(value) = found.remove(&place) {
                (Some(value), Origin::File)
            } else {
                // This is known by now, because it is the first one.
                let has_server = known.name.key != "enabled" && machine.has_server();
                ((known.default)(has_server), Origin::Default)
            };
            machine.values.insert(place, value);
        }
        Ok(machine)
    }

    fn value(&self, table: &'static str, key: &'static str) -> Option<&Value> {
        self.values.get(&(table, key))?.0.as_ref()
    }

    pub fn has_server(&self) -> bool {
        self.value("server", "enabled") == Some(&Value::Flag(true))
    }

    pub fn number(&self, table: &'static str, key: &'static str) -> u64 {
        match self.value(table, key) {
            Some(Value::Count(number) | Value::Bytes(number)) => *number,
            other => unreachable!("[{table}] {key} is {other:?}"),
        }
    }

    pub fn time(&self, table: &'static str, key: &'static str) -> Duration {
        match self.value(table, key) {
            Some(Value::Time(time)) => *time,
            other => unreachable!("[{table}] {key} is {other:?}"),
        }
    }

    pub fn text(&self, table: &'static str, key: &'static str) -> Option<String> {
        match self.value(table, key) {
            Some(Value::Text(text)) => Some(text.clone()),
            None => None,
            other => unreachable!("[{table}] {key} is {other:?}"),
        }
    }

    pub fn texts(&self, table: &'static str, key: &'static str) -> Vec<String> {
        match self.value(table, key) {
            Some(Value::Texts(texts)) => texts.clone(),
            other => unreachable!("[{table}] {key} is {other:?}"),
        }
    }
}

fn from_variable(kind: Kind, name: &str, text: &str) -> Result<Value, String> {
    match (kind, text) {
        (Kind::Flag, "on") => Ok(Value::Flag(true)),
        (Kind::Flag, "off") => Ok(Value::Flag(false)),
        (Kind::Choice(names), _) if names.contains(&text) => Ok(Value::Text(text.into())),
        (Kind::Choice(names), _) => Err(format!("{name} is {text:?}, but it has to be one of {}", names.join(", "))),
        _ => Err(format!("{name} is {text:?}, but it has to be on or off")),
    }
}

fn read_file(path: &Path, is_chosen: bool) -> Result<Found, String> {
    let names: Vec<Name> = KNOWN.iter().map(|known| known.name).collect();
    if path.extension().is_some_and(|extension| extension == "json") {
        return Err(old_settings::machine_problem(path, &path.with_extension("toml"), &names));
    }
    let old = path.with_extension("json");
    if !path.exists() && !is_chosen {
        return if old.exists() { Err(old_settings::machine_problem(&old, path, &names)) } else { Ok(Found::new()) };
    }
    settings_file::read(path, &names)
        .map_err(|problem| format!("{problem}. What runs already goes on with the earlier settings."))
}

/// The settings that count, as a file that says the same.
impl std::fmt::Display for MachineSettings {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let lines: Vec<(&str, String, String)> = KNOWN
            .iter()
            .map(|known| {
                let (value, origin) = &self.values[&(known.name.table, known.name.key)];
                let line = match value {
                    Some(value) => format!("{} = {value}", known.name.key),
                    None => format!("# {} = \"/path/to/a/file\"", known.name.key),
                };
                let mut comment = known.meaning.to_string();
                let _ = match origin {
                    Origin::Default => Ok(()),
                    Origin::File => write!(comment, " (from the file)"),
                    Origin::Variable(name) => write!(comment, " (from {name})"),
                };
                (known.name.table, line, comment)
            })
            .collect();
        // Long paths don't push the other comments away.
        let width =
            lines.iter().map(|(_, line, _)| line.chars().count()).filter(|width| *width <= 40).max().unwrap_or(0);
        if let Some(path) = &self.path {
            let state = if path.exists() { "" } else { ", which doesn't exist" };
            writeln!(f, "# The file is {}{state}. Everything in it is optional.", path.display())?;
        }
        let mut last = "";
        for (table, line, comment) in lines {
            if table != last {
                writeln!(f, "\n[{table}]")?;
                last = table;
            }
            writeln!(f, "{line:width$}  # {comment}")?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names() -> Vec<Name> {
        KNOWN.iter().map(|known| known.name).collect()
    }

    fn machine(text: &str, variables: &[(&str, &str)]) -> Result<MachineSettings, String> {
        let found = settings_file::parse(text, &names()).map_err(|(line, problem)| format!("{line}: {problem}"))?;
        let variable =
            |name: &str| variables.iter().find(|(other, _)| *other == name).map(|(_, value)| value.to_string());
        MachineSettings::new(found, Some("/s.toml".into()), &variable)
    }

    fn values(machine: &MachineSettings) -> Vec<Option<Value>> {
        machine.values.values().map(|(value, _)| value.clone()).collect()
    }

    const EVERYTHING: &str = "[server]\nenabled = false\nstop_after_idle = \"90min\"\n\
        [limits]\ncores = 1000\nmemory = \"5GB\"\nusage_folder = \"/a\\\"b\"\n\
        [ready_files]\nmax_per_worker = 2\nkeep_for = \"45s\"\nmemory_per_worktree = \"1500MB\"\n\
        [builds]\nmemory_per_build = \"4GB\"\nend_stuck_worker_after = \"30s\"\n\
        [checks]\nuse_compiled_files_of = [\"/x\", \"/y\"]\n\
        [store]\nmode = \"write_only\"\nfolder = \"/s\"\nmax_size = \"1GB\"\nwrite_only_worktrees = [\"/l\"]\n\
        [worker]\nprogram = \"/w\"\n";

    #[test]
    fn everything_can_be_set() {
        let (all, none) = (machine(EVERYTHING, &[]).unwrap(), machine("", &[]).unwrap());
        assert!(all.values.values().all(|(value, origin)| value.is_some() && *origin == Origin::File));
        assert!(none.values.values().all(|(_, origin)| *origin == Origin::Default));
        assert!(all.values.iter().all(|(name, value)| none.values[name].0 != value.0), "{all}{none}");
        assert_eq!((all.number("limits", "cores"), all.number("limits", "memory")), (1000, 5_000_000_000));
        assert_eq!(all.time("ready_files", "keep_for"), Duration::from_secs(45));
        assert_eq!(all.text("limits", "usage_folder").unwrap(), "/a\"b");
        assert_eq!(all.texts("checks", "use_compiled_files_of"), ["/x", "/y"]);
    }

    #[test]
    fn the_printed_file_says_the_same() {
        for text in ["", EVERYTHING, "[server]\nenabled = false\n"] {
            for variables in [&[][..], &[(SERVER_VARIABLE, "off"), (STORE_VARIABLE, "off")]] {
                let first = machine(text, variables).unwrap();
                let again = machine(&first.to_string(), &[]).unwrap();
                assert_eq!(values(&first), values(&again), "{first}");
            }
        }
    }

    #[test]
    fn the_printed_file_says_where_values_come_from() {
        let text = machine("[limits]\ncores = 2\n", &[(STORE_VARIABLE, "off")]).unwrap().to_string();
        let line = |start: &str| text.lines().find(|line| line.starts_with(start)).unwrap();
        assert!(line("cores = 2 ").ends_with("(from the file)"), "{text}");
        assert!(line("mode = \"off\" ").ends_with("(from LOIAL_STORE)"), "{text}");
        assert!(!line("enabled = true ").contains("from "), "{text}");
        assert!(line("# The file is").contains("/s.toml, which doesn't exist"), "{text}");
        assert!(
            text.lines().all(|line| line.is_empty() || line.starts_with(['[', '#']) || line.contains("  # ")),
            "{text}"
        );
    }

    #[test]
    fn variables_count_more_than_the_file() {
        assert!(machine("", &[]).unwrap().has_server());
        assert!(!machine("", &[(SERVER_VARIABLE, "off")]).unwrap().has_server());
        let file = "[server]\nenabled = false\n[store]\nmode = \"write_only\"\n";
        assert!(!machine(file, &[]).unwrap().has_server());
        assert!(machine(file, &[(SERVER_VARIABLE, "on")]).unwrap().has_server());
        assert_eq!(machine(file, &[(STORE_VARIABLE, "on")]).unwrap().text("store", "mode").unwrap(), "on");
        // The default of another setting follows.
        let hours = |count: u64| Duration::from_secs(3600 * count);
        assert_eq!(machine("", &[]).unwrap().time("server", "stop_after_idle"), hours(4));
        let off = machine("", &[(SERVER_VARIABLE, "off")]).unwrap();
        assert_eq!(off.time("server", "stop_after_idle"), Duration::from_secs(600));
        for (name, value) in [(SERVER_VARIABLE, "true"), (STORE_VARIABLE, "write")] {
            let problem = machine("", &[(name, value)]).err().unwrap();
            assert!(problem.contains(name) && problem.contains(value), "{problem}");
        }
    }

    /// The example in docs/usage.md has all names, with the meanings that Loial prints, and the defaults that aren't different for
    /// each machine.
    #[test]
    fn the_readme_has_the_printed_file() {
        let readme = include_str!("../../../docs/usage.md");
        let mut examples = readme.split("```toml\n").skip(1).filter_map(|rest| rest.split("```").next());
        let example = examples.find(|text| text.contains("[ready_files]")).unwrap();
        let printed = machine("", &[]).unwrap().to_string();
        let own = ["cores", "memory", "usage_folder", "folder"];
        assert_eq!(example.lines().count(), printed.lines().count(), "{printed}");
        // The first line names the file.
        for (left, right) in example.lines().zip(printed.lines()).skip(1) {
            let split = |line: &str| {
                let (value, comment) = line.split_once("  # ").unwrap_or((line, ""));
                let (key, value) = value.split_once(" = ").unwrap_or((value, ""));
                (key.trim().to_string(), value.trim().to_string(), comment.trim().to_string())
            };
            let ((key, value, comment), printed) = (split(left), split(right));
            assert_eq!((&key, &comment), (&printed.0, &printed.2));
            assert!(value == printed.1 || own.contains(&key.as_str()), "{left}\n{right}");
        }
        machine(example, &[]).unwrap();
    }

    #[test]
    fn old_settings_say_what_to_write() {
        let folder = std::env::temp_dir().join(format!("loial-old-settings-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let (old, new) = (folder.join("settings.json"), folder.join("settings.toml"));
        std::fs::write(
            &old,
            r#"{"server": "on", "store": "write", "store_only_write": ["/a"], "store_megabytes": 500, "idle_minutes": 90,
            "rest_seconds": 60, "memory_megabytes": 9000, "all_builds_megabytes": 8000, "busy_workers": 2, "cores": 5, "x": 1}"#,
        )
        .unwrap();
        for (path, is_chosen) in [(&old, true), (&new, false)] {
            let problem = read_file(path, is_chosen).unwrap_err();
            let (before, text) = problem.split_once("\n\n").unwrap();
            assert!(before.contains("settings.json") && before.contains("settings.toml"), "{problem}");
            let machine = machine(text, &[]).unwrap();
            assert!(machine.has_server() && machine.number("limits", "cores") == 5, "{problem}");
            assert_eq!(machine.text("store", "mode").unwrap(), "write_only");
            assert_eq!(machine.texts("store", "write_only_worktrees"), ["/a"]);
            assert_eq!(machine.number("store", "max_size"), 500_000_000);
            assert_eq!(machine.number("limits", "memory"), 9_000_000_000);
            assert_eq!(machine.time("server", "stop_after_idle"), Duration::from_secs(5400));
            assert_eq!(machine.time("ready_files", "keep_for"), Duration::from_secs(60));
            assert!(text.contains("# \"busy_workers\" and \"x\" don't exist anymore"), "{problem}");
        }
        // The new file counts, and the old one can stay for an older version.
        std::fs::write(&new, "[limits]\ncores = 4\n").unwrap();
        assert_eq!(read_file(&new, false).unwrap().len(), 1);
        std::fs::remove_file(&old).unwrap();
        std::fs::remove_file(&new).unwrap();
        assert!(read_file(&new, false).unwrap().is_empty() && read_file(&new, true).is_err());
        std::fs::remove_dir_all(&folder).unwrap();
    }
}
