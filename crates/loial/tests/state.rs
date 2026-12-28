//! What the worker says about state that initializers leave behind must not depend on the file that is checked.
//!
//! The worker has to be built first: `lake build` in `worker`. Then: `cargo test --release -- --ignored`.

mod common;

use common::{worker_folder, worker_path};
use loial::worker::Worker;
use serde_json::{Value, json};
use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

const LIMIT: Duration = Duration::from_secs(300);

fn setup(name: &str, is_module: bool) -> Value {
    json!({
        "name": name, "package": null, "isModule": is_module, "options": {}, "plugins": [], "dynlibs": [],
        "importArts": {},
    })
}

fn start_worker(folder: &Path, lean_path: &OsStr, is_module: bool) -> Worker {
    let prefix = Command::new("lean").arg("--print-prefix").current_dir(worker_folder()).output().unwrap();
    let mut command = Command::new(worker_path());
    command.current_dir(folder).env("LEAN_NUM_THREADS", "2").env("LEAN_PATH", lean_path);
    command.env("LEAN_SYSROOT", String::from_utf8(prefix.stdout).unwrap().trim());
    let mut worker = Worker::start(command).unwrap();
    let load = json!({"command": "load", "setup": setup("_loial", is_module), "isModule": is_module, "files": []});
    worker.ask(&load, LIMIT).unwrap();
    worker
}

/// The unknown state that a file with this import sees, by name, with the fingerprint and whether it was reviewed once.
fn unknown_state(folder: &Path, lean_path: &OsStr, module: &str, is_module: bool) -> Vec<(String, String, bool)> {
    let mut worker = start_worker(folder, lean_path, is_module);
    let import = json!({"module": module, "importAll": false, "isExported": true, "isMeta": false});
    let answer = worker.ask(&json!({"command": "state", "imports": [import]}), LIMIT).unwrap();
    let text = |value: &Value| value.as_str().unwrap().to_string();
    let states = answer.value["unknownState"].as_array().unwrap().iter();
    let mut states: Vec<_> =
        states.map(|state| (text(&state["name"]), text(&state["print"]), state["wasReviewed"] == true)).collect();
    states.sort_unstable();
    states
}

/// The initializer calls a function of another module, for which Lean has made a private helper. A file without `module`
/// sees such helpers, and others don't.
#[test]
#[ignore = "needs Lean and a built worker"]
fn fingerprints_are_the_same_for_all_importers() {
    let folder = std::env::temp_dir().join(format!("loial-state-{}", std::process::id()));
    std::fs::create_dir_all(folder.join("Small")).unwrap();
    let write = |name: &str, text: &str| std::fs::write(folder.join(name), text).unwrap();
    write("lakefile.toml", "name = \"small\"\n[[lean_lib]]\nname = \"Small\"\nglobs = [\"Small.+\"]\n");
    std::fs::copy(worker_folder().join("lean-toolchain"), folder.join("lean-toolchain")).unwrap();
    let helper = "module\n\npublic section\n\n@[expose] def start (n : Nat) : Nat :=\n  match n with\n  | 0 => 1\n  | n + 1 => n\n";
    write("Small/Helper.lean", helper);
    let state =
        "module\n\npublic meta import Small.Helper\n\npublic meta initialize table : IO.Ref Nat ← IO.mkRef (start 3)\n";
    write("Small/State.lean", state);
    let mut build = Command::new("lake");
    // Files from Lake's cache wouldn't be in the project's folder.
    build.args(["build", "Small.State"]).current_dir(&folder).env("LAKE_ARTIFACT_CACHE", "false");
    let build = build.output().unwrap();
    assert!(build.status.success(), "{}", String::from_utf8_lossy(&build.stdout));
    let lean_path = Command::new("lake").args(["env", "printenv", "LEAN_PATH"]).current_dir(&folder).output().unwrap();
    let lean_path = String::from_utf8(lean_path.stdout).unwrap().trim().to_string();
    let seen = |is_module: bool| unknown_state(&folder, OsStr::new(&lean_path), "Small.State", is_module);
    let of_module = seen(true);
    assert_eq!(of_module.iter().map(|state| state.0.as_str()).collect::<Vec<_>>(), ["table"]);
    assert_eq!(of_module, seen(false));
    std::fs::remove_dir_all(&folder).unwrap();
}

/// The project in `LOIAL_TEST_MATHLIB`, and where its packages have their compiled files.
fn mathlib() -> Option<(PathBuf, OsString)> {
    let Some(project) = std::env::var_os("LOIAL_TEST_MATHLIB").map(PathBuf::from) else {
        eprintln!("skipped: LOIAL_TEST_MATHLIB isn't set");
        return None;
    };
    let packages = std::fs::read_dir(project.join(".lake/packages")).unwrap().flatten();
    let compiled: Vec<PathBuf> = packages.map(|package| package.path().join(".lake/build/lib/lean")).collect();
    Some((project, std::env::join_paths(compiled).unwrap()))
}

/// Mathlib's linters keep things in references. Files without `module` see these also if they are private. What another file
/// has left there must not decide about a file, so files in which a warning is an error don't share the process.
#[test]
#[ignore = "needs a built worker and Mathlib"]
fn files_that_import_mathlib_share_a_process() {
    let Some((project, lean_path)) = mathlib() else { return };
    let folder = std::env::temp_dir().join(format!("loial-share-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    for is_module in [false, true] {
        let mut worker = start_worker(&project, &lean_path, is_module);
        for name in ["First", "Second"] {
            let path = |extension: &str| folder.join(format!("{name}.{extension}"));
            let head = if is_module { "module\n\n" } else { "" };
            // The linter for overlapping instances looks at these.
            let text = "theorem same {G : Type} [Group G] [CommGroup G] (g : G) : g = g := rfl\n";
            let file = format!("{head}import Mathlib\n\n{text}");
            std::fs::write(path("lean"), &file).unwrap();
            let mut request = json!({
                "command": "check", "id": 1, "source": path("lean"), "text": file, "setup": setup(name, is_module),
                "olean": path("olean"), "ilean": path("ilean"), "c": path("c"), "recordings": [],
            });
            let answer = worker.ask(&request, LIMIT).unwrap();
            assert_eq!(answer.value["ok"], true, "{name}, {is_module}: {}", answer.value);
            for option in ["set_option warningAsError true in\n", "#guard_msgs in\n"] {
                let file = format!("{head}import Mathlib\n\n{option}{text}");
                std::fs::write(path("lean"), &file).unwrap();
                request["text"] = file.into();
                let answer = worker.ask(&request, LIMIT).unwrap();
                assert_eq!(answer.value["needsLean"], true, "{option}: {}", answer.value);
            }
        }
    }
    std::fs::remove_dir_all(&folder).unwrap();
}

/// The list of reviewed state is about some versions of Mathlib, and has to fit for every way to import it. This needs a Lake
/// project with one of these versions, compiled: its folder has to be in `LOIAL_TEST_MATHLIB`.
#[test]
#[ignore = "needs a built worker and Mathlib"]
fn all_state_of_mathlib_was_reviewed() {
    let Some((project, lean_path)) = mathlib() else { return };
    for module in ["Mathlib", "Mathlib.Tactic"] {
        for is_module in [true, false] {
            assert_eq!(unknown_state(&project, &lean_path, module, is_module), [], "{module}, {is_module}");
        }
    }
}
