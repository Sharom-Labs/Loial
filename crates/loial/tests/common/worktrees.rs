//! Small worktrees of one project.
#![allow(dead_code)] // No test uses all of it.

use super::settings;
use super::worker_folder;
use serde_json::{Value, json};
use std::path::PathBuf;
use std::process::{Command, Output};

pub const FILES: [(&str, &str); 4] = [
    ("Base", "module\n\npublic section\n\n@[expose] def three : Nat := 3\n"),
    (
        "Middle",
        "module\n\npublic import Small.Base\n\npublic section\n\ntheorem three_eq : three = 3 := by rfl\n\n\
         theorem nested (n : Nat) (h : n < n) : False := by\n  simp only [Nat.lt_irrefl] at h\n",
    ),
    ("Leaf", "module\n\nimport Small.Middle\n\ntheorem uses : three + 0 = 3 := by\n  simp [three_eq]\n"),
    ("Old", "import Small.Middle\n\ntheorem old (a b : Nat) (h : a < b) (unused : a = a) : a ≤ b := by omega\n"),
];

/// Worktrees of one project with a store of their own.
pub struct Worktrees {
    pub folder: PathBuf,
}

pub struct Worktree {
    pub folder: PathBuf,
    pub settings: PathBuf,
}

impl Worktrees {
    pub fn new(name: &str) -> Worktrees {
        // With less, Loial adds nothing to a store, and the tests would fail in ways that don't tell why.
        let free = loial::store::free_bytes(&std::env::temp_dir()).unwrap();
        let least = loial::store::FREE_BYTES;
        assert!(free >= least, "TMPDIR has {free} bytes free, and these tests need {least}: use another TMPDIR");
        let folder = std::env::temp_dir().join(format!("loial-store-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder).unwrap();
        Worktrees { folder: folder.canonicalize().unwrap() }
    }

    /// Where builds see how much memory others use.
    pub fn shares(&self) -> PathBuf {
        self.folder.join("builds")
    }

    pub fn store(&self) -> PathBuf {
        self.folder.join("store")
    }

    /// `more` is added to those that all have.
    pub fn add(&self, name: &str, more: Value) -> Worktree {
        let folder = self.folder.join(name);
        std::fs::create_dir_all(folder.join("Small")).unwrap();
        let worktree = Worktree { settings: folder.with_extension("toml"), folder };
        let mut all = json!({"store": {"mode": "on", "folder": self.store()}});
        for (table, entries) in more.as_object().unwrap() {
            for (key, value) in entries.as_object().unwrap() {
                all[table][key] = value.clone();
            }
        }
        std::fs::write(&worktree.settings, settings::settings(&self.shares(), &all)).unwrap();
        let toolchain = std::fs::read_to_string(worker_folder().join("lean-toolchain")).unwrap();
        worktree.write("lean-toolchain", &toolchain);
        worktree.write(
            "lakefile.toml",
            "name = \"small\"\ndefaultTargets = [\"Small\"]\n[leanOptions]\nweak.linter.unusedVariables = true\n\
             [[lean_lib]]\nname = \"Small\"\nglobs = [\"Small.+\"]\n",
        );
        for (name, text) in FILES {
            worktree.write_module(name, text);
        }
        worktree
    }

    pub fn entries(&self) -> Vec<PathBuf> {
        let folders =
            |folder: PathBuf| std::fs::read_dir(folder).into_iter().flatten().map(|entry| entry.unwrap().path());
        folders(self.store().join("entries")).flat_map(folders).collect()
    }

    /// The entry of a module.
    pub fn entry(&self, module: &str) -> PathBuf {
        let name = format!("\"module\":\"Small.{module}\"");
        let is_this =
            |entry: &PathBuf| std::fs::read_to_string(entry.join("entry")).is_ok_and(|text| text.contains(&name));
        let mut found = self.entries().into_iter().filter(is_this);
        let entry = found.next().unwrap();
        assert!(found.next().is_none(), "{module} has two entries");
        entry
    }

    /// Nothing is left of what was only on the way there.
    pub fn assert_tidy(&self) {
        assert_eq!(std::fs::read_dir(self.store().join("new")).unwrap().count(), 0);
    }
}

impl Drop for Worktrees {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            let _ = std::fs::remove_dir_all(&self.folder);
        }
    }
}

impl Worktree {
    pub fn write(&self, name: &str, text: &str) {
        std::fs::write(self.folder.join(name), text).unwrap();
    }

    pub fn write_module(&self, name: &str, text: &str) {
        self.write(&format!("Small/{name}.lean"), text);
    }

    pub fn command(&self, program: &str) -> Command {
        let mut command = settings::isolated(program, &self.folder, &self.settings);
        // Another cache could answer for Lake.
        command.env("LAKE_CACHE_DIR", self.folder.join(".lake/artifacts")).env_remove("LAKE_ARTIFACT_CACHE");
        command.env("LOIAL_JOBS", "2");
        command
    }

    pub fn build_command(&self, arguments: &[&str]) -> Command {
        let mut command = self.command(env!("CARGO_BIN_EXE_loial"));
        command.args(["build", "--json", "--strict"]).args(arguments);
        command
    }

    /// The exit code, the number of files that were built, and the number of those from the store.
    pub fn build(&self, arguments: &[&str]) -> (i32, u64, u64) {
        read(&self.build_command(arguments).output().unwrap()).0
    }

    pub fn compiled(&self, file: &str) -> Vec<u8> {
        std::fs::read(self.folder.join(".lake/build/lib/lean/Small").join(file)).unwrap()
    }

    /// Lake finds nothing to do, and Lean can read the files.
    pub fn assert_finished(&self) {
        let output = self.command("lake").args(["build", "--no-build"]).output().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stdout));
        let text = "import Small.Leaf\nimport Small.Old\n#check @old\n#print axioms three_eq\n";
        self.write("use.lean", text);
        let output = self.command("lake").args(["env", "lean", "use.lean"]).output().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stdout));
    }
}

impl Drop for Worktree {
    fn drop(&mut self) {
        settings::end(&self.folder, &self.settings);
    }
}

pub fn read(output: &Output) -> ((i32, u64, u64), String) {
    let text = String::from_utf8_lossy(&output.stdout).into_owned() + &String::from_utf8_lossy(&output.stderr);
    eprintln!("{text}");
    let answer: Value = serde_json::from_slice(&output.stdout).unwrap();
    let number = |field: &str| answer[field].as_u64().unwrap();
    ((output.status.code().unwrap(), number("built"), number("fromStore")), text)
}
