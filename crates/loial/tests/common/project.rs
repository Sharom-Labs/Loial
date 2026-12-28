//! A small project in a folder of its own, in which programs run as for somebody who has just installed Loial.
#![allow(dead_code)] // No test uses all of it.

use super::settings::{end, isolated, usual_settings};
use super::worker_folder;
use serde_json::json;
use std::ffi::OsString;
use std::path::PathBuf;

/// The folder, and variables for all programs.
pub struct Project(pub PathBuf, Vec<(String, OsString)>);

impl Project {
    pub fn new(name: &str, lakefile: &str) -> Project {
        let folder = std::env::temp_dir().join(format!("loial-projects-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder).unwrap();
        let project = Project(folder.canonicalize().unwrap(), Vec::new());
        std::fs::write(project.settings(), usual_settings(&project.0, &json!({}))).unwrap();
        std::fs::copy(worker_folder().join("lean-toolchain"), project.0.join("lean-toolchain")).unwrap();
        project.write("lakefile.toml", &format!("name = \"p\"\n{lakefile}"));
        project
    }

    pub fn settings(&self) -> PathBuf {
        self.0.with_extension("settings.toml")
    }

    pub fn set(&mut self, variable: &str, value: OsString) {
        self.1.push((variable.into(), value));
    }

    pub fn write(&self, name: &str, text: &str) {
        let path = self.0.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }

    pub fn run(&self, program: &str, arguments: &[&str]) -> (i32, String) {
        let mut command = isolated(program, &self.0, &self.settings());
        command.env("LAKE_CACHE_DIR", self.0.join(".lake/artifacts")).env_remove("LAKE_ARTIFACT_CACHE");
        command
            .env("LOIAL_JOBS", "2")
            .env_remove("ELAN_TOOLCHAIN")
            .env("GIT_CEILING_DIRECTORIES", self.0.parent().unwrap());
        command.envs(self.1.iter().cloned());
        let output = command.args(arguments).output().unwrap();
        let text = String::from_utf8([output.stdout, output.stderr].concat()).unwrap();
        eprintln!("{program} {arguments:?}: {:?}\n{text}", output.status);
        (output.status.code().unwrap(), text)
    }

    /// Runs `loial` with arguments between spaces.
    pub fn expect(&self, arguments: &str, code: i32, texts: &[&str]) {
        let (found, text) = self.run(env!("CARGO_BIN_EXE_loial"), &arguments.split(' ').collect::<Vec<_>>());
        assert_eq!(found, code, "{arguments}");
        for part in texts {
            assert!(text.contains(part), "{arguments}: {part}");
        }
    }

    pub fn lake(&self, arguments: &[&str]) -> bool {
        self.run("lake", arguments).0 == 0
    }

    pub fn commit(&self) {
        let identity = ["-c", "user.name=test", "-c", "user.email=test@example.org", "commit", "-qm", "all"];
        for arguments in [&["init", "-q"][..], &["add", "-A"], &identity] {
            assert_eq!(self.run("git", arguments).0, 0);
        }
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        end(&self.0, &self.settings());
        if !std::thread::panicking() {
            let _ = std::fs::remove_dir_all(&self.0);
            let _ = std::fs::remove_file(self.settings());
        }
    }
}

pub fn library(name: &str, more: &str) -> String {
    format!("[[lean_lib]]\nname = \"{name}\"\n{more}")
}
