//! Projects that one server serves.

#![allow(dead_code)] // Not every test needs everything.

use super::worker_folder;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Mutex, MutexGuard, PoisonError};

/// Proofs in pieces that keep a core busy for a while, and that Lean can check side by side.
fn slow_file(seed: usize) -> String {
    let mut text = String::from("module\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n");
    for number in 0..6 {
        let parts: Vec<String> = (0..6)
            .map(|piece| 800 + seed + 10 * number + piece)
            .map(|size| format!("(List.range {size}).length = {size}"))
            .collect();
        text.push_str(&format!("theorem t{number} : {} := by\n  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩\n", parts.join(" ∧ ")));
        text.push_str(&"  · decide\n".repeat(parts.len()));
    }
    text
}

/// The tests of one program look at all processes of that program, so they run one after the other.
static TURN: Mutex<()> = Mutex::new(());

/// Projects and settings of one test, with a server of its own. Paths of sockets have to be short.
pub struct Folder(pub PathBuf, #[expect(dead_code)] MutexGuard<'static, ()>);

impl Folder {
    pub fn new(name: &str) -> Folder {
        // A test that has failed is no reason for others to fail.
        let turn = TURN.lock().unwrap_or_else(PoisonError::into_inner);
        let folder = Path::new("/tmp").join(format!("loial-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        Folder(folder.canonicalize().unwrap(), turn)
    }

    pub fn add(&self, name: &str, files: usize) -> PathBuf {
        let root = self.0.join(name);
        std::fs::create_dir_all(root.join("P")).unwrap();
        std::fs::copy(worker_folder().join("lean-toolchain"), root.join("lean-toolchain")).unwrap();
        let library = "name = \"p\"\ndefaultTargets = [\"P\"]\n[[lean_lib]]\nname = \"P\"\nglobs = [\"P.+\"]\n";
        std::fs::write(root.join("lakefile.toml"), library).unwrap();
        for number in 0..files {
            std::fs::write(root.join(format!("P/F{number}.lean")), slow_file(number)).unwrap();
        }
        root
    }

    /// The files need `lean` processes: they see an initializer with a state that code can change.
    pub fn add_for_lean(&self, name: &str, files: usize) -> PathBuf {
        let root = self.add(name, files);
        std::fs::write(root.join("P/State.lean"), "initialize state : IO.Ref Nat ← IO.mkRef 0\n").unwrap();
        for number in 0..files {
            let text = slow_file(number).replacen("module\n", "import P.State\n", 1);
            std::fs::write(root.join(format!("P/F{number}.lean")), text).unwrap();
        }
        root
    }

    pub fn loial(&self, root: &Path, arguments: &[&str]) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_loial"));
        command.args(arguments).current_dir(root).env("TMPDIR", &self.0);
        command.env("LOIAL_SETTINGS", self.0.join("settings.toml")).env_remove("LOIAL_JOBS").env_remove("LOIAL_SERVER");
        command.stdout(Stdio::null()).stderr(Stdio::null());
        command
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = self.loial(&self.0, &["stop", "--all"]).status();
        if !std::thread::panicking() {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
}

pub fn pgrep(arguments: &[&str]) -> Vec<u32> {
    let output = Command::new("pgrep").args(arguments).output().unwrap();
    String::from_utf8(output.stdout).unwrap().lines().filter_map(|id| id.parse().ok()).collect()
}

/// The servers for all projects that this program runs as.
pub fn servers(program: &str) -> Vec<u32> {
    pgrep(&["-f", &format!("^{program} serve$")])
}
