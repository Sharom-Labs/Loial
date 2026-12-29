//! Talking to a resident Lean worker.
//!
//! The protocol has one JSON object per line in each direction. Answers come in any order, so each has the `id` of its
//! request. They come through a pipe of their own: on its standard output, a worker passes on whatever code in the files
//! prints, and that could look like an answer.

use crate::cores::Cores;
use crate::memory;
use crate::places::keep_to_limit;
use crate::usage::{Usage, usage_of, wait_with_usage};
use serde_json::{Value, json};
use std::ffi::CString;
use std::fs::{File, OpenOptions};
use std::io::{BufRead, BufReader, Read, Write};
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc::{Receiver, RecvTimeoutError, Sender, channel};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// Tells the worker where to send its answers.
const ANSWERS_VARIABLE: &str = "LOIAL_ANSWERS";

/// Forgetting takes well below a second.
const REST_LIMIT: Duration = Duration::from_secs(20);

pub enum Event {
    Answer(Value),
    Command(Value),
    /// Printed by code that a file runs.
    Printed(String),
    /// The worker has begun.
    Ready,
}

pub struct Answer {
    pub value: Value,
    /// Lines that were printed since the answer before, by any of the files.
    pub printed: Vec<String>,
}

impl Answer {
    pub fn id(&self) -> Option<u64> {
        self.value["id"].as_u64()
    }

    pub fn error(&self) -> Option<&str> {
        self.value["error"].as_str()
    }
}

enum Line {
    Answer(String),
    Printed(String),
    /// No more answers can come.
    End,
}

/// A pipe with a name, for as long as the worker hasn't opened it.
struct NamedPipe {
    folder: PathBuf,
}

impl NamedPipe {
    fn new() -> std::io::Result<NamedPipe> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let number = NEXT.fetch_add(1, Ordering::Relaxed);
        let folder = std::env::temp_dir().join(format!("loial-pipe-{}-{number}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        let mut builder = std::fs::DirBuilder::new();
        std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700).create(&folder)?;
        let pipe = NamedPipe { folder };
        let path = CString::new(pipe.path().as_os_str().as_bytes())?;
        // SAFETY: the path is a string that ends with a zero, and nothing keeps it.
        if unsafe { libc::mkfifo(path.as_ptr(), 0o600) } != 0 {
            return Err(std::io::Error::last_os_error());
        }
        Ok(pipe)
    }

    fn path(&self) -> PathBuf {
        self.folder.join("answers")
    }
}

impl Drop for NamedPipe {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.folder);
    }
}

/// Sends on what comes out of `input`, line by line.
fn read_lines(input: impl Read, sender: &Sender<Line>, wrap: impl Fn(String) -> Line) {
    for line in BufReader::new(input).split(b'\n').map_while(Result::ok) {
        if sender.send(wrap(String::from_utf8_lossy(&line).into_owned())).is_err() {
            break;
        }
    }
}

/// Opens both ends, so that neither side waits for the other.
fn open_both(path: &Path) -> std::io::Result<(File, File)> {
    let both = OpenOptions::new().read(true).write(true).open(path)?;
    Ok((File::open(path)?, both))
}

pub struct Worker {
    process: Child,
    input: Arc<Mutex<ChildStdin>>,
    /// What its threads keep to, if that was ever said.
    cores: Option<Arc<Mutex<Arc<Cores>>>>,
    has_ended: Arc<AtomicBool>,
    /// Only for threads that share a reference to the worker without using it.
    lines: Mutex<Receiver<Line>>,
    is_collected: bool,
}

/// `bv_decide` runs `cadical` from the folder of the program that it is in, and only Lean's own folder has it. If the link can't be
/// made, the tactic says that the program is missing.
fn add_solver(command: &Command) {
    let system_root = command.get_envs().find(|(name, _)| *name == "LEAN_SYSROOT").and_then(|(_, value)| value);
    let folder = Path::new(command.get_program()).parent();
    if let (Some(system_root), Some(folder)) = (system_root, folder) {
        let solver = Path::new(system_root).join("bin/cadical");
        if solver.exists() {
            let link = folder.join("cadical");
            if !link.exists() {
                // Lean can have been removed and installed somewhere else.
                let _ = std::fs::remove_file(&link);
                let _ = std::os::unix::fs::symlink(solver, link);
            }
        }
    }
}

impl Worker {
    pub fn start(mut command: Command) -> Result<Worker, String> {
        let program = command.get_program().to_string_lossy().into_owned();
        add_solver(&command);
        let problem = |problem: std::io::Error| format!("can't start {program}: {problem}");
        let pipe = NamedPipe::new().map_err(problem)?;
        let (answers, both) = open_both(&pipe.path()).map_err(problem)?;
        let mut process = command
            .env(ANSWERS_VARIABLE, pipe.path())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(problem)?;
        let input = process.stdin.take().expect("the input is piped");
        let output = process.stdout.take().expect("the output is piped");
        // The pipe ends when nobody can write to it anymore: neither the worker nor, until it has begun, this process.
        let starting = Arc::new(Mutex::new(Some((pipe, both))));
        let (sender, lines) = channel();
        let (printed_sender, still_starting) = (sender.clone(), starting.clone());
        std::thread::spawn(move || {
            read_lines(output, &printed_sender, Line::Printed);
            still_starting.lock().map(|mut starting| starting.take()).ok();
        });
        std::thread::spawn(move || {
            read_lines(answers, &sender, |line| {
                starting.lock().map(|mut starting| starting.take()).ok();
                Line::Answer(line)
            });
            let _ = sender.send(Line::End);
        });
        let input = Arc::new(Mutex::new(input));
        memory::add_worker(process.id());
        Ok(Worker {
            process,
            input,
            cores: None,
            has_ended: Arc::default(),
            lines: Mutex::new(lines),
            is_collected: false,
        })
    }

    /// From now on, no more threads than this are busy for longer than a moment.
    pub fn limit_threads(&mut self, limit: usize) {
        self.use_cores(Cores::alone(limit));
    }

    /// The same with a limit that changes, and that other processes share.
    pub fn use_cores(&mut self, cores: Arc<Cores>) {
        let process = self.process.id();
        self.leave_cores();
        cores.add(process);
        if let Some(own) = &self.cores {
            *own.lock().unwrap_or_else(|failed| failed.into_inner()) = cores;
            return;
        }
        let own = Arc::new(Mutex::new(cores));
        self.cores = Some(own.clone());
        let (input, has_ended) = (self.input.clone(), self.has_ended.clone());
        let limit = move || {
            let cores = own.lock().unwrap_or_else(|failed| failed.into_inner()).clone();
            cores.left_for(process)
        };
        std::thread::spawn(move || keep_to_limit(process, limit, input, has_ended));
    }

    /// Its number can belong to another process later.
    fn leave_cores(&self) {
        if let Some(cores) = &self.cores {
            cores.lock().unwrap_or_else(|failed| failed.into_inner()).remove(self.process.id());
        }
    }

    /// Sends a request, and doesn't wait. After an error here or in `receive`, the worker can't be used anymore.
    pub fn send(&mut self, request: &Value) -> Result<(), String> {
        let mut input = self.input.lock().map_err(|_| "the worker can't be used anymore")?;
        writeln!(input, "{request}").and_then(|()| input.flush()).map_err(|_| "the worker has ended".into())
    }

    /// Waits for whatever comes next. `None` if nothing came in time.
    pub fn next_event(&mut self, time_limit: Duration) -> Result<Option<Event>, String> {
        let lines = self.lines.get_mut().map_err(|_| "the worker can't be used anymore")?;
        match lines.recv_timeout(time_limit) {
            Ok(Line::Answer(line)) => {
                let value: Value =
                    serde_json::from_str(&line).map_err(|problem| format!("unreadable answer: {problem}"))?;
                Ok(match value["event"].as_str() {
                    None => Some(Event::Answer(value)),
                    Some("command") => Some(Event::Command(value)),
                    Some(_) => Some(Event::Ready),
                })
            }
            Ok(Line::Printed(line)) => Ok(Some(Event::Printed(line))),
            Ok(Line::End) | Err(RecvTimeoutError::Disconnected) => Err("the worker ended without an answer".into()),
            Err(RecvTimeoutError::Timeout) => Ok(None),
        }
    }

    /// Waits for the next answer.
    pub fn receive(&mut self, time_limit: Duration) -> Result<Answer, String> {
        let start = Instant::now();
        let mut printed = Vec::new();
        loop {
            match self.next_event(time_limit.saturating_sub(start.elapsed()))? {
                Some(Event::Answer(value)) => return Ok(Answer { value, printed }),
                Some(Event::Printed(line)) => printed.push(line),
                Some(Event::Command(_) | Event::Ready) => {}
                None => return Err("the worker didn't answer in time".into()),
            }
        }
    }

    /// Sends a request and waits for its answer, when nothing else is running.
    pub fn ask(&mut self, request: &Value, time_limit: Duration) -> Result<Answer, String> {
        self.send(request)?;
        let answer = self.receive(time_limit)?;
        match answer.error() {
            Some(problem) => Err(problem.into()),
            None => Ok(answer),
        }
    }

    /// Lets a worker that has nothing to do forget what only saves time. If that fails, it can't be used anymore.
    pub fn rest(&mut self) -> Result<(), String> {
        self.ask(&json!({"command": "rest"}), REST_LIMIT)?;
        self.return_memory()
    }

    /// Lets a worker that has nothing to do give free memory back to the system.
    pub fn return_memory(&mut self) -> Result<(), String> {
        self.ask(&json!({"command": "return memory"}), REST_LIMIT).map(|_| ())
    }

    /// From now on, it keeps no more than this for later files. It can be busy, and doesn't answer.
    pub fn limit_memory(&mut self, kept_states: usize, open_files: usize) -> Result<(), String> {
        self.send(&json!({"command": "limits", "keptStates": kept_states, "openFiles": open_files}))
    }

    pub fn process_id(&self) -> u32 {
        self.process.id()
    }

    /// What the process has used so far.
    pub fn usage(&self) -> Usage {
        usage_of(self.process.id()).unwrap_or_default()
    }

    /// Ends the worker and returns what it used. It keeps nothing that is worth saving, so it needn't end by itself.
    pub fn stop(mut self) -> Usage {
        self.has_ended.store(true, Ordering::Release);
        self.leave_cores();
        memory::remove_worker(self.process.id());
        // Linux forgets about the memory of a process as soon as it ends.
        let before = self.usage().peak_private_bytes;
        let _ = self.process.kill();
        let usage = wait_with_usage(&mut self.process);
        self.is_collected = usage.is_ok();
        let usage = usage.map(|(_, usage)| usage).unwrap_or_default();
        Usage { peak_private_bytes: usage.peak_private_bytes.max(before), ..usage }
    }
}

impl Drop for Worker {
    fn drop(&mut self) {
        self.has_ended.store(true, Ordering::Release);
        self.leave_cores();
        // Once the process is collected, its number can belong to another process.
        if !self.is_collected {
            memory::remove_worker(self.process.id());
            let _ = self.process.kill();
            let _ = self.process.wait();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Asks a shell script that reads one request and then runs `reaction`.
    fn ask_shell(reaction: &str) -> Result<Answer, String> {
        let mut command = Command::new("sh");
        command.args(["-c", &format!("read request; {reaction}")]);
        Worker::start(command)?.ask(&json!({"command": "check"}), Duration::from_millis(1500))
    }

    #[test]
    fn printed_text_is_never_an_answer() {
        let reaction = r#"echo '{"ok":true}'; sleep 0.2; echo '{"ok":false}' > "$LOIAL_ANSWERS""#;
        let answer = ask_shell(reaction).unwrap();
        assert_eq!(answer.value, json!({"ok": false}));
        assert_eq!(answer.printed, [r#"{"ok":true}"#]);
    }

    #[test]
    fn silent_and_broken_workers_are_errors() {
        let answer = |text: &str| ask_shell(&format!("echo '{text}' > \"$LOIAL_ANSWERS\"")).err().unwrap();
        assert!(ask_shell("exec sleep 5").err().unwrap().contains("in time"));
        assert!(ask_shell("exit 1").err().unwrap().contains("ended"));
        assert!(
            ask_shell(r#"exec 3> "$LOIAL_ANSWERS"; echo '{"event":"ready"}' >&3"#).err().unwrap().contains("ended")
        );
        assert!(answer(r#"{"error":"broken"}"#).contains("broken"));
        assert!(answer("nonsense").contains("unreadable"));
    }
}
