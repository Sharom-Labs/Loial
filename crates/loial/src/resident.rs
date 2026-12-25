//! The process that stays for a project folder, and how the `loial` command talks to it.
//!
//! The command sends one line of JSON over a socket. It gets lines back, each with a `line` to print, and in the end one
//! with the `exit` code. If that last one is missing, there is no result.

use crate::service::{Asker, CheckRequest, Service, Verdict};
use crate::settings::{Settings, project_root};
use serde_json::{Value, json};
use std::collections::HashMap;
use std::fs::File;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io::{BufRead, BufReader, Read, Write};
use std::os::unix::fs::{DirBuilderExt, MetadataExt};
use std::os::unix::net::{UnixListener, UnixStream};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Mutex, TryLockError};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const IDLE_LIMIT: Duration = Duration::from_secs(600);
const START_LIMIT: Duration = Duration::from_secs(10);
const LOOK_INTERVAL: Duration = Duration::from_millis(20);

/// Where the process for a folder has its socket and its other files.
struct Place {
    /// For everything of this user. Nobody else can open it.
    folder: PathBuf,
    name: String,
}

impl Place {
    fn of(root: &Path) -> Result<Place, String> {
        let problem = |problem: std::io::Error| format!("can't prepare a folder for sockets: {problem}");
        // SAFETY: this only reads a number of the process.
        let user = unsafe { libc::getuid() };
        let folder = std::env::temp_dir().join(format!("loial-{user}"));
        match std::fs::DirBuilder::new().mode(0o700).create(&folder) {
            Err(error) if error.kind() != std::io::ErrorKind::AlreadyExists => return Err(problem(error)),
            _ => {}
        }
        let data = std::fs::symlink_metadata(&folder).map_err(problem)?;
        if !data.is_dir() || data.uid() != user || data.mode() & 0o077 != 0 {
            return Err(format!("{} isn't a private folder of this user", folder.display()));
        }
        // A new version of `loial` starts a new process. The old one ends when it is idle.
        let program = std::env::current_exe().map_err(problem)?;
        let mut hasher = DefaultHasher::new();
        (root, crate::project::stamp(&program)).hash(&mut hasher);
        Ok(Place { folder, name: format!("{:016x}", hasher.finish()) })
    }

    fn path(&self, extension: &str) -> PathBuf {
        self.folder.join(format!("{}.{extension}", self.name))
    }
}

fn now() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default().as_millis() as u64
}

/// What the user wants to know about some files.
pub struct Question {
    pub files: Vec<PathBuf>,
    pub limit: Duration,
    pub fresh: bool,
    pub dependents: bool,
    pub jobs: Option<String>,
}

/// Asks the process of the files' project, starts it if necessary, and prints what it says. Returns the exit code.
pub fn check(question: &Question) -> Result<u8, String> {
    let started = now();
    let find = |file: &PathBuf| file.canonicalize().map_err(|problem| format!("{}: {problem}", file.display()));
    let files = question.files.iter().map(find).collect::<Result<Vec<_>, _>>()?;
    let root = project_root(files.first().ok_or("there is no file to check")?)?;
    for file in &files {
        if project_root(file)? != root {
            return Err("the files belong to different projects".into());
        }
    }
    // Mistakes in the settings should show here, and not in another process.
    let settings = Settings::read(&root, question.jobs.as_deref())?;
    let request = json!({
        "command": "check", "files": files, "limit": question.limit.as_millis() as u64, "fresh": question.fresh,
        "dependents": question.dependents, "jobs": settings.jobs.count(), "started": started,
    });
    let place = Place::of(&root)?;
    talk(connect(&place, &root)?, &request, &mut std::io::stdout())
}

/// Ends the process of a folder. It may also be that there is none.
pub fn stop(root: &Path) -> Result<(), String> {
    let place = Place::of(root)?;
    if let Ok(stream) = UnixStream::connect(place.path("sock")) {
        talk(stream, &json!({"command": "stop"}), &mut std::io::stdout())?;
    }
    Ok(())
}

fn talk(mut stream: UnixStream, request: &Value, output: &mut dyn Write) -> Result<u8, String> {
    writeln!(stream, "{request}").map_err(|problem| problem.to_string())?;
    for line in BufReader::new(stream).lines().map_while(Result::ok) {
        let answer: Value = serde_json::from_str(&line).map_err(|problem| format!("unreadable answer: {problem}"))?;
        if let Some(code) = answer["exit"].as_u64() {
            return Ok(u8::try_from(code).unwrap_or(Verdict::Incomplete.exit_code()));
        }
        let text = answer["line"].as_str().unwrap_or_default();
        writeln!(output, "{text}").and_then(|()| output.flush()).map_err(|problem| problem.to_string())?;
    }
    Err("NOT CHECKED: the process ended before its answer was complete".into())
}

fn connect(place: &Place, root: &Path) -> Result<UnixStream, String> {
    let socket = place.path("sock");
    if let Ok(stream) = UnixStream::connect(&socket) {
        return Ok(stream);
    }
    let problem = |problem: std::io::Error| format!("can't start the resident process: {problem}");
    let log = File::create(place.path("log")).map_err(problem)?;
    Command::new(std::env::current_exe().map_err(problem)?)
        .arg("serve")
        .arg(root)
        .current_dir(root)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(log)
        // Ctrl-C in the terminal ends only the command that was typed there.
        .process_group(0)
        .spawn()
        .map_err(problem)?;
    let start = Instant::now();
    loop {
        match UnixStream::connect(&socket) {
            Ok(stream) => return Ok(stream),
            Err(_) if start.elapsed() < START_LIMIT => std::thread::sleep(LOOK_INTERVAL),
            Err(error) => return Err(problem(error)),
        }
    }
}

/// What all connections share.
struct Shared {
    root: PathBuf,
    place: Place,
    service: Mutex<Service>,
    /// The newest request for each file. An older one isn't of interest anymore.
    newest: Mutex<HashMap<PathBuf, u64>>,
    next_number: AtomicU64,
    connections: AtomicUsize,
    stopping: AtomicBool,
}

/// Runs until nobody has asked for a while, or until `stop`.
pub fn serve(root: &Path) -> Result<(), String> {
    let place = Place::of(root)?;
    let problem = |problem: std::io::Error| format!("can't listen: {problem}");
    let lock = File::create(place.path("lock")).map_err(problem)?;
    if lock.try_lock().is_err() {
        // Two commands have started a process at the same time. One is enough.
        return Ok(());
    }
    let socket = place.path("sock");
    let _ = std::fs::remove_file(&socket);
    let listener = UnixListener::bind(&socket).map_err(problem)?;
    listener.set_nonblocking(true).map_err(problem)?;
    let scratch = place.path("files");
    std::fs::create_dir_all(&scratch).map_err(problem)?;
    let shared = Shared {
        root: root.into(),
        service: Mutex::new(Service::new(root, &scratch)),
        place,
        newest: Mutex::default(),
        next_number: AtomicU64::new(0),
        connections: AtomicUsize::new(0),
        stopping: AtomicBool::new(false),
    };
    let mut last_use = Instant::now();
    std::thread::scope(|scope| {
        loop {
            if let Ok((stream, _)) = listener.accept() {
                shared.connections.fetch_add(1, Ordering::SeqCst);
                let shared = &shared;
                scope.spawn(move || {
                    // The command sees a missing answer as "not checked".
                    let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| answer(shared, stream)));
                    if shared.service.is_poisoned() {
                        shared.stopping.store(true, Ordering::SeqCst);
                    }
                    shared.connections.fetch_sub(1, Ordering::SeqCst);
                });
                continue;
            }
            if shared.connections.load(Ordering::SeqCst) > 0 {
                last_use = Instant::now();
            }
            // A folder that was removed needs no process.
            let is_idle = last_use.elapsed() > IDLE_LIMIT || !root.is_dir();
            if shared.stopping.load(Ordering::SeqCst) || is_idle {
                break;
            }
            std::thread::sleep(LOOK_INTERVAL);
        }
        let _ = std::fs::remove_file(&socket);
        shared.stopping.store(true, Ordering::SeqCst);
    });
    if let Ok(mut service) = shared.service.lock() {
        service.stop_worker();
    }
    let _ = std::fs::remove_dir_all(&scratch);
    Ok(())
}

struct Connection<'a> {
    stream: UnixStream,
    shared: &'a Shared,
    number: u64,
    files: Vec<PathBuf>,
}

impl Connection<'_> {
    fn send(&mut self, value: &Value) {
        // If nobody listens anymore, `stop_reason` says so.
        let _ = writeln!(self.stream, "{value}");
    }

    fn is_gone(&mut self) -> bool {
        let _ = self.stream.set_nonblocking(true);
        let gone = matches!(self.stream.read(&mut [0]), Ok(0));
        let _ = self.stream.set_nonblocking(false);
        gone
    }
}

impl Asker for Connection<'_> {
    fn say(&mut self, line: &str) {
        self.send(&json!({"line": line}));
    }

    fn stop_reason(&mut self) -> Option<String> {
        if self.shared.stopping.load(Ordering::SeqCst) {
            return Some("the resident process was stopped".into());
        }
        if let Ok(newest) = self.shared.newest.lock()
            && self.files.iter().any(|file| newest.get(file).is_some_and(|number| *number > self.number))
        {
            return Some("there is a newer request for the same file".into());
        }
        self.is_gone().then(|| "nobody waits for the answer".into())
    }
}

fn answer(shared: &Shared, stream: UnixStream) {
    let _ = stream.set_nonblocking(false);
    let Ok(copy) = stream.try_clone() else { return };
    let mut line = String::new();
    if BufReader::new(copy).read_line(&mut line).is_err() {
        return;
    }
    let request: Value = serde_json::from_str(&line).unwrap_or_default();
    let number = shared.next_number.fetch_add(1, Ordering::SeqCst);
    let files: Vec<PathBuf> =
        request["files"].as_array().into_iter().flatten().filter_map(|file| file.as_str().map(PathBuf::from)).collect();
    let mut connection = Connection { stream, shared, number, files };
    match request["command"].as_str() {
        Some("stop") => {
            shared.stopping.store(true, Ordering::SeqCst);
            connection.send(&json!({"exit": 0}));
        }
        Some("check") => {
            let verdict = check_for(shared, &request, &mut connection).unwrap_or_else(|problem| {
                connection.say(&format!("NOT CHECKED: {problem}"));
                Verdict::Incomplete
            });
            connection.send(&json!({"exit": verdict.exit_code()}));
        }
        _ => {}
    }
}

fn check_for(shared: &Shared, request: &Value, connection: &mut Connection) -> Result<Verdict, String> {
    let number = |field: &str| request[field].as_u64().ok_or_else(|| format!("the request has no {field}"));
    if let Ok(mut newest) = shared.newest.lock() {
        for file in &connection.files {
            newest.insert(file.clone(), connection.number);
        }
    }
    let settings = Settings::read(&shared.root, Some(&number("jobs")?.to_string()))?;
    let check = CheckRequest {
        files: connection.files.clone(),
        limit: Duration::from_millis(number("limit")?),
        fresh: request["fresh"] == true,
        dependents: request["dependents"] == true,
        started: number("started")?,
        settings,
    };
    let mut has_waited = false;
    let mut wait = |connection: &mut Connection, what: &str| -> Result<(), String> {
        if !std::mem::replace(&mut has_waited, true) {
            connection.say(what);
        }
        std::thread::sleep(LOOK_INTERVAL);
        connection.stop_reason().map_or(Ok(()), Err)
    };
    let mut service = loop {
        match shared.service.try_lock() {
            Ok(service) => break service,
            Err(TryLockError::WouldBlock) => wait(connection, "waiting: another check of this project is running")?,
            Err(TryLockError::Poisoned(_)) => return Err("an earlier check has failed badly".into()),
        }
    };
    let _slot = loop {
        match busy_slot(&shared.place.folder, check.settings.busy_workers)? {
            Some(slot) => break slot,
            None => wait(connection, "waiting: as many workers are busy on this machine as the settings allow")?,
        }
    };
    Ok(service.check(&check, connection))
}

/// A file that this process has locked for as long as it is open, or `None` if others have locked all of them.
/// Without a limit, there is no file.
fn busy_slot(folder: &Path, count: u64) -> Result<Option<Option<File>>, String> {
    if count == 0 {
        return Ok(Some(None));
    }
    for number in 0..count {
        let path = folder.join(format!("busy.{number}"));
        let file = File::create(&path).map_err(|problem| format!("{}: {problem}", path.display()))?;
        if file.try_lock().is_ok() {
            return Ok(Some(Some(file)));
        }
    }
    Ok(None)
}
