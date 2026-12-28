//! The process that stays for a project folder, and how the `loial` command talks to it.
//!
//! The command sends one line of JSON over a socket. It gets lines back, each with a `line` about what is going on, and in
//! the end one with the `reports`. If that last one is missing, there is no result, and the command does the work itself.

use crate::answer::{self, Style};
use crate::build::{self, BuildRequest, Kept, Targets};
use crate::cores::{Cores, Keeper, Rank, SharedCores, socket_in};
use crate::experiment::Recorded;
use crate::lake::hash_of_text;
use crate::machine_settings::{SERVER_VARIABLE, STORE_VARIABLE};
use crate::memory::{Pressure, own_bytes, pressure, set_spare};
use crate::pool::Pool;
use crate::project::{Cache, stamp};
use crate::service::{Asker, CheckRequest, Service};
use crate::settings::{Settings, Watched, project_root};
use crate::share::Share;
use crate::store::StoreMode;
use crate::summary::{summary_to_json, summary_to_text};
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
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, TryLockError};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

/// After this time without a request, a worker for checks ends, and what is known about a project is forgotten. In 33 hours of
/// checks in several worktrees, there were two longer pauses.
const WORKER_IDLE_LIMIT: Duration = Duration::from_secs(30 * 60);
/// While the system is short of memory, whoever is in the middle of editing should still have the open file.
const EDIT_PAUSE: Duration = Duration::from_secs(30);
/// How long a process may take to start, and to say that it has heard a request.
const START_LIMIT: Duration = Duration::from_secs(10);
const LOOK_INTERVAL: Duration = Duration::from_millis(20);
/// How often the process looks whether something isn't needed anymore.
const CARE_INTERVAL: Duration = Duration::from_secs(1);

/// How the names of processes that serve all projects begin. It is short, because the path of a socket has to be.
const SERVER: &str = "all-";
const LONGEST_SOCKET_PATH: usize = size_of::<libc::sockaddr_un>() - std::mem::offset_of!(libc::sockaddr_un, sun_path);
/// How many checks run at the same time in such a process, each with a worker of its own.
const CHECK_WORKERS: usize = 2;

/// Whether this process is one that serves all projects.
static IS_SERVER: AtomicBool = AtomicBool::new(false);
/// Whether this command does its work itself, because it can't use a resident process.
static IS_ALONE: AtomicBool = AtomicBool::new(false);

/// Where the process for a folder has its socket and its other files.
struct Place {
    /// For everything of this user. Nobody else can open it.
    folder: PathBuf,
    /// The part of the name that is the same for every version of `loial`.
    project: String,
    name: String,
}

impl Place {
    /// The place of the process that serves a project, or of the one for all projects.
    fn of(root: Option<&Path>) -> Result<Place, String> {
        let problem = |problem: std::io::Error| format!("can't name its socket: {problem}");
        let folder = private_folder(&folder_for_sockets(&std::env::temp_dir()))?;
        // A new version of `loial` starts a new process, and so does a command that would find other programs.
        let program = std::env::current_exe().map_err(problem)?;
        let hash = |value: &dyn Fn(&mut DefaultHasher)| {
            let mut hasher = DefaultHasher::new();
            value(&mut hasher);
            format!("{:016x}", hasher.finish())
        };
        let stamp = crate::project::stamp(&program);
        let (project, version) = match root {
            Some(root) => (hash(&|hasher| root.hash(hasher)), hash(&|hasher| (&stamp, environment()).hash(hasher))),
            // One with other variables is for somebody else, for example for a test.
            None => {
                (format!("{SERVER}{}", hash(&|hasher| environment().hash(hasher))), hash(&|hasher| stamp.hash(hasher)))
            }
        };
        Ok(Place { folder, name: format!("{project}-{version}"), project })
    }

    /// For a command that does its work itself. Nobody else looks there.
    fn alone() -> Result<Place, String> {
        let folder = std::env::temp_dir().join(format!("loial-alone-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&folder);
        (std::fs::DirBuilder::new().mode(0o700).create(&folder))
            .map_err(|problem| format!("can't prepare {}: {problem}", folder.display()))?;
        Ok(Place { folder, name: "alone".into(), project: "alone".into() })
    }

    /// The sockets of all processes for this project.
    fn all_sockets(&self) -> Vec<PathBuf> {
        self.sockets(&self.project)
    }

    fn sockets(&self, start: &str) -> Vec<PathBuf> {
        let is_one = |path: &PathBuf| {
            let name = path.file_name().map(|name| name.to_string_lossy()).unwrap_or_default();
            name.starts_with(start) && name.ends_with(".sock")
        };
        let entries = std::fs::read_dir(&self.folder).into_iter().flatten().flatten();
        entries.map(|entry| entry.path()).filter(is_one).collect()
    }

    /// Asks the processes that other versions of `loial` have started for this project to end as soon as they have
    /// nothing to do. Each of them can hold a lot of memory.
    fn replace_others(&self) {
        for socket in self.all_sockets() {
            if socket != self.path("sock")
                && let Ok(mut stream) = UnixStream::connect(socket)
            {
                let _ = writeln!(stream, "{}", json!({"command": "leave"}));
            }
        }
    }

    fn path(&self, extension: &str) -> PathBuf {
        self.folder.join(format!("{}.{extension}", self.name))
    }
}

/// Below the folder for temporary files, for everything of this user.
pub fn folder_of_user(temporary: &Path) -> PathBuf {
    // SAFETY: this only reads a number of the process.
    temporary.join(format!("loial-{}", unsafe { libc::getuid() }))
}

/// Makes a folder that nobody else can open.
pub fn private_folder(folder: &Path) -> Result<PathBuf, String> {
    let problem = |problem: std::io::Error| format!("can't prepare {}: {problem}", folder.display());
    match std::fs::DirBuilder::new().mode(0o700).create(folder) {
        Err(error) if error.kind() != std::io::ErrorKind::AlreadyExists => return Err(problem(error)),
        _ => {}
    }
    let data = std::fs::symlink_metadata(folder).map_err(problem)?;
    // SAFETY: as above.
    if !data.is_dir() || data.uid() != unsafe { libc::getuid() } || data.mode() & 0o077 != 0 {
        return Err(format!("{} isn't a private folder of this user", folder.display()));
    }
    Ok(folder.into())
}

/// The system refuses long paths of sockets. Then the folder is in `/tmp`, but it isn't that of commands which have their
/// temporary files there: whoever chose another folder wants to be apart from them, also for `loial stop --all`.
fn folder_for_sockets(temporary: &Path) -> PathBuf {
    let folder = folder_of_user(temporary);
    let longest = format!("{SERVER}{0:016x}-{0:016x}.sock", 0);
    if folder.join(longest).as_os_str().len() < LONGEST_SOCKET_PATH {
        return folder;
    }
    let mut name = folder_of_user(Path::new("/tmp")).into_os_string();
    name.push(format!("-{:016x}", hash_of_text(&temporary.to_string_lossy())));
    name.into()
}

fn milliseconds_since_1970() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default().as_millis() as u64
}

/// What the user wants to know about some files.
pub struct Question {
    /// Without any, everything that differs from the last commit.
    pub files: Vec<PathBuf>,
    pub limit: Duration,
    pub fresh: bool,
    pub strict: bool,
    pub importers: bool,
    pub jobs: Option<String>,
    pub style: Style,
}

/// Asks the process of the files' project, starts it if necessary, and prints the answer. Returns the exit code.
pub fn check(question: &Question) -> u8 {
    let reports = ask(question).unwrap_or_else(|reason| json!([{"result": "not checked", "reason": reason}]));
    let (text, code) = answer::render(&reports, question.style);
    // Without its output, the exit code alone could be misunderstood.
    let printed = std::io::stdout().write_all(text.as_bytes()).and_then(|()| std::io::stdout().flush());
    if printed.is_ok() { code } else { answer::NOT_CHECKED }
}

fn ask(question: &Question) -> Result<Value, String> {
    let started = milliseconds_since_1970();
    let mut files = question.files.iter().map(|file| find_file(file)).collect::<Result<Vec<_>, _>>()?;
    let here = std::env::current_dir().and_then(|here| here.canonicalize()).map_err(|problem| problem.to_string())?;
    let root = project_root(files.first().unwrap_or(&here.join("file")))?;
    if files.is_empty() {
        files = changed_files(&root)?;
        if files.is_empty() {
            return Err("no Lean file differs from the last commit; name the files to check".into());
        }
    }
    for file in &files {
        if project_root(file)? != root {
            return Err("the files belong to different projects".into());
        }
    }
    // Mistakes in the settings should show here, and not in another process.
    let settings = Settings::read(&root, question.jobs.as_deref())?;
    let request = json!({
        "command": "check", "root": root, "files": files, "limit": question.limit.as_millis() as u64, "fresh": question.fresh,
        "importers": question.importers, "strict": question.strict, "jobs": settings.jobs.count(), "started": started,
    });
    // What nothing earlier may decide has a process that no other worktree uses.
    let is_shared = settings.has_server && !question.fresh;
    request_from((!is_shared).then_some(&root), &root, &request)
}

/// Lets the process of the project build some files, and prints what comes out. Returns the exit code.
pub fn build(request: &BuildRequest, recordings: Option<&str>, here: &Path, json: bool) -> Result<u8, String> {
    let (files, since) = match &request.targets {
        Targets::Default => (Vec::new(), None),
        Targets::Files(files) => (files.iter().map(|file| find_file(file)).collect::<Result<Vec<_>, _>>()?, None),
        Targets::Since(commit) => (Vec::new(), Some(commit)),
    };
    let question = json!({
        "command": "build", "root": request.root, "targets": files, "since": since, "importers": request.importers, "fresh": request.fresh,
        "recordings": recordings, "recordingsFrom": request.recordings_from, "jobs": request.settings.jobs.count(), "here": here, "json": json,
        "store": request.settings.store.name(), "strict": request.settings.strict,
    });
    let served = (!request.settings.has_server).then_some(request.root.as_path());
    let answers = request_from(served, &request.root, &question)?;
    let (Some(text), Some(code)) = (answers[0]["text"].as_str(), answers[0]["code"].as_u64()) else {
        return Err("the answer is incomplete".into());
    };
    println!("{text}");
    u8::try_from(code).map_err(|problem| problem.to_string())
}

/// A file that a command names.
pub fn find_file(file: &Path) -> Result<PathBuf, String> {
    let found = file.canonicalize().map_err(|problem| format!("{}: {problem}", file.display()))?;
    if found.is_dir() {
        return Err(format!("{} is a folder. Name the files", file.display()));
    }
    Ok(found)
}

/// The Lean files of a project that differ from the last commit, or that Git doesn't know.
fn changed_files(root: &Path) -> Result<Vec<PathBuf>, String> {
    let git = |arguments: &[&str]| -> Result<Vec<PathBuf>, String> {
        let output = Command::new("git").args(arguments).current_dir(root).output();
        let output = output.map_err(|problem| format!("can't run git: {problem}"))?;
        if !output.status.success() {
            let problem = String::from_utf8_lossy(&output.stderr).trim().to_string();
            return Err(format!("can't ask Git what has changed: {problem}"));
        }
        let names = String::from_utf8(output.stdout).map_err(|problem| problem.to_string())?;
        Ok(names.split('\0').filter(|name| !name.is_empty()).map(|name| root.join(name)).collect())
    };
    if git(&["rev-parse", "--git-dir"]).is_err() {
        let advice = "Name the files: `loial check FILE...`. `loial build` builds the whole project";
        return Err(format!(
            "{} isn't in a Git repository, so it isn't known what has changed. {advice}",
            root.display()
        ));
    }
    // Before the first commit, everything is new.
    let has_commit = git(&["rev-parse", "--verify", "--quiet", "HEAD"]).is_ok();
    let changed = ["diff", "HEAD", "--name-only", "--diff-filter=d", "--relative", "-z", "--", "*.lean"];
    let mut files = git(if has_commit { &changed } else { &["ls-files", "-z", "--", "*.lean"] })?;
    files.extend(git(&["ls-files", "--others", "--exclude-standard", "-z", "--", "*.lean"])?);
    files.retain(|file| file.is_file());
    files.retain(|file| project_root(file).is_ok_and(|other| other == root) && !file.ends_with("lakefile.lean"));
    files.sort_unstable();
    files.dedup();
    Ok(files)
}

/// What decides which programs a process finds, and what they do. The whole `PATH` would be too much, because it often
/// differs without a consequence. What a request says by itself doesn't count either.
fn environment() -> Vec<String> {
    let folders: Vec<PathBuf> = std::env::var_os("PATH").iter().flat_map(std::env::split_paths).collect();
    let find = |name: &&str| folders.iter().map(|folder| folder.join(name)).find(|path| path.is_file());
    let programs = ["lean", "lake", "git"].map(|name| format!("{name}: {:?}", find(&name)));
    let is_relevant = |name: &str| {
        ["ELAN", "LAKE", "LEAN", "LOIAL"].iter().any(|start| name.starts_with(start))
            && ![crate::jobs::VARIABLE, SERVER_VARIABLE, STORE_VARIABLE, "LEAN_NUM_THREADS"].contains(&name)
    };
    let variables = std::env::vars_os().map(|(name, value)| (name.to_string_lossy().into_owned(), value));
    let mut found: Vec<String> = variables
        .filter(|(name, _)| is_relevant(name) || name == "HOME")
        .map(|(name, value)| format!("{name}={value:?}"))
        .collect();
    found.sort_unstable();
    found.extend(programs);
    found
}

/// Ends everything that runs for a folder. It may also be that there is nothing.
pub fn stop(root: &Path) -> Result<(), String> {
    let place = Place::of(Some(root))?;
    for socket in place.all_sockets().into_iter().chain(place.sockets(SERVER)) {
        if let Ok(stream) = UnixStream::connect(socket) {
            talk(stream, &json!({"command": "stop", "root": root})).map_err(Failure::reason)?;
        }
    }
    Ok(())
}

/// Ends the processes that serve all projects. The answer is how many there were.
pub fn stop_servers() -> Result<usize, String> {
    let place = Place::of(None)?;
    let mut count = 0;
    for socket in place.sockets(SERVER) {
        if let Ok(stream) = UnixStream::connect(socket) {
            talk(stream, &json!({"command": "stop"})).map_err(Failure::reason)?;
            count += 1;
        }
    }
    Ok(count)
}

/// Why there is no answer.
enum Failure {
    /// The process says that it can't be done.
    Problem(String),
    /// Nobody has worked on the request until the end.
    Lost(String),
    /// Nobody has even heard it.
    Unheard,
}

impl Failure {
    fn reason(self) -> String {
        match self {
            Failure::Problem(reason) | Failure::Lost(reason) => reason,
            Failure::Unheard => "it doesn't answer".into(),
        }
    }
}

/// Lets a resident process answer. If there can't be one, or if it fails, this command does the work itself, so that nobody
/// depends on it.
fn request_from(served: Option<&Path>, root: &Path, request: &Value) -> Result<Value, String> {
    let ask = || connect(served).map_err(Failure::Lost).and_then(|stream| talk(stream, request));
    let start = Instant::now();
    let mut answer = ask();
    // It can have ended at this moment, for example because there is a new version. Then the next one answers.
    if matches!(answer, Err(Failure::Unheard)) && start.elapsed() < START_LIMIT {
        answer = ask();
    }
    match answer {
        Ok(answer) => Ok(answer),
        Err(Failure::Problem(problem)) => Err(problem),
        Err(failure) => {
            let reason = failure.reason();
            let name = if served.is_some() { "background process" } else { "server" };
            eprintln!("loial: the {name} can't be used, so this command works without it: {reason}");
            answer_alone(root, request)
        }
    }
}

/// The same as in a resident process, which ends after this one request.
fn answer_alone(root: &Path, request: &Value) -> Result<Value, String> {
    IS_ALONE.store(true, Ordering::SeqCst);
    let shared = Shared::new(Place::alone()?, Some(root));
    let problem = |problem: std::io::Error| problem.to_string();
    std::fs::create_dir_all(shared.place.path("files")).map_err(problem)?;
    let (ours, theirs) = UnixStream::pair().map_err(problem)?;
    let result = std::thread::scope(|scope| {
        scope.spawn(|| std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| answer(&shared, theirs))));
        talk(ours, request).map_err(Failure::reason)
    });
    shared.stopping.store(true, Ordering::SeqCst);
    shared.end();
    let _ = std::fs::remove_dir_all(&shared.place.folder);
    result
}

fn talk(mut stream: UnixStream, request: &Value) -> Result<Value, Failure> {
    let control = stream.try_clone().map_err(|problem| Failure::Lost(problem.to_string()))?;
    // A process that stands still would let everybody wait forever. If the other end is closed already, the system refuses to
    // set a limit, but what was sent before can still be read.
    let _ = control.set_read_timeout(Some(START_LIMIT));
    writeln!(stream, "{request}").map_err(|_| Failure::Unheard)?;
    let mut was_heard = false;
    for line in BufReader::new(stream).lines().map_while(Result::ok) {
        let mut answer: Value =
            serde_json::from_str(&line).map_err(|problem| Failure::Lost(format!("unreadable answer: {problem}")))?;
        if answer["heard"] == true {
            was_heard = true;
            let _ = control.set_read_timeout(None);
            continue;
        }
        if let Some(problem) = answer["problem"].as_str() {
            return Err(Failure::Problem(problem.into()));
        }
        if let Some(reason) = answer["unable"].as_str() {
            return Err(Failure::Lost(reason.into()));
        }
        if answer["reports"].is_array() {
            return Ok(answer["reports"].take());
        }
        eprintln!("loial: {}", answer["line"].as_str().unwrap_or_default());
    }
    Err(if was_heard { Failure::Lost("it ended before its answer was complete".into()) } else { Failure::Unheard })
}

/// Finds or starts the process of one folder, or the one for all.
fn connect(served: Option<&Path>) -> Result<UnixStream, String> {
    let place = Place::of(served)?;
    let socket = place.path("sock");
    let is_there = |problem: &std::io::Error| {
        // Otherwise, the system doesn't let this command connect to anything.
        !matches!(problem.kind(), std::io::ErrorKind::NotFound | std::io::ErrorKind::ConnectionRefused)
    };
    match UnixStream::connect(&socket) {
        Ok(stream) => return Ok(stream),
        Err(problem) if is_there(&problem) => return Err(format!("can't connect to {}: {problem}", socket.display())),
        Err(_) => {}
    }
    let problem = |problem: std::io::Error| format!("can't start it in {}: {problem}", place.folder.display());
    let log_path = place.path("log");
    let log = File::create(&log_path).map_err(problem)?;
    let mut process = Command::new(std::env::current_exe().map_err(problem)?)
        .arg("serve")
        .args(served)
        // The process for all projects stays when one of them is removed.
        .current_dir(served.unwrap_or(&place.folder))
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
            Ok(stream) => {
                if served.is_none() {
                    eprintln!(
                        "loial: started a server for all worktrees. It ends by itself, or with `loial stop --all`"
                    );
                }
                return Ok(stream);
            }
            Err(error) if start.elapsed() > START_LIMIT => return Err(problem(error)),
            Err(_) => {}
        }
        // It also ends if another one was started at the same time. Then that one answers.
        if let Ok(Some(status)) = process.try_wait()
            && !status.success()
        {
            let log = std::fs::read_to_string(&log_path).unwrap_or_default();
            let reason = log.lines().last().map(|line| line.trim_start_matches("loial: ").to_string());
            return Err(reason.unwrap_or_else(|| format!("it ended with {status}")));
        }
        std::thread::sleep(LOOK_INTERVAL);
    }
}

/// Lets a check or a build take part in the common limit, if there is a server. Without one, it has only its own.
pub fn join_cores(settings: &Settings, rank: Rank) -> SharedCores {
    let most = settings.jobs.count();
    if !settings.has_server || IS_ALONE.load(Ordering::SeqCst) {
        return SharedCores::alone(most);
    }
    let place = Place::of(None).and_then(|place| {
        let is_server = IS_SERVER.load(Ordering::SeqCst);
        if is_server { Ok(place) } else { connect(None).map(|_| place) }
    });
    match place {
        Ok(place) => Cores::join(socket_in(&place.folder), rank, most),
        Err(reason) => {
            eprintln!("loial: the server can't be used, so only this command's own limit on cores counts: {reason}");
            SharedCores::alone(most)
        }
    }
}

/// What the next process wants to know about files that are still the same.
fn stamps_path(root: &Path) -> PathBuf {
    root.join(".lake/build/loial/stamps.json")
}

/// What the process has for one project.
struct Project {
    root: PathBuf,
    service: Mutex<Service>,
    /// For builds. They have a worker of their own, because it writes other files.
    kept: Mutex<Kept>,
    cache: Arc<Cache>,
    /// Requests that haven't been answered.
    requests: AtomicUsize,
    /// When the last request ended.
    last_use: Mutex<Instant>,
    is_resting: AtomicBool,
    /// Set if nobody wants the answers anymore.
    stopping: AtomicBool,
}

impl Project {
    fn is_broken(&self) -> bool {
        self.service.is_poisoned() || self.kept.is_poisoned()
    }

    fn idle_time(&self) -> Duration {
        if self.requests.load(Ordering::SeqCst) > 0 {
            return Duration::ZERO;
        }
        self.last_use.lock().map(|time| time.elapsed()).unwrap_or_default()
    }

    /// Lets the worker for builds forget what only saves time, unless it has something to do.
    fn rest(&self) {
        if let Ok(mut kept) = self.kept.try_lock() {
            kept.rest();
            // Some of the memory is free only after a moment. Nobody has to wait for that.
            drop(kept);
            std::thread::sleep(Duration::from_secs(1));
        }
        if let Ok(mut kept) = self.kept.try_lock() {
            kept.return_memory();
        }
    }

    /// Gives memory of an idle worker for builds back.
    fn free(&self, is_end: bool) {
        if is_end {
            if let Ok(mut kept) = self.kept.try_lock() {
                kept.stop_worker();
            }
        } else if !self.is_resting.swap(true, Ordering::SeqCst) {
            self.rest();
        }
    }

    /// For the end. A request that still runs notices that it is to stop.
    fn end(&self) {
        // After a failure, the worker is ended, too.
        self.service.lock().unwrap_or_else(|failed| failed.into_inner()).end();
        self.kept.lock().unwrap_or_else(|failed| failed.into_inner()).stop_worker();
    }
}

/// What the settings say about a resident process. The file can change while it runs.
struct Limits {
    /// After this time, workers forget what only saves time.
    rest: Duration,
    /// After this time without a request, workers end, and then the process.
    worker: Duration,
    idle: Duration,
    cores: usize,
    /// In bytes.
    memory: u64,
    usage_folder: Option<PathBuf>,
}

impl Limits {
    fn of(settings: &Settings, is_for_one: bool) -> Limits {
        let rest = settings.keep_ready;
        // Beside a server, the process of a folder is only for `--fresh`.
        let idle = if is_for_one && settings.has_server { rest } else { settings.stop_after_idle };
        Limits {
            rest,
            worker: idle.min(WORKER_IDLE_LIMIT),
            idle,
            cores: settings.cores,
            memory: settings.memory,
            usage_folder: settings.usage_folder.clone(),
        }
    }
}

/// What all connections share.
struct Shared {
    place: Place,
    /// The only project that this process serves, or `None` if it serves all.
    only: Option<PathBuf>,
    projects: Mutex<HashMap<PathBuf, Arc<Project>>>,
    pool: Arc<Pool>,
    /// The newest request for each file. An older one isn't of interest anymore.
    newest: Mutex<HashMap<PathBuf, u64>>,
    next_number: AtomicU64,
    connections: AtomicUsize,
    stopping: AtomicBool,
    /// Set if this process is to end after the requests that it already has.
    leaving: AtomicBool,
}

/// Runs until nobody has asked for a while, or until `stop`. Without a folder, it serves all projects.
pub fn serve(root: Option<&Path>) -> Result<(), String> {
    IS_SERVER.store(root.is_none(), Ordering::SeqCst);
    let place = Place::of(root)?;
    let problem = |problem: std::io::Error| format!("can't listen: {problem}");
    let lock = File::create(place.path("lock")).map_err(problem)?;
    let socket = place.path("sock");
    let start = Instant::now();
    while lock.try_lock().is_err() {
        // Another process is there. If it answers, two commands have started one at the same time, and one is enough.
        // Otherwise, it is about to end or to begin.
        if UnixStream::connect(&socket).is_ok() {
            return Ok(());
        }
        if start.elapsed() > START_LIMIT {
            return Err("another one is there, but it can't be reached".into());
        }
        std::thread::sleep(LOOK_INTERVAL);
    }
    let _ = std::fs::remove_file(&socket);
    let listener = UnixListener::bind(&socket).map_err(problem)?;
    listener.set_nonblocking(true).map_err(problem)?;
    let scratch = place.path("files");
    std::fs::create_dir_all(&scratch).map_err(problem)?;
    let shared = Shared::new(place, root);
    shared.place.replace_others();
    let mut last_use = Instant::now();
    // The first time comes at once.
    let mut last_care = Instant::now().checked_sub(2 * CARE_INTERVAL).unwrap_or_else(Instant::now);
    let is_caring = AtomicBool::new(false);
    let settings_root = root.unwrap_or(&shared.place.folder);
    let mut watched = Watched::new(settings_root);
    let mut limits = Limits::of(&Settings::read(settings_root, None)?, root.is_some());
    // Without a server, everybody has their own limit on memory.
    let share = limits.usage_folder.as_ref().filter(|_| root.is_none());
    let account = Mutex::new(share.and_then(|folder| Share::claim(folder, limits.memory).ok()));
    let program = std::env::current_exe().ok();
    let own_stamp = program.as_ref().map(|program| stamp(program));
    // One server keeps the account of cores for all, also if there are several versions or environments.
    let keeper = OnceLock::new();
    std::thread::scope(|scope| {
        loop {
            if let Ok((stream, _)) = listener.accept() {
                shared.connections.fetch_add(1, Ordering::SeqCst);
                let shared = &shared;
                scope.spawn(move || {
                    // The command sees a missing answer as "not checked".
                    let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| answer(shared, stream)));
                    shared.connections.fetch_sub(1, Ordering::SeqCst);
                });
                continue;
            }
            if shared.connections.load(Ordering::SeqCst) > 0 || keeper.get().is_some_and(Keeper::has_members) {
                last_use = Instant::now();
            }
            if last_care.elapsed() > CARE_INTERVAL && !is_caring.swap(true, Ordering::SeqCst) {
                last_care = Instant::now();
                if root.is_none()
                    && keeper.get().is_none()
                    && let Some(new) = Keeper::new(&shared.place.folder, limits.cores)
                {
                    let (keeper, shared) = (keeper.get_or_init(|| new), &shared);
                    scope.spawn(move || keeper.run(&|| shared.stopping.load(Ordering::SeqCst)));
                }
                // Without a command, nobody else would tell that there is a new version.
                if program.as_ref().map(|program| stamp(program)) != own_stamp {
                    shared.leaving.store(true, Ordering::SeqCst);
                }
                // With a mistake, the next command says so.
                if let Some(Ok(settings)) = watched.changed() {
                    limits = Limits::of(&settings, root.is_some());
                    if let Some(keeper) = keeper.get() {
                        keeper.set_cores(limits.cores);
                    }
                    if root.is_none() && !settings.has_server {
                        shared.leaving.store(true, Ordering::SeqCst);
                    }
                }
                let (shared, is_caring, account) = (&shared, &is_caring, &account);
                let Limits { rest, worker, memory, .. } = limits;
                scope.spawn(move || {
                    shared.pool.rest(rest, worker);
                    if let Ok(mut account) = account.lock()
                        && let Some(share) = &mut *account
                    {
                        share.set_total(memory);
                        shared.keep_to_memory(memory, share);
                    }
                    shared.care_for_projects(rest);
                    is_caring.store(false, Ordering::SeqCst);
                });
            }
            // A folder that was removed needs no process.
            let is_busy = shared.connections.load(Ordering::SeqCst) > 0;
            let is_left = shared.leaving.load(Ordering::SeqCst) && !is_busy;
            let is_gone = root.is_some_and(|root| !root.is_dir());
            if shared.stopping.load(Ordering::SeqCst) || last_use.elapsed() > limits.idle || is_left || is_gone {
                break;
            }
            std::thread::sleep(LOOK_INTERVAL);
        }
        // `stop` has removed it, and by now it can belong to the next process.
        if !shared.stopping.swap(true, Ordering::SeqCst) {
            let _ = std::fs::remove_file(&socket);
        }
    });
    shared.end();
    let _ = std::fs::remove_dir_all(&scratch);
    Ok(())
}

/// Whether this process can write the files of a project. A server can have fewer rights than the command that asks, for example
/// if it was started in a sandbox.
fn can_write(root: &Path, number: u64) -> std::io::Result<()> {
    let folder = root.join(".lake/build/loial");
    std::fs::create_dir_all(&folder)?;
    let path = folder.join(format!("rights.{}.{number}", std::process::id()));
    File::create(&path)?;
    std::fs::remove_file(path)
}

impl Shared {
    fn new(place: Place, root: Option<&Path>) -> Shared {
        Shared {
            place,
            only: root.map(PathBuf::from),
            projects: Mutex::default(),
            pool: Arc::new(Pool::new(if root.is_some() { 1 } else { CHECK_WORKERS })),
            newest: Mutex::default(),
            next_number: AtomicU64::new(0),
            connections: AtomicUsize::new(0),
            stopping: AtomicBool::new(false),
            leaving: AtomicBool::new(false),
        }
    }

    /// Ends all workers.
    fn end(&self) {
        let projects = std::mem::take(&mut *self.projects());
        projects.values().for_each(|project| project.end());
        self.pool.stop_idle(None);
    }

    fn projects(&self) -> MutexGuard<'_, HashMap<PathBuf, Arc<Project>>> {
        self.projects.lock().unwrap_or_else(|failed| failed.into_inner())
    }

    /// The project that a request is about.
    fn project(&self, request: &Value) -> Result<Arc<Project>, String> {
        let root = PathBuf::from(request["root"].as_str().ok_or("the request names no folder")?);
        if self.only.as_ref().is_some_and(|only| *only != root) {
            return Err("this process serves another folder".into());
        }
        let mut projects = self.projects();
        if let Some(project) = projects.get(&root).filter(|project| !project.stopping.load(Ordering::SeqCst)) {
            project.requests.fetch_add(1, Ordering::SeqCst);
            return Ok(project.clone());
        }
        if self.only.is_none()
            && let Ok(place) = Place::of(Some(&root))
        {
            // Older versions had a process for each folder.
            place.replace_others();
        }
        let cache = Arc::new(Cache::read(&stamps_path(&root)));
        let service = Service::new(&root, &self.place.path("files"), cache.clone(), self.pool.clone());
        let project = Arc::new(Project {
            root: root.clone(),
            service: Mutex::new(service),
            kept: Mutex::new(Kept::for_many_builds(cache.clone())),
            cache,
            requests: AtomicUsize::new(1),
            last_use: Mutex::new(Instant::now()),
            is_resting: AtomicBool::new(false),
            stopping: AtomicBool::new(false),
        });
        projects.insert(root, project.clone());
        Ok(project)
    }

    /// Ends a project's work, and the workers that nobody else uses.
    fn drop_project(&self, root: &Path) {
        let project = self.projects().remove(root);
        if let Some(project) = project {
            project.stopping.store(true, Ordering::SeqCst);
            project.end();
        }
        self.pool.stop_idle(Some(root));
    }

    /// Gives back what is idle, as long as everything that Loial runs uses too much, or the system is short of memory. First what
    /// only saves time, then whole workers.
    fn keep_to_memory(&self, total: u64, share: &mut Share) {
        let mut missing = || {
            let own = own_bytes();
            let used = own + share.used_by_others(own);
            set_spare(total, used);
            used > total
        };
        if missing() {
            let projects: Vec<Arc<Project>> = self.projects().values().cloned().collect();
            for is_end in [false, true] {
                for project in projects.iter().filter(|project| project.idle_time() > Duration::ZERO) {
                    if missing() {
                        project.free(is_end);
                    }
                }
                while missing() && self.pool.free_one(Duration::ZERO, is_end) {}
            }
        }
        let pressure = pressure();
        if pressure > Pressure::None {
            while self.pool.free_one(if pressure == Pressure::High { Duration::ZERO } else { EDIT_PAUSE }, false) {}
        }
        if pressure == Pressure::High {
            while self.pool.free_one(EDIT_PAUSE, true) {}
        }
    }

    /// Lets go of what nobody has used for a while, and of folders that are gone.
    fn care_for_projects(&self, rest: Duration) {
        let projects: Vec<Arc<Project>> = self.projects().values().cloned().collect();
        for project in projects {
            let idle = project.idle_time();
            if self.only.is_none() && (idle > WORKER_IDLE_LIMIT || !project.root.is_dir()) {
                self.drop_project(&project.root);
            } else if idle <= rest {
                project.is_resting.store(false, Ordering::SeqCst);
            } else if !project.is_resting.swap(true, Ordering::SeqCst) {
                project.rest();
            }
        }
    }
}

struct Connection<'a> {
    stream: UnixStream,
    shared: &'a Shared,
    project: Option<Arc<Project>>,
    number: u64,
    files: Vec<PathBuf>,
}

impl Connection<'_> {
    fn send(&mut self, value: &Value) {
        // If nobody listens anymore, `stop_reason` says so.
        let _ = writeln!(self.stream, "{value}");
    }

    fn is_stopped(&self) -> bool {
        self.shared.stopping.load(Ordering::SeqCst)
            || self.project.as_ref().is_some_and(|project| project.stopping.load(Ordering::SeqCst))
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
        if self.is_stopped() {
            return Some("the resident process was stopped".into());
        }
        if let Ok(newest) = self.shared.newest.lock()
            && self.files.iter().any(|file| newest.get(file).is_some_and(|number| *number > self.number))
        {
            return Some("there is a newer request for the same file".into());
        }
        self.is_gone().then(|| "nobody waits for the answer".into())
    }

    fn is_ending(&self) -> bool {
        self.is_stopped()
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
    let mut connection = Connection { stream, shared, project: None, number, files };
    connection.send(&json!({"heard": true}));
    match request["command"].as_str() {
        // Only one project, if this process has others.
        Some("stop") if shared.only.is_none() && request["root"].is_string() => {
            shared.drop_project(Path::new(request["root"].as_str().unwrap_or_default()));
            connection.send(&json!({"reports": []}));
        }
        Some("stop") => {
            // The next command has to find a new process.
            let _ = std::fs::remove_file(shared.place.path("sock"));
            shared.stopping.store(true, Ordering::SeqCst);
            connection.send(&json!({"reports": []}));
        }
        Some("leave") => shared.leaving.store(true, Ordering::SeqCst),
        Some(command @ ("build" | "check")) => {
            if let Some(root) = request["root"].as_str().filter(|_| !IS_ALONE.load(Ordering::SeqCst))
                && let Err(problem) = can_write(Path::new(root), number)
            {
                return connection.send(&json!({"unable": format!("it can't write in {root}: {problem}")}));
            }
            let project = match shared.project(&request) {
                Ok(project) => project,
                Err(problem) => return connection.send(&json!({"problem": problem})),
            };
            connection.project = Some(project.clone());
            let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                if command == "build" {
                    let connection = Mutex::new(connection);
                    let answer = match build_for(shared, &project, &request, &connection) {
                        Ok(report) => json!({"reports": [report]}),
                        Err(problem) => json!({"problem": problem}),
                    };
                    if let Ok(mut connection) = connection.lock() {
                        connection.send(&answer);
                    }
                } else {
                    let answer = match check_for(shared, &project, &request, &mut connection) {
                        Ok(reports) => json!({"reports": reports}),
                        Err(problem) => json!({"problem": problem}),
                    };
                    connection.send(&answer);
                }
                // By now, the command has its answer.
                project.cache.write(&stamps_path(&project.root));
            }));
            if let Ok(mut last_use) = project.last_use.lock() {
                *last_use = Instant::now();
            }
            project.requests.fetch_sub(1, Ordering::SeqCst);
            if project.is_broken() && !project.stopping.load(Ordering::SeqCst) {
                // The next request starts with nothing.
                shared.drop_project(&project.root);
            }
            if let Err(failure) = result {
                std::panic::resume_unwind(failure);
            }
        }
        _ => {}
    }
}

fn build_for(
    shared: &Shared,
    project: &Project,
    request: &Value,
    connection: &Mutex<Connection>,
) -> Result<Value, String> {
    let texts = |field: &str| request[field].as_array().into_iter().flatten().filter_map(|text| text.as_str());
    let jobs = request["jobs"].as_u64().ok_or("the request has no jobs")?;
    let settings = Settings::read(&project.root, Some(&jobs.to_string()))?;
    let build = BuildRequest {
        root: project.root.clone(),
        targets: match request["since"].as_str() {
            Some(commit) => Targets::Since(commit.into()),
            None => Targets::Files(texts("targets").map(PathBuf::from).collect()),
        },
        importers: request["importers"] == true,
        recordings: Recorded::choose(request["recordings"].as_str())?,
        recordings_from: request["recordingsFrom"].as_str().map(PathBuf::from),
        fresh: request["fresh"] == true,
        settings: Settings {
            strict: request["strict"] == true || settings.strict,
            // The process that asks has read its own environment, and this one may have another.
            store: StoreMode::from_name(request["store"].as_str().unwrap_or_default())?,
            ..settings
        },
    };
    let say = |line: &str| {
        if let Ok(mut connection) = connection.lock() {
            connection.say(line);
        }
    };
    let stop_reason = || connection.lock().ok().and_then(|mut connection| connection.stop_reason());
    let mut has_waited = false;
    let mut kept = loop {
        match project.kept.try_lock() {
            Ok(kept) => break kept,
            Err(TryLockError::WouldBlock) => {
                if !std::mem::replace(&mut has_waited, true) {
                    say("waiting for another build of this project");
                }
                std::thread::sleep(LOOK_INTERVAL);
                stop_reason().map_or(Ok(()), Err)?;
            }
            Err(TryLockError::Poisoned(_)) => return Err("an earlier build has failed badly".into()),
        }
    };
    let summary = build::build(&build, &mut kept, &build::Asker { say: &say, stop_reason: &stop_reason });
    // Together, the workers of a project have no more than the settings allow, as long as nothing runs. A server has a limit for
    // everything instead.
    if shared.only.is_some() {
        let limit = build.settings.memory_per_worktree;
        let own = kept.private_bytes();
        let others: u64 = shared.pool.usage().iter().map(|usage| usage.private_bytes).sum();
        if own > limit {
            kept.stop_worker();
        } else if own + others > limit {
            shared.pool.stop_idle(None);
        }
    }
    let summary = summary?;
    let here = Path::new(request["here"].as_str().unwrap_or_default());
    let text = if request["json"] == true { summary_to_json(&summary) } else { summary_to_text(&summary, here) };
    Ok(json!({"text": text, "code": summary.exit_code()}))
}

fn check_for(
    shared: &Shared,
    project: &Project,
    request: &Value,
    connection: &mut Connection,
) -> Result<Vec<Value>, String> {
    let number = |field: &str| request[field].as_u64().ok_or_else(|| format!("the request has no {field}"));
    if let Ok(mut newest) = shared.newest.lock() {
        for file in &connection.files {
            newest.insert(file.clone(), connection.number);
        }
    }
    let mut settings = Settings::read(&project.root, Some(&number("jobs")?.to_string()))?;
    // Only this request counts, and nothing that was asked before.
    settings.strict |= request["strict"] == true;
    let check = CheckRequest {
        files: connection.files.clone(),
        limit: Duration::from_millis(number("limit")?),
        fresh: request["fresh"] == true,
        importers: request["importers"] == true,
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
        match project.service.try_lock() {
            Ok(service) => break service,
            Err(TryLockError::WouldBlock) => wait(connection, "waiting: another check of this project is running")?,
            Err(TryLockError::Poisoned(_)) => return Err("an earlier check has failed badly".into()),
        }
    };
    let reports = service.check(&check, connection)?;
    Ok(reports.iter().map(|report| answer::to_json(report, &project.root)).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paths_of_sockets_are_short_enough() {
        for (length, is_kept) in [(4, true), (20, true), (200, false)] {
            let temporary = PathBuf::from(format!("/{}", "a".repeat(length)));
            let folder = folder_for_sockets(&temporary);
            assert_eq!(folder.starts_with(&temporary), is_kept, "{length}");
            assert_ne!(folder, folder_of_user(Path::new("/tmp")));
        }
        let folder = std::env::temp_dir().join(format!("loial-socket-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        // The system agrees with the number.
        let path = |length: usize| folder.join("a".repeat(length - folder.as_os_str().len() - 1));
        assert!(UnixListener::bind(path(LONGEST_SOCKET_PATH - 1)).is_ok());
        assert!(UnixListener::bind(path(LONGEST_SOCKET_PATH + 1)).is_err());
        std::fs::remove_dir_all(&folder).unwrap();
    }
}
