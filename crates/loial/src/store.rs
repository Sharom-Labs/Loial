//! Finished files that all worktrees of a user share.
//!
//! An entry is everything that a build has made of one file. Its name is Lake's key, which covers the text, everything that
//! the imports show, the options, and Lean, together with what Lake leaves out, such as the version of the worker. The
//! files of an entry are clones: they share their blocks with those in the worktrees, and a change of one never reaches
//! another. Where the file system can't clone, they are copies, which take room of their own. They are never hard links.
//!
//! Nothing here is believed before its hashes fit. An entry that can't be read is one that isn't there.

use crate::interface::{Inputs, Outputs, PARTS};
use crate::lake::{hash_of_file, hash_of_text};
use crate::notes::{FORMAT, Note};
use serde_json::{Value, json};
use std::fs::File;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::{Duration, SystemTime};

/// How entries are written. Another version doesn't find them.
const VERSION: u64 = 1;
/// The description of an entry, in its folder.
const ENTRY: &str = "entry";
/// The recordings of the file, if it has any.
const RECORDINGS: &str = "cbor";
/// Unless a build has written much, the store isn't searched for old entries more often than this.
const SWEEP_INTERVAL: Duration = Duration::from_secs(3600);
/// What a stopped build has left behind is deleted after this time.
const ABANDONED: Duration = Duration::from_secs(3600);
/// Nothing is added to a volume with less free space than this.
pub const FREE_BYTES: u64 = 10_000_000_000;

/// What builds do with the store.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreMode {
    /// Take finished files from there, and put new ones there.
    On,
    /// Only put new ones there: everything that this build needs is checked here.
    WriteOnly,
    Off,
}

impl StoreMode {
    pub fn from_name(name: &str) -> Result<StoreMode, String> {
        match name {
            "on" => Ok(StoreMode::On),
            "write_only" => Ok(StoreMode::WriteOnly),
            "off" => Ok(StoreMode::Off),
            _ => Err(format!("the store can be \"on\", \"write_only\", or \"off\", not {name:?}")),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            StoreMode::On => "on",
            StoreMode::WriteOnly => "write_only",
            StoreMode::Off => "off",
        }
    }
}

/// Everything that all files of a build have in common and that isn't in Lake's key.
struct Version {
    worker: String,
    key: String,
}

pub struct Store {
    folder: PathBuf,
    /// New entries are for this version.
    version: Version,
    /// Entries of these also count.
    earlier: Vec<Version>,
    limit: u64,
    written: AtomicU64,
    works: AtomicBool,
}

/// What an entry says about its file, besides the files.
pub struct Entry {
    pub outputs: Outputs,
    pub log: Vec<Value>,
    pub note: Note,
    pub has_recordings: bool,
}

/// Why an entry can't be taken.
enum Problem {
    /// The entry is wrong, or a part of it is missing.
    Damaged(String),
    /// The system can't read or clone it now.
    Unreadable,
}

impl Problem {
    fn of(name: &str, problem: &std::io::Error) -> Problem {
        match problem.kind() {
            std::io::ErrorKind::NotFound => Problem::Damaged(format!("{name} is missing")),
            _ => Problem::Unreadable,
        }
    }
}

impl From<String> for Problem {
    fn from(problem: String) -> Problem {
        Problem::Damaged(problem)
    }
}

impl From<&str> for Problem {
    fn from(problem: &str) -> Problem {
        Problem::Damaged(problem.into())
    }
}

/// The names of the files of an entry, and of a folder in which a file is built.
pub fn file_name(extension: &str) -> String {
    format!("M.{extension}")
}

fn hashes_of(outputs: &Outputs) -> Vec<(&'static str, u64)> {
    let parts = PARTS.into_iter().zip(outputs.parts.iter().copied());
    parts.chain([("ilean", outputs.ilean), ("c", outputs.c)]).collect()
}

impl Store {
    /// `current` is a version of the worker, and everything that isn't in Lake's key and that can change what a build makes.
    /// `earlier` has the same for other versions of the worker whose entries also count.
    pub fn new(folder: &Path, current: (String, Value), earlier: Vec<(String, Value)>, limit: u64) -> Store {
        let system = (std::env::consts::OS, std::env::consts::ARCH);
        let version = |(worker, version): (String, Value)| {
            let key = json!([VERSION, FORMAT, system.0, system.1, version]).to_string();
            Version { worker, key }
        };
        Store {
            folder: folder.into(),
            version: version(current),
            earlier: earlier.into_iter().map(version).collect(),
            limit,
            written: AtomicU64::new(0),
            works: AtomicBool::new(true),
        }
    }

    pub fn has_failed(&self) -> bool {
        !self.works.load(Ordering::Relaxed)
    }

    /// Where worktrees share what they have found out about axioms and `sorry` in compiled files.
    pub fn findings(&self) -> PathBuf {
        self.folder.join(format!("findings-{:016x}.json", hash_of_text(&self.version.key)))
    }

    /// `more` is what is special about the file, besides Lake's key.
    fn place(&self, version: &Version, module: &str, inputs: &Inputs, more: &str) -> PathBuf {
        let key = format!("{:016x}", inputs.hash);
        let rest = hash_of_text(&json!([version.key, module, more]).to_string());
        self.folder.join("entries").join(&key[..2]).join(format!("{key}-{rest:016x}"))
    }

    /// A new folder that no other process uses.
    fn new_folder(&self) -> std::io::Result<PathBuf> {
        static COUNT: AtomicU64 = AtomicU64::new(0);
        let new = self.folder.join("new");
        std::fs::DirBuilder::new().recursive(true).mode(0o700).create(&new)?;
        let folder = new.join(format!("{}-{}", std::process::id(), COUNT.fetch_add(1, Ordering::Relaxed)));
        // From a process that had the same number.
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir(&folder)?;
        Ok(folder)
    }

    /// Adds the files of a module that was just built. `files` finds them by their extensions. The first entry for a key
    /// stays, since both are results of the same check. Problems only mean that there is no entry.
    pub fn put(
        &self,
        module: &str,
        inputs: &Inputs,
        more: &str,
        entry: &Entry,
        files: &dyn Fn(&str) -> PathBuf,
    ) -> Result<(), String> {
        let place = self.place(&self.version, module, inputs, more);
        if !self.works.load(Ordering::Relaxed) || place.is_dir() {
            return Ok(());
        }
        let at = |problem: std::io::Error| format!("{}: {problem}", self.folder.display());
        let new = self.new_folder().map_err(at)?;
        let result = self.fill(&new, module, inputs, entry, files);
        let result = result.map_err(at).and_then(|bytes| {
            std::fs::create_dir_all(place.parent().unwrap_or(&place)).map_err(at)?;
            // From here on, others see it, complete or not at all. If one was faster, this fails, and theirs is as good.
            if std::fs::rename(&new, &place).is_ok() {
                self.written.fetch_add(bytes, Ordering::Relaxed);
            }
            Ok(())
        });
        let _ = std::fs::remove_dir_all(&new);
        if result.is_err() {
            self.works.store(false, Ordering::Relaxed);
        }
        result
    }

    fn fill(
        &self,
        new: &Path,
        module: &str,
        inputs: &Inputs,
        entry: &Entry,
        files: &dyn Fn(&str) -> PathBuf,
    ) -> std::io::Result<u64> {
        if free_bytes(new)? < FREE_BYTES {
            let least = FREE_BYTES / 1_000_000_000;
            return Err(std::io::Error::other(format!("less than {least} GB are free there")));
        }
        let mut bytes = 0;
        for (extension, _) in hashes_of(&entry.outputs) {
            let path = new.join(file_name(extension));
            clone_or_copy(&files(extension), &path)?;
            bytes += path.metadata()?.len();
        }
        let mut recordings = None;
        if entry.has_recordings {
            let path = new.join(file_name(RECORDINGS));
            clone_or_copy(&files(RECORDINGS), &path)?;
            bytes += path.metadata()?.len();
            recordings = Some(hash_of_file(&path)?);
        }
        let text = json!({
            "module": module,
            "worker": self.version.worker,
            "inputs": inputs.content(),
            "parts": entry.outputs.parts,
            "ilean": entry.outputs.ilean,
            "c": entry.outputs.c,
            "log": entry.log,
            "milliseconds": entry.note.milliseconds,
            "replayed": entry.note.replayed,
            "hasIncompleteUses": entry.note.has_incomplete_uses,
            "recordings": recordings,
        })
        .to_string();
        std::fs::write(new.join(ENTRY), format!("{:016x} {bytes}\n{text}", hash_of_text(&text)))?;
        Ok(bytes)
    }

    /// Clones the files of an entry into a folder, where they are called as in `file_name`. `None` if there is no entry. The
    /// error says why there was one that isn't usable. It is gone then.
    pub fn take(&self, module: &str, inputs: &Inputs, more: &str, folder: &Path) -> Result<Option<Entry>, String> {
        if !self.works.load(Ordering::Relaxed) {
            return Ok(None);
        }
        let versions = std::iter::once(&self.version).chain(&self.earlier);
        let mut places = versions.map(|version| (version, self.place(version, module, inputs, more)));
        let Some((version, place)) = places.find(|(_, place)| place.is_dir()) else { return Ok(None) };
        let result = self.read(&place, &version.worker, module, inputs, folder);
        if let Err(problem) = result {
            for extension in PARTS.into_iter().chain(["ilean", "c", RECORDINGS]) {
                let _ = std::fs::remove_file(folder.join(file_name(extension)));
            }
            let problem = match problem {
                Problem::Damaged(problem) if place.is_dir() => problem,
                // Another process has just removed it.
                Problem::Damaged(_) => return Ok(None),
                // That says nothing about the entry. For example, the project can be on another volume.
                Problem::Unreadable => {
                    self.works.store(false, Ordering::Relaxed);
                    return Ok(None);
                }
            };
            self.remove(&place);
            return Err(format!("an entry of the store for {module} isn't usable, and was removed: {problem}"));
        }
        // The entries that were used last stay longest.
        let used = File::options().append(true).open(place.join(ENTRY));
        let _ = used.and_then(|file| file.set_modified(SystemTime::now()));
        Ok(result.ok())
    }

    fn read(&self, place: &Path, worker: &str, module: &str, inputs: &Inputs, folder: &Path) -> Result<Entry, Problem> {
        let text = std::fs::read(place.join(ENTRY)).map_err(|problem| Problem::of("its description", &problem))?;
        let text = String::from_utf8(text).map_err(|problem| problem.to_string())?;
        let (head, text) = text.split_once('\n').ok_or("its description is incomplete")?;
        if head.split(' ').next() != Some(&format!("{:016x}", hash_of_text(text))) {
            return Err(Problem::Damaged("its description is damaged".into()));
        }
        let entry: Value = serde_json::from_str(text).map_err(|problem| problem.to_string())?;
        if entry["module"] != module || entry["inputs"] != inputs.content() {
            return Err(Problem::Damaged("it was made from something else".into()));
        }
        // Early entries only have it in their names.
        if entry["worker"].as_str().is_some_and(|name| name != worker) {
            return Err(Problem::Damaged("another version of the worker has checked it".into()));
        }
        let number = |field: &str| entry[field].as_u64().ok_or_else(|| format!("its description has no {field}"));
        let parts = entry["parts"].as_array().ok_or("its description has no parts")?;
        let parts: Option<Vec<u64>> = parts.iter().map(Value::as_u64).collect();
        let outputs = Outputs { parts: parts.ok_or("unreadable hashes")?, ilean: number("ilean")?, c: number("c")? };
        let recordings = entry["recordings"].as_u64();
        for (extension, hash) in hashes_of(&outputs).into_iter().chain(recordings.map(|hash| (RECORDINGS, hash))) {
            let path = folder.join(file_name(extension));
            let _ = std::fs::remove_file(&path);
            // What is checked is the new file, which nobody else can change.
            let found = clone_or_copy(&place.join(file_name(extension)), &path).and_then(|()| hash_of_file(&path));
            if found.map_err(|problem| Problem::of(extension, &problem))? != hash {
                return Err(Problem::Damaged(format!("{extension} is damaged")));
            }
        }
        Ok(Entry {
            outputs,
            log: entry["log"].as_array().cloned().unwrap_or_default(),
            note: Note {
                inputs: inputs.hash,
                made_by: FORMAT,
                checked_by: worker.into(),
                milliseconds: number("milliseconds")?,
                replayed: number("replayed")?,
                has_incomplete_uses: entry["hasIncompleteUses"].as_bool().ok_or("unreadable")?,
                files_read: Vec::new(),
                arguments: Vec::new(),
                fails: false,
            },
            has_recordings: recordings.is_some(),
        })
    }

    /// First out of sight for others, then deleted.
    fn remove(&self, place: &Path) {
        if let Ok(new) = self.new_folder() {
            let _ = std::fs::rename(place, new.join("old"));
            let _ = std::fs::remove_dir_all(new);
        }
    }

    /// Removes the entries that nobody has used for longest, until the others fit the limit. One process at a time does it,
    /// and not after every build.
    pub fn sweep(&self) {
        let written = self.written.swap(0, Ordering::Relaxed);
        let swept = self.folder.join("swept");
        let is_older = |path: &Path, age: Duration| {
            let time = path.metadata().and_then(|data| data.modified()).ok();
            time.is_none_or(|time| time.elapsed().is_ok_and(|elapsed| elapsed > age))
        };
        if written == 0 || written < self.limit / 10 && !is_older(&swept, SWEEP_INTERVAL) {
            return;
        }
        let Ok(lock) = File::create(self.folder.join("lock")) else { return };
        if lock.try_lock().is_err() {
            return;
        }
        for folder in folders_in(&self.folder.join("new")) {
            if is_older(&folder, ABANDONED) {
                let _ = std::fs::remove_dir_all(folder);
            }
        }
        let mut entries: Vec<(SystemTime, u64, PathBuf)> = Vec::new();
        for place in folders_in(&self.folder.join("entries")).iter().flat_map(|folder| folders_in(folder)) {
            let path = place.join(ENTRY);
            let used = path.metadata().and_then(|data| data.modified()).unwrap_or(SystemTime::UNIX_EPOCH);
            entries.push((used, bytes_of(&path).unwrap_or(0), place));
        }
        for place in surplus(entries, self.limit) {
            self.remove(&place);
        }
        let _ = std::fs::write(swept, "");
    }
}

/// The entries that have to go so that the others fit the limit: those that weren't used for longest.
fn surplus(mut entries: Vec<(SystemTime, u64, PathBuf)>, limit: u64) -> Vec<PathBuf> {
    entries.sort_unstable();
    let mut size: u64 = entries.iter().map(|(_, bytes, _)| bytes).sum();
    let is_surplus = |(_, bytes, _): &(SystemTime, u64, PathBuf)| {
        let is_over = size > limit;
        size -= bytes;
        is_over
    };
    entries.into_iter().take_while(is_surplus).map(|(_, _, place)| place).collect()
}

fn folders_in(folder: &Path) -> Vec<PathBuf> {
    let entries = std::fs::read_dir(folder).into_iter().flatten().flatten();
    entries.map(|entry| entry.path()).filter(|path| path.is_dir()).collect()
}

/// How large the files of an entry are, from the first line of its description.
fn bytes_of(description: &Path) -> Option<u64> {
    use std::io::{BufRead, BufReader};
    let mut line = String::new();
    BufReader::new(File::open(description).ok()?).read_line(&mut line).ok()?;
    line.trim_end().split(' ').nth(1)?.parse().ok()
}

fn c_path(path: &Path) -> std::io::Result<std::ffi::CString> {
    Ok(std::ffi::CString::new(path.as_os_str().as_bytes())?)
}

pub fn free_bytes(path: &Path) -> std::io::Result<u64> {
    let path = c_path(path)?;
    // SAFETY: zeros are a valid `statvfs`, and both pointers live for the whole call.
    let data = unsafe {
        let mut data: libc::statvfs = std::mem::zeroed();
        if libc::statvfs(path.as_ptr(), &mut data) != 0 {
            return Err(std::io::Error::last_os_error());
        }
        data
    };
    Ok(u64::from(data.f_bavail) * data.f_frsize as u64)
}

/// A second file with the same content. If the source is changed meanwhile, a copy can have parts of both versions. Its hash shows
/// that before anybody uses it.
fn clone_or_copy(from: &Path, to: &Path) -> std::io::Result<()> {
    clone(from, to).or_else(|_| copy(from, to))
}

fn copy(from: &Path, to: &Path) -> std::io::Result<()> {
    let mut source = File::open(from)?;
    let mut target = File::options().write(true).create_new(true).open(to)?;
    std::io::copy(&mut source, &mut target).map(|_| ())
}

/// A second file with the same content and the same blocks on the disk. An error if the file system can't do that.
#[cfg(target_os = "macos")]
fn clone(from: &Path, to: &Path) -> std::io::Result<()> {
    let (from, to) = (c_path(from)?, c_path(to)?);
    // SAFETY: both are texts that end with a zero, and live for the whole call.
    if unsafe { libc::clonefile(from.as_ptr(), to.as_ptr(), 0) } == 0 {
        Ok(())
    } else {
        Err(std::io::Error::last_os_error())
    }
}

#[cfg(target_os = "linux")]
fn clone(from: &Path, to: &Path) -> std::io::Result<()> {
    use std::os::fd::AsRawFd;
    let from = File::open(from)?;
    let target = File::options().write(true).create_new(true).open(to)?;
    // SAFETY: both files are open for the whole call.
    if unsafe { libc::ioctl(target.as_raw_fd(), libc::FICLONE as _, from.as_raw_fd()) } == 0 {
        return Ok(());
    }
    let problem = std::io::Error::last_os_error();
    let _ = std::fs::remove_file(to);
    Err(problem)
}

#[cfg(not(any(target_os = "macos", target_os = "linux")))]
fn clone(_: &Path, _: &Path) -> std::io::Result<()> {
    Err(std::io::ErrorKind::Unsupported.into())
}

#[cfg(test)]
mod tests {
    use super::{clone_or_copy, copy, surplus};
    use std::path::{Path, PathBuf};
    use std::time::{Duration, SystemTime};

    /// Without clones, the files are apart from each other, too.
    #[test]
    fn a_change_of_one_file_never_reaches_another() {
        let folder = std::env::temp_dir().join(format!("loial-copies-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let (from, to) = (folder.join("from"), folder.join("to"));
        type Way = fn(&Path, &Path) -> std::io::Result<()>;
        for way in [clone_or_copy as Way, copy] {
            std::fs::write(&from, "one").unwrap();
            way(&from, &to).unwrap();
            // Nothing is overwritten.
            assert!(way(&from, &to).is_err());
            std::fs::write(&from, "two").unwrap();
            assert_eq!(std::fs::read_to_string(&to).unwrap(), "one");
            std::fs::remove_file(&to).unwrap();
        }
        assert!(copy(&folder.join("absent"), &to).is_err() && !to.exists());
        std::fs::remove_dir_all(&folder).unwrap();
    }

    #[test]
    fn the_entries_used_longest_ago_go_first() {
        let at = |seconds: u64| SystemTime::UNIX_EPOCH + Duration::from_secs(seconds);
        let entries = [(at(3), 10, "new"), (at(1), 10, "old"), (at(2), 10, "middle")];
        let entries = entries.map(|(time, bytes, name)| (time, bytes, PathBuf::from(name)));
        assert!(surplus(entries.to_vec(), 30).is_empty());
        assert_eq!(surplus(entries.to_vec(), 29), [PathBuf::from("old")]);
        assert_eq!(surplus(entries.to_vec(), 10), ["old", "middle"].map(PathBuf::from));
        assert_eq!(surplus(entries.to_vec(), 0).len(), 3);
    }
}
