//! The files of a project as they are now, and Lake's records of the compiled files.
//!
//! Everything is compared by content. A file is read again only if the system reports another size, time, or inode.

use crate::header::{Header, parse_header};
use crate::interface::{Outputs, Record, Sorry};
use crate::lake::source_hash;
use crate::notes::{self, Faulty};
use serde_json::{Value, json};
use std::collections::HashMap;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

/// What the system says about a file without reading it. Writing to a file always changes the last two numbers.
pub type Stamp = (u64, u64, i64, i64);

pub fn stamp(path: &Path) -> Option<Stamp> {
    let data = std::fs::metadata(path).ok()?;
    Some((data.ino(), data.size(), data.ctime(), data.ctime_nsec()))
}

/// A Lean file as it is now.
#[derive(Debug)]
pub struct Source {
    pub path: PathBuf,
    /// Just before it was read.
    pub stamp: Stamp,
    /// As Lake computes it.
    pub hash: u64,
    pub bytes: u64,
    pub header: Header,
    /// Something in the text takes away what Lake's record of a compiled file would say: another file can be a part of
    /// it, or warnings about `sorry` can be switched off.
    pub hides_something: bool,
    /// The text has a word that puts in a `sorry`, or the name of the option that switches off the warning. It can be in a comment.
    pub can_hide_sorry: bool,
    /// The text has the name of the option that keeps proofs from the kernel. Nothing in the compiled file tells.
    pub names_kernel_skip: bool,
    /// The file can have a macro that includes another file wherever it is used.
    pub can_pass_on_includes: bool,
}

/// A part of the name `debug.skipKernelTC`.
pub const KERNEL_SKIP: &str = "skipKernelTC";

/// What was read from files, with their stamps.
type Known<T> = Mutex<HashMap<PathBuf, (Stamp, T)>>;

/// What was read before, with the stamp that the file had just before reading it. Threads can share it.
#[derive(Default)]
pub struct Cache {
    sources: Known<Arc<Source>>,
    records: Known<Option<Arc<Record>>>,
    /// Small files in which Lake has written down the hash of another file.
    hashes: Known<Option<Arc<str>>>,
    /// Which files of other folders with the same project don't count.
    faulty: Mutex<HashMap<PathBuf, KnownFaulty>>,
    /// How many of `records` and `hashes` were read since they were last written down.
    unwritten: AtomicUsize,
}

/// The stamps of the notes, the arguments for which it was asked, and the answer.
type KnownFaulty = ([Option<Stamp>; 2], Vec<String>, Arc<Faulty>);

/// Which version of `Cache::write` has made a file.
const FORMAT: &str = "2";
/// With fewer new ones, reading them again is cheaper than writing all of them down.
const WORTH_WRITING: usize = 200;

fn known<T: Clone>(all: &Known<T>, path: &Path, now: Stamp) -> Option<T> {
    let all = all.lock().ok()?;
    all.get(path).filter(|(then, _)| *then == now).map(|(_, value)| value.clone())
}

fn keep<T>(all: &Known<T>, path: &Path, now: Stamp, value: T) {
    if let Ok(mut all) = all.lock() {
        all.insert(path.into(), (now, value));
    }
}

/// Whether the compiled file can be silent about another file that Lean has read, or about `sorry` in an `example`. In
/// `warn.«sorry»`, the name of the option looks different.
fn hides_something(text: &str) -> bool {
    text.contains("include_str") || text.contains("warn.sorry") || text.contains("set_option") && text.contains('«')
}

fn can_hide_sorry(text: &str) -> bool {
    let is_letter = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
    let is_word = |word: &str| {
        text.match_indices(word)
            .any(|(start, _)| !text[..start].ends_with(is_letter) && !text[start + word.len()..].starts_with(is_letter))
    };
    // The first also finds `warn.sorry`.
    text.contains("sorry") || is_word("admit") || is_word("stop")
}

impl Cache {
    pub fn source(&self, path: &Path) -> Result<Arc<Source>, String> {
        let problem = |problem: &dyn std::fmt::Display| format!("{}: {problem}", path.display());
        let now = stamp(path).ok_or_else(|| problem(&"can't be read"))?;
        if let Some(source) = known(&self.sources, path, now) {
            return Ok(source);
        }
        let text = std::fs::read_to_string(path).map_err(|e| problem(&e))?;
        let header = parse_header(&text).map_err(|e| problem(&e))?;
        let source = Arc::new(Source {
            path: path.into(),
            stamp: now,
            hash: source_hash(&text),
            bytes: text.len() as u64,
            header,
            hides_something: hides_something(&text),
            can_hide_sorry: can_hide_sorry(&text),
            names_kernel_skip: text.contains(KERNEL_SKIP),
            can_pass_on_includes: text.contains("include_str")
                && ["macro", "notation", "syntax", "elab"].iter().any(|word| text.contains(word)),
        });
        keep(&self.sources, path, now, source.clone());
        Ok(source)
    }

    pub fn record(&self, path: &Path) -> Option<Arc<Record>> {
        let now = stamp(path)?;
        if let Some(record) = known(&self.records, path, now) {
            return record;
        }
        let record = Record::read(path).map(Arc::new);
        keep(&self.records, path, now, record.clone());
        self.unwritten.fetch_add(1, Ordering::Relaxed);
        record
    }
}

impl Cache {
    /// The same as `Faulty::read`.
    pub fn faulty(&self, root: &Path, arguments: &[String]) -> Arc<Faulty> {
        let now = notes::files(root).map(|path| stamp(&path));
        let known = self.faulty.lock().ok().and_then(|all| all.get(root).cloned());
        if let Some((_, _, faulty)) = known.filter(|(then, those, _)| *then == now && those == arguments) {
            return faulty;
        }
        let faulty = Arc::new(Faulty::read(root, arguments));
        if let Ok(mut all) = self.faulty.lock() {
            all.insert(root.into(), (now, arguments.to_vec(), faulty.clone()));
        }
        faulty
    }

    /// What Lake has written down as the hash of a file, if it has.
    pub fn hash_text(&self, path: &Path) -> Option<Arc<str>> {
        let now = stamp(path)?;
        if let Some(text) = known(&self.hashes, path, now) {
            return text;
        }
        let text = std::fs::read_to_string(path).ok().map(|text| Arc::from(text.trim()));
        keep(&self.hashes, path, now, text.clone());
        self.unwritten.fetch_add(1, Ordering::Relaxed);
        text
    }

    /// Takes what an earlier process has written down. Nothing in it is believed for a file with another stamp, so an old
    /// file does no harm, and one that can't be read is as good as none.
    pub fn read(path: &Path) -> Cache {
        let cache = Cache::default();
        let all: Value =
            std::fs::read(path).ok().and_then(|bytes| serde_json::from_slice(&bytes).ok()).unwrap_or_default();
        if all["format"] != FORMAT {
            return cache;
        }
        for (field, take) in [("records", take_record as fn(&Cache, &Value) -> Option<()>), ("hashes", take_hash)] {
            for entry in all[field].as_array().into_iter().flatten() {
                take(&cache, entry);
            }
        }
        cache
    }

    /// Writes down what was read, if it is worth it.
    pub fn write(&self, path: &Path) {
        if self.unwritten.load(Ordering::Relaxed) < WORTH_WRITING {
            return;
        }
        self.unwritten.store(0, Ordering::Relaxed);
        let (Ok(records), Ok(hashes)) = (self.records.lock(), self.hashes.lock()) else { return };
        let records = records.iter().filter_map(|(path, (stamp, record))| {
            let Record { inputs, outputs, sorry } = &**record.as_ref()?;
            Some(json!([
                path.to_str()?,
                stamp,
                inputs,
                outputs.parts,
                outputs.ilean,
                outputs.c,
                sorry_to_number(*sorry)
            ]))
        });
        let hashes =
            hashes.iter().filter_map(|(path, (stamp, text))| Some(json!([path.to_str()?, stamp, text.as_deref()?])));
        let all = json!({
            "format": FORMAT, "records": records.collect::<Value>(), "hashes": hashes.collect::<Value>(),
        });
        let new = path.with_extension(format!("{}.new", std::process::id()));
        let _ = path.parent().map(std::fs::create_dir_all);
        if std::fs::write(&new, all.to_string()).and_then(|()| std::fs::rename(&new, path)).is_err() {
            let _ = std::fs::remove_file(&new);
        }
    }
}

fn stamp_from_json(value: &Value) -> Option<Stamp> {
    Some((value[0].as_u64()?, value[1].as_u64()?, value[2].as_i64()?, value[3].as_i64()?))
}

fn sorry_to_number(sorry: Sorry) -> u64 {
    match sorry {
        Sorry::NotNamed => 0,
        Sorry::Named => 1,
        Sorry::MayBeHidden => 2,
    }
}

fn sorry_from_number(value: &Value) -> Option<Sorry> {
    match value.as_u64()? {
        0 => Some(Sorry::NotNamed),
        1 => Some(Sorry::Named),
        2 => Some(Sorry::MayBeHidden),
        _ => None,
    }
}

fn take_record(cache: &Cache, entry: &Value) -> Option<()> {
    let parts = entry[3].as_array()?.iter().map(Value::as_u64).collect::<Option<Vec<_>>>()?;
    let outputs = Outputs { parts, ilean: entry[4].as_u64()?, c: entry[5].as_u64()? };
    let record = Record { inputs: entry[2].as_u64()?, outputs, sorry: sorry_from_number(&entry[6])? };
    keep(&cache.records, Path::new(entry[0].as_str()?), stamp_from_json(&entry[1])?, Some(Arc::new(record)));
    Some(())
}

fn take_hash(cache: &Cache, entry: &Value) -> Option<()> {
    let text = Some(Arc::from(entry[2].as_str()?));
    keep(&cache.hashes, Path::new(entry[0].as_str()?), stamp_from_json(&entry[1])?, text);
    Some(())
}

/// Lean files below a folder of the project, as paths from its root. Like Lake, this follows links, and takes every folder below the
/// given one. In the root itself, those whose names begin with a dot aren't part of the project.
pub fn find_sources(root: &Path, folder: &Path, found: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(root.join(folder)) else { return };
    for entry in entries.flatten() {
        let name = entry.file_name();
        if folder.as_os_str().is_empty() && name.to_string_lossy().starts_with('.') {
            continue;
        }
        let path = folder.join(&name);
        let is_link = entry.file_type().is_ok_and(|kind| kind.is_symlink());
        let is_folder = if is_link { entry.path().is_dir() } else { entry.file_type().is_ok_and(|kind| kind.is_dir()) };
        if is_folder {
            // A link to a folder above would lead on forever.
            if !is_link || !leads_above(&entry.path()) {
                find_sources(root, &path, found);
            }
        } else if path.extension().is_some_and(|extension| extension == "lean") {
            found.push(path);
        }
    }
}

fn leads_above(link: &Path) -> bool {
    let place = link.parent().and_then(|folder| folder.canonicalize().ok());
    link.canonicalize().is_ok_and(|target| place.is_none_or(|place| place.starts_with(target)))
}

/// Up to three names that differ from `name` by a few letters, the closest first.
pub fn similar_names<'a>(name: &str, others: impl Iterator<Item = &'a str>) -> Vec<&'a str> {
    let wanted: Vec<char> = name.chars().collect();
    let limit = (wanted.len() / 5).clamp(1, 4);
    let mut found: Vec<(usize, &str)> = Vec::new();
    for other in others {
        let letters: Vec<char> = other.chars().collect();
        if letters.len().abs_diff(wanted.len()) <= limit {
            let distance = distance(&wanted, &letters);
            if distance <= limit {
                found.push((distance, other));
            }
        }
    }
    found.sort_unstable();
    found.into_iter().take(3).map(|(_, other)| other).collect()
}

/// How many letters have to be added, removed, or replaced.
fn distance(first: &[char], second: &[char]) -> usize {
    let mut row: Vec<usize> = (0..=second.len()).collect();
    for (line, a) in first.iter().enumerate() {
        let mut diagonal = std::mem::replace(&mut row[0], line + 1);
        for (column, b) in second.iter().enumerate() {
            let best = (diagonal + usize::from(a != b)).min(row[column] + 1).min(row[column + 1] + 1);
            diagonal = std::mem::replace(&mut row[column + 1], best);
        }
    }
    row[second.len()]
}

/// The module of a source file, from its path below the project's folder.
pub fn module_name(path: &Path) -> String {
    let stem = path.with_extension("");
    let parts = stem.iter().map(|part| {
        let part = part.to_string_lossy();
        let is_plain = part.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?'))
            && !part.starts_with(|c: char| c.is_ascii_digit());
        if is_plain { part.into_owned() } else { format!("«{part}»") }
    });
    parts.collect::<Vec<_>>().join(".")
}

#[cfg(test)]
mod tests {
    use super::{Cache, can_hide_sorry, similar_names};

    #[test]
    fn words_that_can_hide_a_sorry_are_found() {
        for text in ["set_option warn.sorry false", "warn.«sorry»", "by admit", "by\n  stop\n  simp", "·stop"] {
            assert!(can_hide_sorry(text), "{text}");
        }
        for text in ["theorem admits : True := trivial", "range.stops", "nonstop", "stop'"] {
            assert!(!can_hide_sorry(text), "{text}");
        }
    }

    #[test]
    fn what_was_written_down_counts_only_for_the_same_file() {
        let folder = std::env::temp_dir().join(format!("loial-stamps-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let (file, other, saved) = (folder.join("a.hash"), folder.join("b.hash"), folder.join("stamps.json"));
        std::fs::write(&file, "one").unwrap();
        std::fs::write(&other, "other").unwrap();
        let cache = Cache::default();
        assert_eq!(cache.hash_text(&file).as_deref(), Some("one"));
        assert_eq!(cache.hash_text(&other).as_deref(), Some("other"));
        cache.unwritten.store(super::WORTH_WRITING, super::Ordering::Relaxed);
        cache.write(&saved);
        let now = super::stamp(&other).unwrap();
        // The same length, so that only the time and the content differ.
        std::fs::write(&file, "two").unwrap();
        let cache = Cache::read(&saved);
        assert_eq!(cache.hashes.lock().unwrap().len(), 2);
        assert_eq!(super::known(&cache.hashes, &other, now).unwrap().as_deref(), Some("other"));
        assert_eq!(cache.hash_text(&file).as_deref(), Some("two"));
        std::fs::write(&saved, "{broken").unwrap();
        assert_eq!(Cache::read(&saved).hash_text(&file).as_deref(), Some("two"));
        std::fs::remove_dir_all(&folder).unwrap();
    }

    #[test]
    fn finds_misspelled_names() {
        let names = ["Small.Middle", "Small.Muddles", "Small.Leaf"];
        assert_eq!(similar_names("Small.Muddle", names.into_iter()), ["Small.Middle", "Small.Muddles"]);
        assert!(similar_names("Small.Other", names.into_iter()).is_empty());
    }
}
