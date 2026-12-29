//! What isn't proved: axioms besides those of Lean's library, and `sorry`.
//!
//! What a theorem rests on is known where it is checked. For compiled files, it is enough to know which axioms each file of the
//! project declares, and which declarations name `sorry` themselves or something of a package that rests on an additional axiom.
//! Whatever else in the project rests on one has such a file among its imports. For the visible declarations of a package, Lean
//! has written down which axioms they rest on. From 4.38 on, it hasn't, so all files of packages count as a whole that declare an
//! axiom, or name `sorry` or something that rests on one.

use crate::install::worker_version;
use crate::lake::hash_of_text;
use crate::plan::in_parallel;
use memchr::memmem::Finder;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// Declarations with the additional axioms that they rest on.
pub type Findings = Vec<(String, Vec<String>)>;

/// What was found in a compiled file.
#[derive(Clone, Default)]
pub struct InFile {
    /// Declarations that bring an axiom or `sorry` into the project.
    pub own: Findings,
    /// Declarations that rest on one that none of the file's own explains. Another file of the project should.
    pub through_imports: Findings,
}

impl InFile {
    /// With those of `through_imports` that no file of the project explains. `explained` has the axioms that some file names.
    pub fn settled(self, explained: &BTreeSet<String>) -> Findings {
        let InFile { mut own, through_imports } = self;
        for (name, mut axioms) in through_imports {
            axioms.retain(|axiom| !explained.contains(axiom));
            if !axioms.is_empty() {
                own.push((name, axioms));
            }
        }
        own
    }
}

/// All axioms in some findings.
pub fn axioms_in<'a>(findings: impl Iterator<Item = &'a Findings>) -> BTreeSet<String> {
    findings.flatten().flat_map(|(_, axioms)| axioms.iter().cloned()).collect()
}

pub fn findings_from_json(list: &Value) -> Findings {
    let texts = |list: &Value| -> Vec<String> {
        list.as_array().into_iter().flatten().filter_map(|text| text.as_str().map(String::from)).collect()
    };
    let entry = |entry: &Value| Some((entry[0].as_str()?.to_string(), texts(&entry[1])));
    list.as_array().into_iter().flatten().filter_map(entry).collect()
}

/// Why something doesn't count as proved, with the names. The project's settings can allow some axioms, but never `sorry`.
pub fn refusal(findings: &Findings, allowed: &[String]) -> Option<String> {
    let is_open = |axiom: &String| axiom == "sorryAx";
    let open: Vec<&str> =
        findings.iter().filter(|(_, axioms)| axioms.iter().any(is_open)).map(|(name, _)| as_in_text(name)).collect();
    let is_allowed = |axiom: &String| {
        let fits = |pattern: &String| match pattern.strip_suffix('*') {
            Some(start) => axiom.starts_with(start),
            None => axiom == pattern,
        };
        allowed.iter().any(fits)
    };
    let mut others = Vec::new();
    for (name, axioms) in findings {
        let axioms: Vec<&str> =
            axioms.iter().filter(|axiom| !is_open(axiom) && !is_allowed(axiom)).map(String::as_str).collect();
        if !axioms.is_empty() {
            others.push(format!("{} ({})", as_in_text(name), axioms.join(", ")));
        }
    }
    let others: Vec<&str> = others.iter().map(String::as_str).collect();
    let mut reasons = Vec::new();
    if !open.is_empty() {
        reasons.push(format!("`sorry` in {}", some_of(&open)));
    }
    if !others.is_empty() {
        reasons.push(format!("additional axioms: {}. `allowed_axioms` in loial.toml allows some", some_of(&others)));
    }
    (!reasons.is_empty()).then(|| reasons.join("; "))
}

/// Without what Lean puts before a private name, such as `_private.Small.Leaf.0.last`.
fn as_in_text(name: &str) -> &str {
    let rest = name.strip_prefix("_private.").and_then(|rest| rest.split_once(".0."));
    rest.map_or(name, |(_, name)| name)
}

fn some_of(names: &[&str]) -> String {
    const SHOWN: usize = 8;
    let more = names.len().saturating_sub(SHOWN);
    let rest = if more > 0 { format!(", and {more} more") } else { String::new() };
    format!("{}{rest}", names[..names.len().min(SHOWN)].join(", "))
}

/// The file in a project that has what is known. In `axioms.json`, versions up to ce88282 have lists without some `sorry`.
pub const FILE: &str = ".lake/build/loial/findings.json";

/// A compiled file: its module, and the hashes of its data parts.
#[derive(Clone)]
pub struct CompiledFile {
    pub module: usize,
    pub parts: Vec<u64>,
}

/// Findings in compiled files, by the hashes of their content. They are kept on disk.
#[derive(Default)]
pub struct KnownFindings {
    path: PathBuf,
    known: BTreeMap<String, Value>,
    /// The declarations of packages that rest on `sorry` or an additional axiom. Mostly there are none.
    foreign: Vec<Value>,
}

impl KnownFindings {
    pub fn read(path: PathBuf) -> KnownFindings {
        let known: Option<Value> =
            std::fs::read_to_string(&path).ok().and_then(|text| serde_json::from_str(&text).ok());
        // Another version of the worker can have looked for less.
        let known = known.filter(|known| known["worker"] == worker_version());
        let known = known.and_then(|known| serde_json::from_value(known["known"].clone()).ok());
        KnownFindings { path, known: known.unwrap_or_default(), foreign: Vec::new() }
    }

    fn key(&self, parts: &[u64]) -> String {
        // The last part with data has everything in it, but it refers to names in the earlier ones.
        let everything = if self.foreign.is_empty() { json!(parts) } else { json!([parts, self.foreign]) };
        format!("{:016x}", hash_of_text(&everything.to_string()))
    }

    /// For files of packages of which all declarations count.
    fn whole_key(&self, file: &CompiledFile) -> String {
        format!("whole-{}", self.key(&file.parts))
    }

    fn package_key(file: &CompiledFile) -> String {
        // Up to 4.37, Lean's list is in the first part. Later, a proof that only another part has can change what is found.
        format!("package-{:016x}", hash_of_text(&json!(file.parts).to_string()))
    }

    /// `None` if nobody has looked. This and all below it hold for the packages of the last `set_packages`.
    pub fn get(&self, parts: &[u64]) -> Option<InFile> {
        let list = self.known.get(&self.key(parts))?;
        let (through_imports, own): (Vec<Value>, Vec<Value>) =
            list.as_array()?.iter().cloned().partition(|entry| entry[2] == true);
        let read = |list: Vec<Value>| findings_from_json(&list.into());
        Some(InFile { own: read(own), through_imports: read(through_imports) })
    }

    pub fn unknown(&self, files: &[CompiledFile]) -> Vec<CompiledFile> {
        files.iter().filter(|file| !self.known.contains_key(&self.key(&file.parts))).cloned().collect()
    }

    pub fn add(&mut self, file: &CompiledFile, findings: Value) {
        self.known.insert(self.key(&file.parts), findings);
    }

    /// Those files of packages of which nobody knows yet whether something in them rests on an axiom.
    pub fn unknown_packages(&self, files: &[CompiledFile]) -> Vec<CompiledFile> {
        files.iter().filter(|file| !self.known.contains_key(&KnownFindings::package_key(file))).cloned().collect()
    }

    pub fn add_package(&mut self, file: &CompiledFile, findings: Value) {
        self.known.insert(KnownFindings::package_key(file), findings);
    }

    /// Says which files of packages the project uses. `unknown_packages` has to be empty.
    pub fn set_packages(&mut self, files: &[CompiledFile]) {
        self.foreign.clear();
        for file in files {
            if let Some(Value::Array(found)) = self.known.get(&KnownFindings::package_key(file)) {
                self.foreign.extend(found.iter().cloned());
            }
        }
        self.sort();
    }

    fn sort(&mut self) {
        self.foreign.sort_by_cached_key(Value::to_string);
        self.foreign.dedup();
    }

    pub fn knows_whole(&self, file: &CompiledFile) -> bool {
        self.known.contains_key(&self.whole_key(file))
    }

    /// Whether something in packages rests on an additional axiom.
    pub fn has_foreign(&self) -> bool {
        !self.foreign.is_empty()
    }

    /// Whether Lean hasn't written down for all declarations of a package's file what they rest on.
    pub fn is_incomplete(&self, file: &CompiledFile) -> bool {
        self.known.get(&KnownFindings::package_key(file)).is_none_or(Value::is_null)
    }

    /// Adds all declarations of a package's file, after those of the files that it imports. If nobody has looked, `ask` does. With
    /// `only_if_named`, it is known that the file declares no axiom itself.
    pub fn add_whole(
        &mut self,
        file: &CompiledFile,
        only_if_named: bool,
        ask: &mut dyn FnMut(&Value) -> Result<Value, String>,
        paths: impl FnOnce() -> Result<Vec<PathBuf>, String>,
    ) -> Result<(), String> {
        let key = self.whole_key(file);
        let found = match self.known.get(&key) {
            Some(found) => found.clone(),
            None => {
                let paths = paths()?;
                match only_if_named && !NamesOfOpen::new(self).are_in(&paths) {
                    true => json!([]),
                    false => ask(&json!({"command": "axiomsOfPackages", "foreign": self.foreign, "wholeFile": paths}))?,
                }
            }
        };
        let list = found.as_array().ok_or("the worker's answer about a package is incomplete")?;
        self.foreign.extend(list.iter().cloned());
        self.known.insert(key, found);
        self.sort();
        Ok(())
    }

    /// Adds what is known elsewhere about these files.
    pub fn add_known(&mut self, files: &[CompiledFile], packages: &[CompiledFile], others: &KnownFindings) {
        let keys =
            files.iter().map(|file| self.key(&file.parts)).chain(packages.iter().map(KnownFindings::package_key));
        for key in keys.collect::<Vec<_>>() {
            if let Some(findings) = others.known.get(&key) {
                self.known.insert(key, findings.clone());
            }
        }
    }

    pub fn copy_to(&self, others: &mut KnownFindings, files: &[CompiledFile], packages: &[CompiledFile]) {
        let keys =
            files.iter().map(|file| self.key(&file.parts)).chain(packages.iter().map(KnownFindings::package_key));
        others.known.extend(
            keys.filter_map(|key| self.known.get_key_value(&key)).map(|(key, found)| (key.clone(), found.clone())),
        );
    }

    /// The findings that several worktrees share, in a file that begins with a checksum. Without a usable file, nothing is
    /// known.
    pub fn read_shared(path: PathBuf) -> KnownFindings {
        let text = std::fs::read_to_string(&path).unwrap_or_default();
        let known = text.split_once('\n').filter(|(hash, text)| *hash == format!("{:016x}", hash_of_text(text)));
        let known = known.and_then(|(_, text)| serde_json::from_str(text).ok());
        KnownFindings { path, known: known.unwrap_or_default(), foreign: Vec::new() }
    }

    /// If two processes do this at the same time, one of them is lost, and somebody looks again.
    pub fn write_shared(&self) {
        let text = json!(self.known).to_string();
        let new = self.path.with_extension(format!("{}.new", std::process::id()));
        let written = std::fs::write(&new, format!("{:016x}\n{text}", hash_of_text(&text)));
        if written.and_then(|()| std::fs::rename(&new, &self.path)).is_err() {
            let _ = std::fs::remove_file(new);
        }
    }

    /// Without the file, the next process looks again.
    pub fn write(&self) {
        let _ = std::fs::write(&self.path, json!({"worker": worker_version(), "known": self.known}).to_string());
    }
}

/// Searches files for the names of what isn't proved: `sorry`, and declarations of packages. Something can rest on one of them, if
/// Lean hasn't said so already, only if the name is in the file. Reading bytes is faster than looking at terms.
struct NamesOfOpen<'a> {
    searches: Vec<Finder<'a>>,
    /// Some names are only numbers.
    has_all: bool,
}

impl NamesOfOpen<'_> {
    fn new(known: &KnownFindings) -> NamesOfOpen<'_> {
        let last = |entry: &'_ Value| entry[0].as_array().and_then(|name| name.last()).is_some_and(Value::is_string);
        let mut names: BTreeSet<&str> =
            known.foreign.iter().filter_map(|entry| entry[0].as_array()?.last()?.as_str()).collect();
        names.insert("sorryAx");
        NamesOfOpen {
            searches: names.iter().map(|name| Finder::new(name.as_bytes())).collect(),
            has_all: known.foreign.iter().all(last),
        }
    }

    /// A later part refers to what is in an earlier one, so the name can be in any of them.
    fn are_in(&self, parts: &[PathBuf]) -> bool {
        let is_in = |path: &PathBuf| {
            let bytes = std::fs::read::<&Path>(path);
            bytes.map_or(true, |bytes| self.searches.iter().any(|search| search.find(&bytes).is_some()))
        };
        !self.has_all || self.searches.len() > MOST_SEARCHES || parts.is_empty() || parts.iter().any(is_in)
    }
}

/// The worker's request for files of the project with these data parts.
pub fn request_for(files: &[Vec<PathBuf>], known: &KnownFindings, threads: usize) -> Value {
    let names = NamesOfOpen::new(known);
    let found = in_parallel(files, threads, |parts: &Vec<PathBuf>| names.are_in(parts));
    let files: Vec<Value> = files.iter().zip(found).map(|(parts, looks)| json!([parts, looks])).collect();
    json!({"command": "axioms", "foreign": known.foreign, "files": files})
}

/// With more names than this, looking at all terms isn't slower.
const MOST_SEARCHES: usize = 50;

/// The worker's request for files of packages. If Lean writes down the axioms, only the first data part of each is needed.
pub fn request_for_packages(files: &[Vec<PathBuf>], writes_axioms: bool, threads: usize) -> Value {
    let nothing = KnownFindings::default();
    let names = NamesOfOpen::new(&nothing);
    let names_sorry = |parts: &Vec<PathBuf>| !writes_axioms && names.are_in(parts);
    let found = in_parallel(files, threads, names_sorry);
    let files: Vec<Value> = files.iter().zip(found).map(|(parts, names_sorry)| json!([parts, names_sorry])).collect();
    json!({"command": "axiomsOfPackages", "files": files})
}

/// What the worker has found, for each file that was asked for.
pub fn found_in(answer: &Value, count: usize) -> Result<Vec<Value>, String> {
    let found = answer["axioms"].as_array().cloned().unwrap_or_default();
    if found.len() == count { Ok(found) } else { Err("the worker's answer about axioms is incomplete".into()) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sorry_is_never_allowed() {
        let findings = |axiom: &str| vec![("a".to_string(), vec![axiom.to_string()])];
        let allowed = ["sorryAx", "wish", "native*"].map(String::from);
        assert!(refusal(&findings("sorryAx"), &allowed).is_some());
        assert!(refusal(&findings("other"), &allowed).is_some());
        assert!(refusal(&findings("wish"), &allowed).is_none());
        assert!(refusal(&findings("native.ax_1"), &allowed).is_none());
        assert!(refusal(&findings("wish.more"), &allowed).is_some());
    }
}
