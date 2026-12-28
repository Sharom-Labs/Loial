//! What isn't proved: axioms besides those of Lean's library, and `sorry`.
//!
//! What a theorem rests on is known only where it is checked. For compiled files, it is enough to know which axioms each
//! file declares, and where `sorry` stands itself: whatever rests on one of them has such a file among its imports.

use crate::lake::hash_of_text;
use crate::plan::in_parallel;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// Declarations with the additional axioms that they rest on.
pub type Findings = Vec<(String, Vec<String>)>;

pub fn findings_from_json(list: &Value) -> Findings {
    let texts = |list: &Value| -> Vec<String> {
        list.as_array().into_iter().flatten().filter_map(|text| text.as_str().map(String::from)).collect()
    };
    let entry = |entry: &Value| Some((entry[0].as_str()?.to_string(), texts(&entry[1])));
    list.as_array().into_iter().flatten().filter_map(entry).collect()
}

/// Why something doesn't count as proved. The project's settings can allow some axioms, but never `sorry`.
pub fn refusal(findings: &Findings, allowed: &[String]) -> Option<String> {
    let is_open = |axiom: &String| axiom == "sorryAx";
    let open: Vec<&str> =
        findings.iter().filter(|(_, axioms)| axioms.iter().any(is_open)).map(|(name, _)| name.as_str()).collect();
    if !open.is_empty() {
        return Some(format!("`sorry` in {}", some_of(&open)));
    }
    let is_allowed = |axiom: &String| {
        let fits = |pattern: &String| match pattern.strip_suffix('*') {
            Some(start) => axiom.starts_with(start),
            None => axiom == pattern,
        };
        allowed.iter().any(fits)
    };
    let mut others = Vec::new();
    for (name, axioms) in findings {
        let axioms: Vec<&str> = axioms.iter().filter(|axiom| !is_allowed(axiom)).map(String::as_str).collect();
        if !axioms.is_empty() {
            others.push(format!("{name} ({})", axioms.join(", ")));
        }
    }
    let others: Vec<&str> = others.iter().map(String::as_str).collect();
    (!others.is_empty()).then(|| {
        format!("rests on additional axioms: {}. `allowed_axioms` in loial.toml allows some.", some_of(&others))
    })
}

fn some_of(names: &[&str]) -> String {
    const SHOWN: usize = 8;
    let more = names.len().saturating_sub(SHOWN);
    let rest = if more > 0 { format!(", and {more} more") } else { String::new() };
    format!("{}{rest}", names[..names.len().min(SHOWN)].join(", "))
}

/// Findings in compiled files, by the hashes of their content. They are kept on disk.
pub struct KnownFindings {
    path: PathBuf,
    known: BTreeMap<String, Value>,
}

impl KnownFindings {
    pub fn read(path: PathBuf) -> KnownFindings {
        let known = std::fs::read_to_string(&path).ok().and_then(|text| serde_json::from_str(&text).ok());
        KnownFindings { path, known: known.unwrap_or_default() }
    }

    fn key(parts: &[u64]) -> String {
        // The last part with data has everything in it.
        format!("{:016x}", parts.get(2).or(parts.first()).copied().unwrap_or_default())
    }

    pub fn get(&self, parts: &[u64]) -> Option<Findings> {
        self.known.get(&KnownFindings::key(parts)).map(findings_from_json)
    }

    pub fn add(&mut self, parts: &[u64], findings: Value) {
        self.known.insert(KnownFindings::key(parts), findings);
    }

    /// Adds what is known elsewhere about these files.
    pub fn add_known(&mut self, parts: &[Vec<u64>], others: &KnownFindings) {
        for key in parts.iter().map(|parts| KnownFindings::key(parts)) {
            if let Some(findings) = others.known.get(&key) {
                self.known.insert(key, findings.clone());
            }
        }
    }

    /// The findings that several worktrees share, in a file that begins with a checksum. Without a usable file, nothing is
    /// known.
    pub fn read_shared(path: PathBuf) -> KnownFindings {
        let text = std::fs::read_to_string(&path).unwrap_or_default();
        let known = text.split_once('\n').filter(|(hash, text)| *hash == format!("{:016x}", hash_of_text(text)));
        let known = known.and_then(|(_, text)| serde_json::from_str(text).ok());
        KnownFindings { path, known: known.unwrap_or_default() }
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
        let _ = std::fs::write(&self.path, json!(self.known).to_string());
    }
}

/// The worker's request for the files with these data parts.
pub fn request_for(files: &[Vec<PathBuf>], threads: usize) -> Value {
    // An expression can contain it only if the name is in the file. Reading bytes is faster than looking at terms.
    let has_sorry = |parts: &Vec<PathBuf>| {
        let bytes = parts.last().and_then(|path: &PathBuf| std::fs::read::<&Path>(path).ok());
        bytes.is_none_or(|bytes| memchr::memmem::find(&bytes, b"sorryAx").is_some())
    };
    let found = in_parallel(files, threads, has_sorry);
    let files: Vec<Value> = files.iter().zip(found).map(|(parts, has_sorry)| json!([parts, has_sorry])).collect();
    json!({"command": "axioms", "files": files})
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
