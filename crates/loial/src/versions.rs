//! What a file sees of its project: for each module that it imports, compiled files that belong to the sources as they
//! are now, or a version that a worker has made from them.
//!
//! One hash decides, and it is Lake's: that of the text, the options, the version of Lean, and everything that the
//! imports show, which is again one hash for each. So nothing here decides whether some change matters.

use crate::axioms::Findings;
use crate::interface::Interface;
use crate::lake::string_hash;
use crate::plan::{Module, Plan};
use serde_json::{Value, json};
use std::path::PathBuf;
use std::sync::Arc;

/// A version of a module that a worker has checked, with files like those of Lean. Proofs in it can be reused ones.
#[derive(Clone, Debug)]
pub struct Made {
    /// The hash of everything that it was made from.
    pub inputs: u64,
    /// Other files that were read, with the hashes of their content.
    pub files_read: Vec<(PathBuf, u64)>,
    /// Its own folder.
    pub folder: PathBuf,
    pub key: String,
    pub paths: Vec<PathBuf>,
    pub interface: Interface,
    /// Theorems whose proofs were taken from an earlier version. Their text wasn't run.
    pub untested: Vec<String>,
    /// Those of them that the kernel had accepted in an earlier check. It wasn't asked again.
    pub skipped: Vec<String>,
    pub findings: Findings,
    pub answer: Value,
}

impl Made {
    /// Whether the files that Lake doesn't know about are the same as at that time.
    pub fn is_current(&self) -> bool {
        self.files_read.iter().all(|(path, hash)| std::fs::read(path).is_ok_and(|bytes| string_hash(&bytes) == *hash))
    }
}

#[derive(Clone, Debug)]
pub enum Version {
    Compiled { key: String, paths: Vec<PathBuf>, parts: Vec<u64> },
    Made(Box<Made>),
}

impl Version {
    pub fn compiled(paths: Vec<PathBuf>, parts: Vec<u64>) -> Version {
        // Equal content has equal keys, wherever it was built.
        let key = parts.iter().map(|part| format!("{part:016x}")).collect::<Vec<_>>().join("-");
        Version::Compiled { key, paths, parts }
    }

    pub fn key(&self) -> &str {
        match self {
            Version::Compiled { key, .. } => key,
            Version::Made(made) => &made.key,
        }
    }

    /// The hashes of its files.
    pub fn parts(&self) -> &[u64] {
        match self {
            Version::Compiled { parts, .. } => parts,
            Version::Made(made) => &made.interface.parts,
        }
    }

    /// For the worker.
    pub fn to_json(&self) -> Value {
        let (key, paths) = match self {
            Version::Compiled { key, paths, .. } => (key, paths),
            Version::Made(made) => (&made.key, &made.paths),
        };
        source_to_json(key, paths)
    }
}

pub fn source_to_json(key: &str, paths: &[PathBuf]) -> Value {
    let (data, code) = paths.split_at(paths.len().min(3));
    json!({"key": key, "parts": data, "irParts": code})
}

/// The modules that one file of the project sees.
pub struct Seen {
    pub plan: Arc<Plan>,
    /// For each module of the plan, as far as they are known.
    pub versions: Vec<Option<Version>>,
    pub interfaces: Vec<Option<Interface>>,
}

impl Seen {
    pub fn new(plan: Arc<Plan>) -> Seen {
        let count = plan.modules.len();
        Seen { plan, versions: vec![None; count], interfaces: vec![None; count] }
    }

    pub fn module(&self, number: usize) -> &Module {
        &self.plan.modules[number]
    }

    pub fn set(&mut self, number: usize, version: Version, interface: Interface) {
        self.versions[number] = Some(version);
        self.interfaces[number] = Some(interface);
    }

    /// Those of a module's imports, direct or not, that the user can edit.
    pub fn local_imports(&self, number: usize) -> Vec<usize> {
        let mut imports: Vec<usize> = self.plan.closure(number).into_iter().collect();
        imports.retain(|&import| import != number && self.plan.is_own(import));
        imports.sort_unstable();
        imports
    }
}
