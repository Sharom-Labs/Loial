//! The files of a project as they are now, and the compiled files that Lake has made from them.
//!
//! Everything is compared by content. A file is read again only if the system reports another size, time, or inode.

use crate::header::{Header, parse_header};
use crate::lake::{Trace, compiled_parts, source_hash};
use crate::module_graph::relative_module_path;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// What the system says about a file without reading it. Writing to a file always changes the last two numbers.
pub type Stamp = (u64, u64, i64, i64);

pub fn stamp(path: &Path) -> Option<Stamp> {
    let data = std::fs::metadata(path).ok()?;
    Some((data.ino(), data.size(), data.ctime(), data.ctime_nsec()))
}

#[derive(Debug)]
pub struct Source {
    pub path: PathBuf,
    pub hash: u64,
    pub header: Header,
}

/// What was read before, with the stamp that the file had just before reading it.
#[derive(Default)]
pub struct Cache {
    sources: HashMap<PathBuf, (Stamp, Arc<Source>)>,
    traces: HashMap<PathBuf, (Stamp, Option<Arc<Trace>>)>,
}

impl Cache {
    pub fn source(&mut self, path: &Path) -> Result<Arc<Source>, String> {
        let problem = |problem: &dyn std::fmt::Display| format!("{}: {problem}", path.display());
        let now = stamp(path).ok_or_else(|| problem(&"can't be read"))?;
        if let Some((then, source)) = self.sources.get(path)
            && *then == now
        {
            return Ok(source.clone());
        }
        let text = std::fs::read_to_string(path).map_err(|e| problem(&e))?;
        let header = parse_header(&text).map_err(|e| problem(&e))?;
        let source = Arc::new(Source { path: path.into(), hash: source_hash(&text), header });
        self.sources.insert(path.into(), (now, source.clone()));
        Ok(source)
    }

    fn trace(&mut self, tree: &Path, module: &str) -> Option<Arc<Trace>> {
        let path = library(tree).join(relative_module_path(module, "trace"));
        let now = stamp(&path)?;
        if let Some((then, trace)) = self.traces.get(&path)
            && *then == now
        {
            return trace.clone();
        }
        let trace = Trace::read(&path, module).map(Arc::new);
        self.traces.insert(path, (now, trace.clone()));
        trace
    }
}

fn library(tree: &Path) -> PathBuf {
    tree.join(".lake/build/lib/lean")
}

/// A compiled module, and the folder in which it was built.
#[derive(Clone, Debug)]
pub struct Compiled {
    pub trace: Arc<Trace>,
    pub tree: PathBuf,
}

impl Compiled {
    /// Equal content has equal keys, wherever it was built.
    pub fn key(&self) -> String {
        self.trace.parts.iter().map(|part| format!("{part:016x}")).collect::<Vec<_>>().join("-")
    }

    pub fn paths(&self, module: &str) -> (Vec<PathBuf>, Vec<PathBuf>) {
        compiled_parts(&library(&self.tree), module)
    }
}

/// All Lean files of a project.
pub struct Project {
    pub root: PathBuf,
    pub sources: BTreeMap<String, Arc<Source>>,
    /// Every module after the modules that it imports.
    pub order: Vec<String>,
    /// Folders in which Lake has built a version of the project. The first one is preferred.
    trees: Vec<PathBuf>,
}

impl Project {
    pub fn read(root: &Path, trees: &[PathBuf], cache: &mut Cache) -> Result<Project, String> {
        let mut paths = Vec::new();
        find_sources(root, Path::new(""), &mut paths);
        let mut sources = BTreeMap::new();
        for path in paths {
            // A file that can't be read is missing then for whoever needs it.
            if let Ok(source) = cache.source(&root.join(&path)) {
                sources.insert(module_name(&path), source);
            }
        }
        let mut project = Project { root: root.into(), sources, order: Vec::new(), trees: trees.to_vec() };
        project.order = project.sorted()?;
        Ok(project)
    }

    fn sorted(&self) -> Result<Vec<String>, String> {
        let mut order = Vec::new();
        let mut done = HashSet::new();
        for start in self.sources.keys() {
            let mut open = vec![start.as_str()];
            while let Some(&module) = open.last() {
                if done.contains(module) {
                    open.pop();
                } else if let Some(next) = self.imports(module).find(|import| !done.contains(import)) {
                    if open.contains(&next) {
                        return Err(format!("import cycle through {next} and {module}"));
                    }
                    open.push(next);
                } else {
                    done.insert(module);
                    order.push(module.to_string());
                    open.pop();
                }
            }
        }
        Ok(order)
    }

    /// The imports that belong to the project.
    pub fn imports(&self, module: &str) -> impl Iterator<Item = &str> {
        let imports = self.sources.get(module).into_iter().flat_map(|source| &source.header.imports);
        imports.map(|import| import.module.as_str()).filter(|import| self.sources.contains_key(*import))
    }

    /// The module and everything of the project that it imports, directly or not.
    pub fn closure<'a>(&'a self, module: &'a str) -> HashSet<&'a str> {
        let mut seen = HashSet::from([module]);
        let mut open = vec![module];
        while let Some(module) = open.pop() {
            open.extend(self.imports(module).filter(|import| seen.insert(import)));
        }
        seen
    }

    /// Compiled versions of a module, whatever its source says now.
    pub fn compiled(&self, module: &str, cache: &mut Cache) -> Vec<Compiled> {
        let read = |tree: &PathBuf| Some(Compiled { trace: cache.trace(tree, module)?, tree: tree.clone() });
        self.trees.iter().filter_map(read).collect()
    }

    /// Looks at the sources again, and returns those that aren't the same anymore.
    pub fn changed_since(&self, modules: &HashSet<String>, cache: &mut Cache) -> Vec<String> {
        let mut changed: Vec<String> = Vec::new();
        for module in modules {
            let then = &self.sources[module];
            if !cache.source(&then.path).is_ok_and(|now| now.hash == then.hash) {
                changed.push(module.clone());
            }
        }
        changed.sort_unstable();
        changed
    }
}

fn find_sources(root: &Path, folder: &Path, found: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(root.join(folder)) else { return };
    for entry in entries.flatten() {
        let name = entry.file_name();
        if name.to_string_lossy().starts_with('.') {
            continue;
        }
        let path = folder.join(&name);
        match entry.file_type() {
            Ok(kind) if kind.is_dir() => find_sources(root, &path, found),
            Ok(kind) if kind.is_file() && path.extension().is_some_and(|extension| extension == "lean") => {
                found.push(path);
            }
            _ => {}
        }
    }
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
