//! The modules that a build needs, and which of them are finished.
//!
//! A module is finished if Lake would say so: its record names a hash of the source, of what its imports show, of the
//! options, and of the Lean version, and that hash is still the same. Times don't matter.

use crate::header::{Header, parse_header};
use crate::interface::{Inputs, Interface, PARTS, Record, locate};
use crate::lake::source_hash;
use crate::module_graph::relative_module_path;
use crate::project::similar_names;
use crate::workspace::{Library, Package, Workspace};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

pub struct Module {
    pub name: String,
    /// The number of its library.
    pub library: usize,
    pub source: PathBuf,
    pub hash: u64,
    pub bytes: u64,
    pub header: Header,
    /// For each import in the header, its number. Modules of Lean itself have none.
    pub imports: Vec<Option<usize>>,
}

/// Every module after those that it imports.
pub struct Plan {
    pub workspace: Workspace,
    pub modules: Vec<Module>,
    numbers: HashMap<String, usize>,
}

struct Source {
    hash: u64,
    bytes: u64,
    header: Header,
}

fn read_source(path: &Path) -> Result<Source, String> {
    let text = std::fs::read_to_string(path).map_err(|problem| format!("{}: {problem}", path.display()))?;
    let header = parse_header(&text).map_err(|problem| format!("{}: {problem}", path.display()))?;
    Ok(Source { hash: source_hash(&text), bytes: text.len() as u64, header })
}

/// Applies `work` to all items on several threads, and returns the results in order.
pub fn in_parallel<T: Sync, R: Send>(items: &[T], threads: usize, work: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let next = AtomicUsize::new(0);
    let done = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..threads.min(items.len()) {
            scope.spawn(|| {
                while let Some((number, item)) =
                    Some(next.fetch_add(1, Ordering::Relaxed)).and_then(|n| Some((n, items.get(n)?)))
                {
                    let result = work(item);
                    if let Ok(mut done) = done.lock() {
                        done.push((number, result));
                    }
                }
            });
        }
    });
    let mut done = done.into_inner().unwrap_or_default();
    done.sort_by_key(|(number, _)| *number);
    done.into_iter().map(|(_, result)| result).collect()
}

struct Found {
    library: usize,
    path: PathBuf,
    source: Source,
}

impl Plan {
    /// Reads the targets and everything that they import.
    pub fn read(workspace: Workspace, targets: &[String], threads: usize) -> Result<Plan, String> {
        let mut found: HashMap<String, Option<Found>> = HashMap::new();
        let mut open: Vec<(String, Option<String>)> = targets.iter().map(|target| (target.clone(), None)).collect();
        while !open.is_empty() {
            open.sort_unstable();
            open.dedup_by(|(one, _), (other, _)| one == other);
            let read = in_parallel(&open, threads, |(module, importer)| {
                let Some(library) = workspace.library_of(module) else { return Ok(None) };
                let path = workspace.libraries[library].source.join(relative_module_path(module, "lean"));
                if !path.is_file() {
                    let by = importer.as_ref().map(|importer| format!(", imported by {importer}")).unwrap_or_default();
                    let own = workspace.own_modules();
                    let similar = similar_names(module, own.iter().map(String::as_str)).join(", ");
                    let hint = if similar.is_empty() { similar } else { format!("; similar: {similar}") };
                    return Err(format!("there is no file {} for {module}{by}{hint}", path.display()));
                }
                let source = read_source(&path)?;
                Ok(Some(Found { library, path, source }))
            });
            let mut next = Vec::new();
            for ((module, importer), result) in open.into_iter().zip(read) {
                let result = result?;
                if result.is_none() && !is_part_of_lean(&workspace, &module) {
                    let by = importer.map(|importer| format!(", imported by {importer}")).unwrap_or_default();
                    return Err(format!("no package has the module {module}{by}"));
                }
                for import in result.iter().flat_map(|found| &found.source.header.imports) {
                    next.push((import.module.clone(), Some(module.clone())));
                }
                found.insert(module, result);
            }
            next.retain(|(module, _)| !found.contains_key(module));
            open = next;
        }
        let mut plan = Plan { workspace, modules: Vec::new(), numbers: HashMap::new() };
        for target in targets {
            plan.add(target, &mut found)?;
        }
        Ok(plan)
    }

    /// The modules of the project's own libraries. Imports from packages have no numbers.
    pub fn read_own(workspace: &Workspace, threads: usize) -> Result<OwnImports, String> {
        let modules = workspace.own_modules();
        let read = in_parallel(&modules, threads, |module| {
            let library = &workspace.libraries[workspace.library_of(module)?];
            let source = read_source(&library.source.join(relative_module_path(module, "lean"))).ok()?;
            Some(source.header.imports.into_iter().map(|import| import.module).collect::<Vec<_>>())
        });
        // A file that can't be read is a problem only for those that need it.
        Ok(OwnImports(modules.into_iter().zip(read).filter_map(|(module, imports)| Some((module, imports?))).collect()))
    }

    /// Adds a module after its imports.
    fn add(&mut self, target: &str, found: &mut HashMap<String, Option<Found>>) -> Result<(), String> {
        let mut open = vec![target.to_string()];
        while let Some(module) = open.last().cloned() {
            if let Some(Some(this)) = found.get(&module) {
                let is_missing = |name: &&String| matches!(found.get(*name), Some(Some(_)));
                let next = this.source.header.imports.iter().map(|import| &import.module).find(is_missing);
                if let Some(next) = next {
                    if open.contains(next) {
                        return Err(format!("import cycle through {next} and {module}"));
                    }
                    open.push(next.clone());
                    continue;
                }
            }
            if let Some(Some(Found { library, path, source })) = found.remove(&module) {
                let Source { hash, bytes, header } = source;
                let imports = header.imports.iter().map(|import| self.numbers.get(&import.module).copied()).collect();
                self.numbers.insert(module.clone(), self.modules.len());
                self.modules.push(Module { name: module, library, source: path, hash, bytes, header, imports });
            }
            open.pop();
        }
        Ok(())
    }

    pub fn find(&self, module: &str) -> Option<usize> {
        self.numbers.get(module).copied()
    }

    pub fn library(&self, module: usize) -> &Library {
        &self.workspace.libraries[self.modules[module].library]
    }

    pub fn package(&self, module: usize) -> &Package {
        &self.workspace.packages[self.library(module).package]
    }

    pub fn is_own(&self, module: usize) -> bool {
        self.library(module).package == 0
    }

    /// A path below the package's folder of compiled files.
    pub fn compiled_path(&self, module: usize, extension: &str) -> PathBuf {
        self.package(module).compiled.join(relative_module_path(&self.modules[module].name, extension))
    }

    /// Where Lake wants the C file.
    pub fn code_path(&self, module: usize) -> PathBuf {
        self.package(module).code.join(relative_module_path(&self.modules[module].name, "c"))
    }

    /// `None` as long as an import isn't finished.
    pub fn inputs(&self, module: usize, interfaces: &[Option<Interface>]) -> Option<Inputs> {
        let Module { name, source, hash, header, imports, .. } = &self.modules[module];
        let mut seen = Vec::new();
        for (import, number) in header.imports.iter().zip(imports) {
            if let Some(number) = number {
                seen.push((import, interfaces[*number].as_ref()?));
            }
        }
        Some(Inputs::new(&self.workspace, self.library(module), name, (source, *hash), header, &seen))
    }

    pub fn record(&self, module: usize) -> Option<Record> {
        Record::read(&self.compiled_path(module, "trace"))
    }

    /// The compiled files that a record names, for data and for running code. `None` if one is missing.
    pub fn locate(&self, module: usize, record: &Record) -> Option<Vec<PathBuf>> {
        let folder = &self.package(module).compiled;
        let name = &self.modules[module].name;
        let locate =
            |(hash, extension): (&u64, &str)| locate(folder, &self.workspace.artifacts, name, extension, *hash);
        record.outputs.parts.iter().zip(PARTS).map(locate).collect()
    }
}

/// The imports of each module of the project.
pub struct OwnImports(Vec<(String, Vec<String>)>);

impl OwnImports {
    /// The modules, and everything that imports one of them, directly or not.
    pub fn with_importers(&self, modules: Vec<String>) -> Vec<String> {
        let mut importers: HashMap<&str, Vec<&str>> = HashMap::new();
        for (module, imports) in &self.0 {
            for import in imports {
                importers.entry(import).or_default().push(module);
            }
        }
        let mut found = modules;
        let mut seen: HashSet<String> = found.iter().cloned().collect();
        let mut place = 0;
        while let Some(module) = found.get(place) {
            let next = importers.get(module.as_str()).into_iter().flatten().map(|name| name.to_string());
            let next: Vec<String> = next.filter(|name| seen.insert(name.clone())).collect();
            found.extend(next);
            place += 1;
        }
        found
    }
}

fn is_part_of_lean(workspace: &Workspace, module: &str) -> bool {
    let path = relative_module_path(module, "olean");
    ["lib/lean", "lib/lean/lake"].iter().any(|folder| workspace.system_root.join(folder).join(&path).is_file())
}
