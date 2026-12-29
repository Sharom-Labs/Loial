//! The modules that a build needs, and which of them are finished.
//!
//! A module is finished if Lake would say so: its record names a hash of the source, of what its imports show, of the
//! options, and of the Lean version, and that hash is still the same. Times don't matter.

use crate::cores::Cores;
use crate::interface::{Inputs, Interface, PARTS, Record, locate};
use crate::lake::is_by_lake;
use crate::module_graph::relative_module_path;
use crate::notes::Faulty;
use crate::project::{Cache, KERNEL_SKIP, Source, similar_names, stamp};
use crate::workspace::{Library, Package, Workspace};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

#[derive(Clone)]
pub struct Module {
    pub name: String,
    /// The number of its library.
    pub library: usize,
    pub source: Arc<Source>,
    /// For each import in the header, its number. Modules of Lean itself have none.
    pub imports: Vec<Option<usize>>,
}

/// Every module after those that it imports.
#[derive(Clone)]
pub struct Plan {
    pub workspace: Arc<Workspace>,
    targets: Vec<String>,
    pub modules: Vec<Module>,
    numbers: HashMap<String, usize>,
    /// Compiled files that don't count, by what they were made from. See `notes::FORMAT`.
    pub faulty: Faulty,
    /// `lean_arguments` of the project.
    arguments: Vec<String>,
    /// For each module, whether a file of the project that it imports can have a macro with `include_str`.
    sees_includes: Vec<bool>,
}

/// Applies `work` to all items on several threads, and returns the results in order.
pub fn in_parallel<T: Sync, R: Send>(items: &[T], threads: usize, work: impl Fn(&T) -> R + Sync) -> Vec<R> {
    in_parallel_on(items, &Cores::alone(threads), work)
}

/// The same with a number of threads that can change meanwhile.
pub fn in_parallel_on<T: Sync, R: Send>(items: &[T], cores: &Cores, work: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let work = &work;
    let next = AtomicUsize::new(0);
    let done = Mutex::new(Vec::with_capacity(items.len()));
    std::thread::scope(|scope| {
        for thread in 0..cores.most().min(items.len()) {
            let (next, done) = (&next, &done);
            scope.spawn(move || {
                let mut own = Vec::new();
                loop {
                    // During a pause, all of them wait.
                    while thread >= cores.now() && next.load(Ordering::Relaxed) < items.len() {
                        std::thread::sleep(Duration::from_millis(5));
                    }
                    let number = next.fetch_add(1, Ordering::Relaxed);
                    let Some(item) = items.get(number) else { break };
                    own.push((number, work(item)));
                }
                if let Ok(mut done) = done.lock() {
                    done.append(&mut own);
                }
            });
        }
    });
    let mut done = done.into_inner().unwrap_or_default();
    done.sort_by_key(|(number, _)| *number);
    done.into_iter().map(|(_, result)| result).collect()
}

/// How many plans a resident process keeps.
const KEPT_PLANS: usize = 8;

/// Plans of earlier requests, the last used one at the end.
#[derive(Default)]
pub struct Plans(Vec<Arc<Plan>>);

impl Plans {
    /// The same as `Plan::read`. Only the files whose stamps have changed are read.
    pub fn read(
        &mut self,
        workspace: &Arc<Workspace>,
        targets: &[String],
        arguments: &[String],
        cache: &Cache,
        threads: usize,
    ) -> Result<Arc<Plan>, String> {
        let is_this = |plan: &Arc<Plan>| {
            plan.targets == targets && plan.arguments == arguments && plan.workspace.key == workspace.key
        };
        let known = self.0.iter().position(is_this).map(|place| self.0.remove(place));
        let plan = match known.and_then(|plan| Plan::refresh(plan, cache, threads)) {
            Some(plan) => plan,
            None => Arc::new(Plan::read(workspace.clone(), targets, arguments, cache, threads)?),
        };
        if self.0.len() == KEPT_PLANS {
            self.0.remove(0);
        }
        self.0.push(plan.clone());
        Ok(plan)
    }
}

/// Lean looks for a module in the first folder that has anything with the first part of the name.
const ROOTS_OF_LEAN: [&str; 4] = ["Init", "Std", "Lean", "Lake"];

struct Found {
    library: usize,
    source: Arc<Source>,
}

impl Plan {
    /// Reads the targets and everything that they import.
    pub fn read(
        workspace: Arc<Workspace>,
        targets: &[String],
        arguments: &[String],
        cache: &Cache,
        threads: usize,
    ) -> Result<Plan, String> {
        let mut found: HashMap<String, Option<Found>> = HashMap::new();
        let mut open: Vec<(String, Option<String>)> = targets.iter().map(|target| (target.clone(), None)).collect();
        let mut imported: HashSet<String> = HashSet::new();
        while !open.is_empty() {
            open.sort_unstable();
            open.dedup_by(|(one, _), (other, _)| one == other);
            let read = in_parallel(&open, threads, |(module, importer)| {
                let Some(library) = workspace.library_of(module) else { return Ok(None) };
                if let Some(root) = ROOTS_OF_LEAN.iter().find(|&&root| module.split('.').next() == Some(root)) {
                    return Err(format!(
                        "{module} is a file of the package {}, and its name begins like those of Lean's own modules. Once it is \
                         built, Lean looks for all modules of {root} there and doesn't find its own. Give it another name",
                        workspace.packages[workspace.libraries[library].package].name
                    ));
                }
                let path = workspace.libraries[library].source.join(relative_module_path(module, "lean"));
                if !path.is_file() {
                    let by = importer.as_ref().map(|importer| format!(", imported by {importer}")).unwrap_or_default();
                    let package = workspace.libraries[library].package;
                    if package != 0 {
                        return Err(format!(
                            "the package {} has no module {module}{by}",
                            workspace.packages[package].name
                        ));
                    }
                    // After a merge that removes files, that is often a generated list of all files.
                    let advice =
                        if by.is_empty() { "" } else { "; if the file was removed, the importing file is out of date" };
                    let own = workspace.own_modules();
                    let similar = similar_names(module, own.iter().map(String::as_str)).join(", ");
                    let hint = if similar.is_empty() { similar } else { format!("; similar: {similar}") };
                    return Err(format!("there is no file {} for {module}{by}{advice}{hint}", path.display()));
                }
                Ok(Some(Found { library, source: cache.source(&path)? }))
            });
            let mut next = Vec::new();
            for ((module, importer), result) in open.into_iter().zip(read) {
                let result = result?;
                if result.is_none() && !is_part_of_lean(&workspace, &module) {
                    let by = importer.map(|importer| format!(", imported by {importer}")).unwrap_or_default();
                    return Err(format!("no package has the module {module}{by}"));
                }
                for import in result.iter().flat_map(|found| &found.source.header.imports) {
                    if imported.insert(import.module.clone()) {
                        workspace
                            .check_import(&import.module)
                            .map_err(|problem| format!("{module} imports {problem}"))?;
                    }
                    next.push((import.module.clone(), Some(module.clone())));
                }
                found.insert(module, result);
            }
            next.retain(|(module, _)| !found.contains_key(module));
            open = next;
        }
        let faulty = Faulty::read(&workspace.root, arguments);
        let arguments = arguments.to_vec();
        let mut plan = Plan {
            workspace,
            targets: targets.to_vec(),
            modules: Vec::new(),
            numbers: HashMap::new(),
            faulty,
            arguments,
            sees_includes: Vec::new(),
        };
        for target in targets {
            plan.add(target, &mut found)?;
        }
        plan.check_case()?;
        plan.find_includes();
        Ok(plan)
    }

    /// If the file system doesn't tell `x` from `X`, two modules with these names can have the same source, and always have the same
    /// compiled files.
    fn check_case(&self) -> Result<(), String> {
        let mut known = HashMap::new();
        for (number, module) in self.modules.iter().enumerate().filter(|&(number, _)| self.is_own(number)) {
            let name = (self.library(number).package, module.name.to_lowercase());
            let Some(&other) = known.get(&name) else {
                known.insert(name, number);
                continue;
            };
            let other = &self.modules[other];
            if cfg!(target_os = "macos") || other.source.stamp == module.source.stamp {
                return Err(format!(
                    "the modules {} and {} differ only in upper and lower case, so their compiled files are the same for the file \
                     system. Give one of them another name",
                    other.name, module.name
                ));
            }
        }
        Ok(())
    }

    /// The plan for the files as they are now, or `None` if it has to be made again because an import has changed or a
    /// file can't be read. New files don't matter: only imports lead to them.
    fn refresh(mut plan: Arc<Plan>, cache: &Cache, threads: usize) -> Option<Arc<Plan>> {
        let read = in_parallel(&plan.modules, threads, |module| {
            let source = &module.source;
            if stamp(&source.path) == Some(source.stamp) { Ok(None) } else { cache.source(&source.path).map(Some) }
        });
        let faulty = Faulty::read(&plan.workspace.root, &plan.arguments);
        if faulty != plan.faulty {
            Arc::make_mut(&mut plan).faulty = faulty;
        }
        for (number, source) in read.into_iter().enumerate() {
            let Some(source) = source.ok()? else { continue };
            let imported = |source: &Source| source.header.imports.iter().map(|i| i.module.clone()).collect::<Vec<_>>();
            if imported(&source) != imported(&plan.modules[number].source) {
                return None;
            }
            Arc::make_mut(&mut plan).modules[number].source = source;
            Arc::make_mut(&mut plan).find_includes();
        }
        Some(plan)
    }

    /// The imports of all modules in folders of the user.
    pub fn read_own(workspace: &Workspace, cache: &Cache, threads: usize) -> Result<OwnImports, String> {
        let modules = workspace.local_modules();
        let read = in_parallel(&modules, threads, |module| {
            let source = cache.source(&workspace.source_of(module)?).ok()?;
            Some(source.header.imports.iter().map(|import| import.module.clone()).collect::<Vec<_>>())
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
            if let Some(Some(Found { library, source })) = found.remove(&module) {
                let imports =
                    source.header.imports.iter().map(|import| self.numbers.get(&import.module).copied()).collect();
                self.numbers.insert(module.clone(), self.modules.len());
                self.modules.push(Module { name: module, library, source, imports });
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

    /// Whether it belongs to the project or to a package in a folder of the user, and not to a downloaded one.
    pub fn is_own(&self, module: usize) -> bool {
        self.package(module).is_local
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
        self.inputs_with(module, self.modules[module].source.hash, interfaces)
    }

    /// The same for a file with another text, but with the same header.
    pub fn inputs_with(&self, module: usize, text: u64, interfaces: &[Option<Interface>]) -> Option<Inputs> {
        let Module { name, source, imports, .. } = &self.modules[module];
        let header = &source.header;
        let mut seen = Vec::new();
        for (import, number) in header.imports.iter().zip(imports) {
            if let Some(number) = number {
                seen.push((import, interfaces[*number].as_ref()?));
            }
        }
        Some(Inputs::new(&self.workspace, self.library(module), name, (&source.path, text), header, &seen))
    }

    /// The module and all modules of packages that it imports, directly or not.
    pub fn closure(&self, module: usize) -> HashSet<usize> {
        let mut seen = HashSet::from([module]);
        let mut open = vec![module];
        while let Some(module) = open.pop() {
            open.extend(self.modules[module].imports.iter().flatten().filter(|import| seen.insert(**import)));
        }
        seen
    }

    /// `folder` is another folder with the same project, if its compiled files are wanted.
    pub fn record(&self, module: usize, folder: Option<&Path>, cache: &Cache) -> Option<Arc<Record>> {
        let name = &self.modules[module].name;
        let record = cache.record(&self.compiled_in(module, folder)?.join(relative_module_path(name, "trace")))?;
        let is_faulty = self.is_own(module)
            && match folder {
                None => self.faulty.has(name, record.inputs),
                Some(folder) => cache.faulty(folder, &self.arguments).has(name, record.inputs),
            };
        (!is_faulty).then_some(record)
    }

    /// Whether proofs in a compiled file of the project can have been replayed. If neither a note nor Lake's record says anything
    /// about it, that is possible. The arguments are those of `record`.
    pub fn can_have_replays(&self, module: usize, folder: Option<&Path>, cache: &Cache) -> bool {
        let name = &self.modules[module].name;
        let Some(path) = self.compiled_in(module, folder).map(|path| path.join(relative_module_path(name, "trace")))
        else {
            return true;
        };
        let has_no_replays = cache.record(&path).is_some_and(|record| match folder {
            None => self.faulty.has_no_replays(name, record.inputs),
            Some(folder) => cache.faulty(folder, &self.arguments).has_no_replays(name, record.inputs),
        });
        !has_no_replays && !is_by_lake(&path)
    }

    fn compiled_in(&self, module: usize, folder: Option<&Path>) -> Option<PathBuf> {
        let own = &self.package(module).compiled;
        folder
            .map_or_else(|| Some(own.clone()), |folder| Some(folder.join(own.strip_prefix(&self.workspace.root).ok()?)))
    }

    /// The compiled files that a record names, for data and for running code. `None` if one is missing.
    pub fn locate(&self, module: usize, folder: Option<&Path>, record: &Record, cache: &Cache) -> Option<Vec<PathBuf>> {
        let folder = self.compiled_in(module, folder)?;
        let name = &self.modules[module].name;
        let locate =
            |(hash, extension): (&u64, &str)| locate(&folder, &self.workspace.artifacts, name, extension, *hash, cache);
        record.outputs.parts.iter().zip(PARTS).map(locate).collect()
    }

    /// Why nobody can say that the kernel has checked a file of the project.
    pub fn kernel_skip(&self, module: usize) -> Option<String> {
        let library = self.library(module);
        let is_named = self.modules[module].source.names_kernel_skip
            || library.options.iter().any(|(name, ..)| name.contains(KERNEL_SKIP))
            || library.all_arguments().iter().chain(&self.arguments).any(|argument| argument.contains(KERNEL_SKIP));
        is_named.then(|| "`debug.skipKernelTC` is used, which can keep proofs from the kernel".into())
    }

    /// This doesn't look at packages: files of Mathlib need such macros, and then no record of Lake would count.
    fn find_includes(&mut self) {
        let mut sees = vec![false; self.modules.len()];
        for (number, module) in self.modules.iter().enumerate() {
            let has_one = |&import: &usize| {
                sees[import] || self.is_own(import) && self.modules[import].source.can_pass_on_includes
            };
            sees[number] = self.is_own(number) && module.imports.iter().flatten().any(has_one);
        }
        self.sees_includes = sees;
    }

    /// Whether the file can use a macro of the project that includes another file. Its text doesn't show it.
    pub fn sees_includes(&self, module: usize) -> bool {
        self.sees_includes[module]
    }

    /// Whether a compiled file says everything that its text says.
    pub fn is_open(&self, module: usize) -> bool {
        let library = self.library(module);
        !self.modules[module].source.hides_something && !self.sees_includes[module] && !sets_sorry_warning(library)
    }

    /// Whether `lean` can be silent about a `sorry` in this file. A macro of another file that hides one isn't noticed.
    pub fn can_hide_sorry(&self, module: usize) -> bool {
        self.modules[module].source.can_hide_sorry || sets_sorry_warning(self.library(module))
    }

    /// Files of packages whose private declarations a file of the project can use: through `import all`, from file to file. Each
    /// comes after those that it imports.
    pub fn opened_packages(&self) -> Vec<usize> {
        let mut is_opened = vec![false; self.modules.len()];
        for number in (0..self.modules.len()).rev() {
            if !self.is_own(number) && !is_opened[number] {
                continue;
            }
            let module = &self.modules[number];
            for (import, place) in module.source.header.imports.iter().zip(&module.imports) {
                if let Some(place) = place.filter(|_| import.import_all) {
                    is_opened[place] |= !self.is_own(place);
                }
            }
        }
        (0..self.modules.len()).filter(|&number| is_opened[number]).collect()
    }

    /// Why Loial can't check a module that Lake can build.
    pub fn only_lake(&self, module: usize) -> Option<String> {
        // Libraries of packages are linked only if they are precompiled. And in a library that generates its code later, Lake
        // makes some of the compiled files in another way, and importers see that. Most projects have neither.
        let is_special = |library: &Library| library.is_precompiled || library.postpones_code();
        let closure = || self.closure(module);
        let has_some = self.workspace.libraries.iter().any(is_special);
        let mut imported = has_some.then(closure).into_iter().flatten().map(|module| self.library(module));
        if let Some(library) = imported.find(|library| is_special(library)) {
            return Some(match library.is_precompiled {
                true => format!("{} is loaded as machine code", library.name),
                false => format!("{} sets compiler.postponeCompile", library.name),
            });
        }
        let own = self.library(module);
        if own.has_targets {
            return Some(format!("{} needs targets that aren't Lean files", own.name));
        }
        (own.platform_independent == Some(false)).then(|| format!("{} depends on the platform", own.name))
    }

    /// What to say if the compiled file of a downloaded package isn't usable.
    pub fn package_problem(&self, module: usize, problem: &str) -> String {
        let package = &self.package(module).name;
        let command = if self.workspace.packages.iter().any(|package| package.name == "mathlib") {
            "`lake exe cache get`, and then `lake build` for packages that aren't in that cache".to_string()
        } else {
            format!("`lake build @{package}`")
        };
        let name = &self.modules[module].name;
        format!("{name} from the package {package} {problem}. Get it with {command}")
    }
}

/// The imports of each module of the project.
pub struct OwnImports(Vec<(String, Vec<String>)>);

impl OwnImports {
    /// The modules that import one of these themselves.
    pub fn importers_of(&self, modules: &HashSet<String>) -> Vec<String> {
        let importers = self.0.iter().filter(|(_, imports)| imports.iter().any(|import| modules.contains(import)));
        importers.map(|(module, _)| module.clone()).collect()
    }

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

fn sets_sorry_warning(library: &Library) -> bool {
    library.options.iter().any(|(name, ..)| name.ends_with("warn.sorry"))
        || library.all_arguments().iter().any(|argument| argument.contains("warn.sorry"))
}
