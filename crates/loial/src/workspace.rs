//! What Lake knows about a project: its packages, their libraries, and the options of each.
//!
//! Lake is asked once, and its answer is kept until something changes that it depends on.

use crate::lake::{hash_of_bytes, hash_of_text};
use crate::module_graph::relative_module_path;
use crate::project::{find_sources, module_name, stamp};
use serde_json::{Value, json};
use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use toml::de::DeTable;

/// Runs in Lean, with Lake's own code.
const DESCRIBE: &str = include_str!("../lake/describe.lean");

/// Files in a package's folder that decide what Lake says about it.
const CONFIGURATION_FILES: [&str; 4] = ["lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain"];

/// The variable in which a program that is made with Lean finds the size of its threads' stacks. It means the same as
/// Lean's option `--tstack`, which wins if both are there.
const STACK_VARIABLE: &str = "LEAN_STACK_SIZE_KB";

/// What a worker can do of the arguments that Lake gives to Lean.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LeanArguments {
    /// All as `-Dname=value`.
    pub options: Vec<String>,
    /// `--tstack`. It decides which proofs are too deep, and it can be less than what Lean takes by itself.
    pub stack_kilobytes: Option<u64>,
}

impl LeanArguments {
    /// For a program that is about to start.
    pub fn set_stack(&self, command: &mut Command) {
        if let Some(size) = self.stack_kilobytes {
            command.env(STACK_VARIABLE, size.to_string());
        }
    }

    /// The error is the first argument that only Lean understands.
    pub fn parse(arguments: &[String]) -> Result<LeanArguments, String> {
        let mut parsed = LeanArguments::default();
        let mut rest = arguments.iter();
        while let Some(argument) = rest.next() {
            let (value, is_option) = if let Some(value) = argument.strip_prefix("-D") {
                (value, true)
            } else if argument == "--tstack" {
                ("", false)
            } else if let Some(value) = argument.strip_prefix("--tstack=").or_else(|| argument.strip_prefix("-s")) {
                (value, false)
            } else {
                return Err(argument.clone());
            };
            // The value can also be the next argument.
            let value = if value.is_empty() { rest.next().ok_or(argument)? } else { value };
            if is_option {
                parsed.options.push(format!("-D{value}"));
            } else {
                parsed.stack_kilobytes = Some(value.parse().map_err(|_| argument.clone())?);
            }
        }
        Ok(parsed)
    }
}

/// Which modules belong to a library.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Glob {
    One(String),
    /// `A.+`
    Below(String),
    /// `A.*`
    From(String),
}

fn is_below(root: &str, module: &str) -> bool {
    module.strip_prefix(root).is_some_and(|rest| rest.starts_with('.'))
}

impl Glob {
    fn parse(text: &str) -> Glob {
        match (text.strip_suffix(".+"), text.strip_suffix(".*")) {
            (Some(root), _) => Glob::Below(root.into()),
            (_, Some(root)) => Glob::From(root.into()),
            _ => Glob::One(text.into()),
        }
    }

    fn matches(&self, module: &str) -> bool {
        match self {
            Glob::One(name) => name == module,
            Glob::Below(root) => is_below(root, module),
            Glob::From(root) => root == module || is_below(root, module),
        }
    }
}

#[derive(Clone)]
pub struct Library {
    pub name: String,
    /// The main file of a program, which is like a library with one module.
    pub is_program: bool,
    /// The number of its package.
    pub package: usize,
    pub source: PathBuf,
    roots: Vec<String>,
    globs: Vec<Glob>,
    /// Names, values, and how Lake writes the values on a command line, in Lake's order.
    pub options: Vec<(String, Value, String)>,
    pub arguments: Vec<String>,
    /// These don't count for whether a file is out of date.
    pub weak_arguments: Vec<String>,
    pub platform_independent: Option<bool>,
    /// Its files are loaded as machine code, so other files that import them need a linked library.
    pub is_precompiled: bool,
    /// It depends on something that isn't a Lean file.
    pub has_targets: bool,
}

impl Library {
    /// In the order in which Lake gives them to Lean, where the last one counts.
    pub fn all_arguments(&self) -> Vec<String> {
        [&self.weak_arguments[..], &self.arguments[..]].concat()
    }

    /// The error says which argument only Lean understands.
    pub fn lean_arguments(&self) -> Result<LeanArguments, String> {
        LeanArguments::parse(&self.all_arguments())
    }

    /// Whether the machine code is made in a second step, by another program, and importers wait for it only if they need it.
    pub fn postpones_code(&self) -> bool {
        let name = "compiler.postponeCompile";
        self.options.iter().any(|(option, _, value)| option.ends_with(name) && value == "true")
            || self.all_arguments().iter().any(|argument| argument.ends_with(&format!("{name}=true")))
    }

    fn has(&self, module: &str) -> bool {
        let is_chosen = |module: &str| self.globs.iter().any(|glob| glob.matches(module));
        is_chosen(module)
            || !self.is_program
                && self.roots.iter().any(|root| (root == module || is_below(root, module)) && is_chosen(root))
    }

    /// The modules that Lake builds for the library itself.
    pub fn modules(&self) -> Vec<String> {
        let mut modules = Vec::new();
        for glob in &self.globs {
            if let Glob::One(root) | Glob::From(root) = glob {
                modules.push(root.clone());
            }
            if let Glob::Below(root) | Glob::From(root) = glob {
                let folder = relative_module_path(root, "lean").with_extension("");
                let mut files = Vec::new();
                find_sources(&self.source, &folder, &mut files);
                files.sort_unstable();
                modules.extend(files.iter().map(|file| module_name(file)));
            }
        }
        modules
    }
}

pub struct Package {
    pub name: String,
    pub id: Value,
    /// How Lake writes the identifier, and its hash.
    pub id_text: String,
    pub id_hash: u64,
    pub folder: PathBuf,
    /// Whether it is a folder of the user, which can be edited like the project, and not a downloaded version.
    pub is_local: bool,
    /// Where the compiled files are, and where the C files are.
    pub compiled: PathBuf,
    pub code: PathBuf,
    default_targets: Vec<String>,
}

pub struct Workspace {
    /// Says the same as long as Lake would describe the project in the same way.
    pub key: String,
    pub root: PathBuf,
    pub lean_version: String,
    /// How Lake names the version of Lean, and the hash of that.
    pub lean_text: String,
    pub lean_hash: u64,
    pub system_root: PathBuf,
    /// Lake's cache of compiled files, which are named by their hashes.
    pub artifacts: PathBuf,
    /// The first one is the project itself.
    pub packages: Vec<Package>,
    pub libraries: Vec<Library>,
}

impl Workspace {
    /// The 38 of Lean 4.38.0-rc2.
    pub fn minor_version(&self) -> u32 {
        self.lean_version.split('.').nth(1).and_then(|part| part.parse().ok()).unwrap_or(0)
    }

    /// Whether Lean writes into a compiled file which axioms its visible declarations rest on.
    pub fn writes_axioms(&self) -> bool {
        self.minor_version() < 38
    }

    pub fn read(root: &Path, say: &dyn Fn(&str)) -> Result<Workspace, String> {
        let toolchain = Toolchain::of(root)?;
        // Before Lean is asked anything, because `elan` would download a version first that is of no use here.
        if toolchain.is_named
            && let Some(version) = toolchain.named.strip_prefix("leanprover/lean4:v")
        {
            check_version(version)?;
        }
        let packages = package_folders(root)?;
        if let Some((name, folder, is_local)) = packages.iter().find(|(_, folder, _)| is_empty(folder)) {
            let place = folder.display();
            if *is_local {
                return Err(format!("the package {name} should be in {place}, but there is nothing"));
            }
            let command =
                if packages.iter().any(|(name, ..)| name == "mathlib") { "lake exe cache get" } else { "lake build" };
            return Err(format!("the package {name} isn't in {place}. Get it with `{command}`"));
        }
        let key = key_of(root, &toolchain.version);
        let path = root.join(".lake/build/loial/project.json");
        let known: Option<Value> = std::fs::read_to_string(&path).ok().and_then(|t| serde_json::from_str(&t).ok());
        let mut known = known.and_then(|known| known["answers"].as_array().cloned()).unwrap_or_default();
        let is_current = |answer: &&Value| {
            let mut files = answer["files"].as_array().into_iter().flatten();
            answer["files"].is_array() && files.all(|file| file[1] == hash_of_file(&file[0]))
        };
        if let Some(answer) = known.iter().filter(|answer| answer["key"] == key).find(is_current)
            && let Some(workspace) = parse(root, &full_key(&key, &answer["files"]), &answer["description"])
        {
            return Ok(workspace);
        }
        let requires =
            |name: &&str| std::fs::read_to_string(root.join(name)).is_ok_and(|text| text.contains("require"));
        let is_first = !root.join("lake-manifest.json").is_file() && CONFIGURATION_FILES[..2].iter().any(requires);
        let downloads = if is_first { ". It first downloads the packages that the project requires" } else { "" };
        say(&format!("asking Lake about the project{downloads}"));
        let files = || {
            let folders = std::iter::once(root).chain(packages.iter().map(|(_, folder, _)| folder.as_path()));
            folders.flat_map(|folder| CONFIGURATION_FILES.map(|name| stamp(&folder.join(name)))).collect::<Vec<_>>()
        };
        let before = files();
        let description = ask_lake(root)?;
        // Lake itself writes only the manifest, if there was none.
        if files().iter().zip(&before).any(|(now, then)| now != then && then.is_some()) {
            return Err(
                "the project's lakefile, or that of a package, was changed while Lake was reading it. Try again".into(),
            );
        }
        let files = configuration_of(&description);
        let workspace = parse(root, &full_key(&key, &files), &description)
            .ok_or("Lake's description of the project is incomplete")?;
        check_version(&workspace.lean_version)?;
        known.retain(|answer| answer["key"] != key);
        known.push(json!({"key": key, "files": files, "description": description}));
        known.drain(..known.len().saturating_sub(ANSWERS_KEPT));
        let text = json!({"answers": known}).to_string();
        let folder = path.parent().unwrap_or(root);
        std::fs::create_dir_all(folder)
            .and_then(|()| std::fs::write(&path, text))
            .map_err(|problem| format!("{}: {problem}", path.display()))?;
        Ok(workspace)
    }

    /// The library of a module, as Lake chooses it. Modules of Lean itself have none.
    pub fn library_of(&self, module: &str) -> Option<usize> {
        let numbers = 0..self.libraries.len();
        let find = |package: usize| {
            let mut own = numbers.clone().rev().filter(|&number| self.libraries[number].package == package);
            own.find(|&number| self.libraries[number].has(module))
        };
        (0..self.packages.len()).find_map(find)
    }

    /// Whether an import can mean the module that `library_of` finds.
    pub fn check_import(&self, module: &str) -> Result<(), String> {
        let mut having = self.libraries.iter().filter(|library| library.has(module)).peekable();
        if having.peek().is_some() && having.clone().all(|library| library.is_program) {
            return Err(format!("{module}, but nothing can import the main file of a program"));
        }
        // Lake would build the module of each package, and then refuse the import unless they are the same.
        let mut packages: Vec<usize> =
            having.filter(|library| !library.is_program).map(|library| library.package).collect();
        packages.dedup();
        if let [first, second, ..] = packages[..] {
            let [first, second] = [first, second].map(|number| &self.packages[number].name);
            return Err(format!(
                "{module}, which the packages {first} and {second} both have. Loial can't tell them apart"
            ));
        }
        Ok(())
    }

    /// What `lake build` builds without arguments.
    pub fn default_modules(&self) -> Result<Vec<String>, String> {
        let targets = &self.packages[0].default_targets;
        if targets.is_empty() {
            return Err("the project has no default targets. Name the files to build.".into());
        }
        let mut modules = Vec::new();
        for target in targets {
            let library = self.libraries.iter().find(|library| library.package == 0 && library.name == *target);
            let library = library.ok_or_else(|| {
                format!(
                    "the default target {target} is neither a library nor a program of Lean files. `lake build {target}` \
                     builds it, and `loial build FILE...` builds Lean files that don't need it"
                )
            })?;
            let own = library.modules();
            // Otherwise, the other file would be built, and this one would seem to be.
            if let Some(module) = own.iter().find(|module| !self.is_source_in(module, library)) {
                return Err(format!(
                    "the module {module} of the default target {target} is also the name of another file. Loial can't tell \
                     them apart. Use `lake build`, or give the files different names"
                ));
            }
            modules.extend(own);
        }
        modules.sort_unstable();
        modules.dedup();
        // Nothing to do would look as if everything was right.
        if modules.is_empty() {
            return Err(format!("there are no Lean files in the default targets: {}", targets.join(", ")));
        }
        Ok(modules)
    }

    /// The programs that `lake build` links, which Loial doesn't.
    pub fn default_programs(&self) -> Vec<&str> {
        let is_default = |library: &&Library| self.packages[0].default_targets.contains(&library.name);
        let own = self.libraries.iter().filter(|library| library.package == 0 && library.is_program);
        own.filter(is_default).map(|library| library.name.as_str()).collect()
    }

    /// Whether the module's name stands for the file that this library has. Two libraries can have a module of the same name, in
    /// different folders, and then only one of them is found by its name.
    fn is_source_in(&self, module: &str, library: &Library) -> bool {
        self.library_of(module).is_some_and(|number| self.libraries[number].source == library.source)
    }

    /// The names that a source file has in the project's own libraries.
    fn names_of<'a>(&'a self, file: &'a Path) -> impl Iterator<Item = (String, &'a Library)> {
        self.libraries.iter().filter(|library| library.package == 0).filter_map(move |library| {
            let module = module_name(file.strip_prefix(&library.source).ok()?);
            library.has(&module).then_some((module, library))
        })
    }

    /// The module of a source file. Its name has to lead back to the file.
    pub fn module_of(&self, file: &Path) -> Option<String> {
        self.names_of(file).find(|(module, library)| self.is_source_in(module, library)).map(|(module, _)| module)
    }

    /// The module of a file to build, or `None` if it belongs to no library.
    pub fn module_to_build(&self, file: &Path) -> Result<Option<String>, String> {
        let found = self.module_of(file);
        if let (None, Some((module, _))) = (&found, self.names_of(file).next()) {
            return Err(format!(
                "{} is the module {module}, which is also the name of another file. Loial can't tell them apart. Use `lake \
                 build`, or give the files different names",
                file.display()
            ));
        }
        Ok(found)
    }

    /// All names that these files have, or had, in libraries of the project and of packages in folders of the user.
    pub fn names_of_all(&self, files: &[PathBuf]) -> HashSet<String> {
        let local = || self.libraries.iter().filter(|library| self.packages[library.package].is_local);
        let names = |file: &PathBuf| {
            let name = |library: &Library| Some(module_name(file.strip_prefix(&library.source).ok()?));
            local().filter_map(|library| name(library).filter(|name| library.has(name))).collect::<Vec<_>>()
        };
        files.iter().flat_map(names).collect()
    }

    /// Where the file of a module is, or should be. `None` if no package has such a module.
    pub fn source_of(&self, module: &str) -> Option<PathBuf> {
        Some(self.libraries[self.library_of(module)?].source.join(relative_module_path(module, "lean")))
    }

    /// Adds a file that belongs to no library, as if it belonged to that of the project's default target, and returns its
    /// module. `None` if it can't belong to the project, or if there is no such library.
    pub fn add_file(&mut self, file: &Path) -> Option<String> {
        let path = file.strip_prefix(&self.root).ok()?;
        // Files of downloaded packages, and what tools have put there.
        if path.starts_with(".lake") {
            return None;
        }
        let own = || self.libraries.iter().filter(|library| library.package == 0 && !library.is_program);
        let is_default = |library: &&Library| self.packages[0].default_targets.contains(&library.name);
        let mut library = own().find(is_default).or_else(|| own().next()).or(self.libraries.first())?.clone();
        let module = module_name(path);
        library.is_program = false;
        library.source.clone_from(&self.root);
        library.roots = Vec::new();
        library.globs = vec![Glob::One(module.clone())];
        self.libraries.push(library);
        self.key.push_str(&format!(" {module}"));
        Some(module)
    }

    /// All modules of the project's libraries, and of those of packages in folders of the user.
    pub fn local_modules(&self) -> Vec<String> {
        let is_local = |library: &&Library| self.packages[library.package].is_local;
        let mut modules: Vec<String> = self.libraries.iter().filter(is_local).flat_map(Library::modules).collect();
        modules.sort_unstable();
        modules.dedup();
        modules
    }

    /// All modules of the project's own libraries.
    pub fn own_modules(&self) -> Vec<String> {
        self.libraries.iter().filter(|library| library.package == 0).flat_map(Library::modules).collect()
    }
}

/// Lake makes the folder of a package before it has downloaded anything.
fn is_empty(folder: &Path) -> bool {
    !std::fs::read_dir(folder).is_ok_and(|mut entries| entries.next().is_some())
}

/// Which Lean `lean` and `lake` mean in a project.
pub struct Toolchain {
    /// What the file `lean-toolchain` says, also in a folder above, as `elan` finds it. Empty if there is none.
    pub named: String,
    /// The name of a release if it is certain that this one is used, and otherwise what `lean` says about itself.
    pub version: String,
    pub is_named: bool,
}

impl Toolchain {
    pub fn of(root: &Path) -> Result<Toolchain, String> {
        let named = root.ancestors().find_map(|folder| std::fs::read_to_string(folder.join("lean-toolchain")).ok());
        let named = named.unwrap_or_default().trim().to_string();
        // The name of a release always means the same, and asking Lean takes longer than reading files. Names such as `stable`
        // don't, and neither does a folder that somebody has linked.
        if named.starts_with("leanprover/lean4:v") && uses_elan() && !is_overridden(root) {
            return Ok(Toolchain { version: named.clone(), named, is_named: true });
        }
        let output =
            Command::new("lean").arg("--version").current_dir(root).stdin(std::process::Stdio::null()).output();
        let output = output.map_err(|problem| {
            format!("can't run lean: {problem}. https://lean-lang.org/install says how to install Lean")
        })?;
        if !output.status.success() {
            return Err(format!("lean: {}", String::from_utf8_lossy(&output.stderr).trim()));
        }
        let version = String::from_utf8_lossy(&output.stdout).trim().to_string();
        Ok(Toolchain { named, version, is_named: false })
    }
}

/// Whether `lean` is the program of `elan` that chooses a version. Another one doesn't look at `lean-toolchain`.
fn uses_elan() -> bool {
    let folders = std::env::var_os("PATH");
    let mut folders = folders.iter().flat_map(std::env::split_paths);
    folders.find(|folder| folder.join("lean").is_file()).is_some_and(|folder| folder.join("elan").is_file())
}

/// Whether `elan` can have been told to use another version in this folder, whatever `lean-toolchain` says.
fn is_overridden(root: &Path) -> bool {
    if std::env::var_os("ELAN_TOOLCHAIN").is_some() {
        return true;
    }
    let home = std::env::var_os("ELAN_HOME").map(PathBuf::from);
    let Some(home) = home.or_else(|| Some(std::env::home_dir()?.join(".elan"))) else { return true };
    let Ok(settings) = std::fs::read_to_string(home.join("settings.toml")) else { return false };
    let Ok(settings) = DeTable::parse(&settings) else { return true };
    let overrides = settings.get_ref().get("overrides").and_then(|value| value.get_ref().as_table());
    overrides.is_some_and(|overrides| overrides.keys().any(|folder| root.starts_with(&**folder.get_ref())))
}

/// Which versions of Lean the worker is written and tested for.
const SUPPORTED: [&str; 5] = ["4.35.0", "4.36.0", "4.37.0", "4.37.1", "4.38.0-rc2"];

fn check_version(version: &str) -> Result<(), String> {
    if SUPPORTED.contains(&version) {
        return Ok(());
    }
    let supported = SUPPORTED.join(", ");
    Err(format!(
        "the project uses Lean {version}, and this version of Loial supports only {supported}. It uses Lean's internal functions, \
         and these can change with every version. The file lean-toolchain says which version a project uses. `lake build` works \
         with any"
    ))
}

/// The folders of all packages that the manifest names, and whether each is a folder of the user.
fn package_folders(root: &Path) -> Result<Vec<(String, PathBuf, bool)>, String> {
    let (packages, entries) = manifest(root)?;
    let folder = |(name, package): (String, Value)| {
        let folder = match package["type"].as_str() {
            Some("path") => root.join(package["dir"].as_str()?),
            _ => root.join(&packages).join(&name),
        };
        Some((name, folder, package["type"] == "path"))
    };
    Ok(entries.into_iter().filter_map(folder).collect())
}

/// What the user can put in the place of packages without a change of the manifest.
const OVERRIDES: &str = ".lake/package-overrides.json";

/// The folder of downloaded packages, and what the manifest says about each package. Like Lake, this lets the overrides win.
fn manifest(root: &Path) -> Result<(String, BTreeMap<String, Value>), String> {
    let read = |name: &str| {
        let path = root.join(name);
        let Ok(text) = std::fs::read_to_string(&path) else { return Ok(Value::Null) };
        serde_json::from_str(&text).map_err(|problem| format!("{}: {problem}", path.display()))
    };
    let [manifest, overrides] = [read("lake-manifest.json")?, read(OVERRIDES)?];
    let mut entries = BTreeMap::new();
    for entry in [&manifest, &overrides].into_iter().flat_map(|manifest| manifest["packages"].as_array()).flatten() {
        if let Some(name) = entry["name"].as_str() {
            entries.insert(name.to_string(), entry.clone());
        }
    }
    Ok((manifest["packagesDir"].as_str().unwrap_or(".lake/packages").into(), entries))
}

/// How many of Lake's answers are kept. A build and a check of the same project are often called with other variables of
/// Lake, in turns, and each question takes Lake seconds.
const ANSWERS_KEPT: usize = 8;

/// Says the same as long as Lake would start in the same way. What it says depends on the files of the packages, too, but only
/// Lake knows where these are. They are in `configuration_of`.
fn key_of(root: &Path, version: &str) -> Value {
    let names = CONFIGURATION_FILES.into_iter().chain([OVERRIDES]);
    let texts: Vec<_> = names.map(|name| std::fs::read_to_string(root.join(name)).ok()).collect();
    let mut parts = vec![json!(DESCRIBE), json!(root), json!(version), json!([root.canonicalize().ok(), texts])];
    for (name, value) in std::env::vars() {
        if name.starts_with("LAKE") || name.starts_with("ELAN") || ["HOME", "XDG_CACHE_HOME"].contains(&name.as_str()) {
            parts.push(json!([name, value]));
        }
    }
    parts.sort_by_key(Value::to_string);
    format!("{:016x}", hash_of_text(&Value::from(parts).to_string())).into()
}

fn full_key(key: &Value, files: &Value) -> Value {
    format!("{:016x}", hash_of_text(&json!([key, files]).to_string())).into()
}

/// The files that decide what Lake says about the packages, with their hashes, or null for one that isn't there.
fn configuration_of(description: &Value) -> Value {
    let mut files = Vec::new();
    for package in description["packages"].as_array().into_iter().flatten().skip(1) {
        let folder = PathBuf::from(package["folder"].as_str().unwrap_or_default());
        files.extend(CONFIGURATION_FILES.map(|name| json!(folder.join(name))));
        files.push(package["configFile"].clone());
    }
    files.into_iter().map(|file| json!([file, hash_of_file(&file)])).collect()
}

fn hash_of_file(path: &Value) -> Value {
    let text = path.as_str().and_then(|path| std::fs::read(path).ok());
    text.map_or(Value::Null, |text| format!("{:016x}", hash_of_bytes(&text)).into())
}

fn ask_lake(root: &Path) -> Result<Value, String> {
    let run = |command: &mut Command| {
        let program = command.get_program().to_string_lossy().into_owned();
        let output = command.current_dir(root).stdin(std::process::Stdio::null()).output();
        let output = output.map_err(|problem| {
            format!("can't run {program}: {problem}. https://lean-lang.org/install says how to install Lean")
        })?;
        let text = String::from_utf8_lossy(&output.stdout).trim().to_string();
        if output.status.success() {
            return Ok(text);
        }
        Err(format!("{program}: {}\n{text}", String::from_utf8_lossy(&output.stderr).trim()))
    };
    let system_root = run(Command::new("lean").arg("--print-prefix"))?;
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let number = NEXT.fetch_add(1, Ordering::Relaxed);
    let folder = std::env::temp_dir().join(format!("loial-describe-{}-{number}", std::process::id()));
    let script = folder.join("describe.lean");
    std::fs::create_dir_all(&folder)
        .and_then(|()| std::fs::write(&script, DESCRIBE))
        .map_err(|problem| format!("{}: {problem}", script.display()))?;
    let library = format!("{}Lake_shared{}", std::env::consts::DLL_PREFIX, std::env::consts::DLL_SUFFIX);
    let mut command = Command::new("lake");
    // Without the project's compiled files: one with a name like those of Lean's own would hide these.
    command
        .args(["env", "env", "-u", "LEAN_PATH", "lean"])
        .arg(format!("--plugin={system_root}/lib/lean/{library}"))
        .arg("--run")
        .arg(&script);
    let answer = run(&mut command);
    let _ = std::fs::remove_dir_all(&folder);
    let answer = answer?;
    let last = answer.lines().last().unwrap_or_default();
    serde_json::from_str(last).map_err(|_| format!("unreadable answer from Lake: {answer}"))
}

fn texts(value: &Value) -> Option<Vec<String>> {
    value.as_array()?.iter().map(|text| text.as_str().map(String::from)).collect()
}

fn parse(root: &Path, key: &Value, description: &Value) -> Option<Workspace> {
    let text = |value: &Value| value.as_str().map(String::from);
    let path = |value: &Value| value.as_str().map(PathBuf::from);
    let hash = |value: &Value| u64::from_str_radix(value.as_str()?, 16).ok();
    let (_, entries) = manifest(root).ok()?;
    let mut packages = Vec::new();
    let mut libraries = Vec::new();
    for (number, package) in description["packages"].as_array()?.iter().enumerate() {
        packages.push(Package {
            name: text(&package["name"])?,
            id: package["id"].clone(),
            id_text: text(&package["idText"])?,
            id_hash: hash(&package["idHash"])?,
            folder: path(&package["folder"])?,
            is_local: number == 0
                || entries.get(package["name"].as_str()?).is_some_and(|entry| entry["type"] == "path"),
            compiled: path(&package["compiled"])?,
            code: path(&package["code"])?,
            default_targets: texts(&package["defaultTargets"])?,
        });
        for library in package["libraries"].as_array()? {
            let option = |option: &Value| Some((text(&option[0])?, option[1].clone(), text(&option[2])?));
            libraries.push(Library {
                name: text(&library["name"])?,
                is_program: library["isProgram"].as_bool()?,
                package: number,
                source: if number == 0 {
                    // It can be `src/..`, and then no file would seem to be below it.
                    let source = path(&library["source"])?;
                    source.canonicalize().unwrap_or(source)
                } else {
                    path(&library["source"])?
                },
                roots: texts(&library["roots"])?,
                globs: texts(&library["globs"])?.iter().map(|glob| Glob::parse(glob)).collect(),
                options: library["options"].as_array()?.iter().map(option).collect::<Option<_>>()?,
                arguments: texts(&library["arguments"])?,
                weak_arguments: texts(&library["weakArguments"])?,
                platform_independent: library["platformIndependent"].as_bool(),
                is_precompiled: library["isPrecompiled"].as_bool()?,
                has_targets: library["hasTargets"].as_bool()?,
            });
        }
    }
    (!packages.is_empty()).then_some(Workspace {
        key: key.to_string(),
        root: root.into(),
        lean_version: text(&description["leanVersion"])?,
        lean_text: text(&description["leanText"])?,
        lean_hash: hash(&description["leanHash"])?,
        system_root: path(&description["sysroot"])?,
        artifacts: path(&description["artifacts"])?,
        packages,
        libraries,
    })
}

#[cfg(test)]
mod tests {
    use super::{Glob, LeanArguments};

    #[test]
    fn globs_are_those_of_lake() {
        let matches = |glob: &str| ["A", "A.B", "A.B.C", "AB"].map(|module| Glob::parse(glob).matches(module));
        assert_eq!(matches("A"), [true, false, false, false]);
        assert_eq!(matches("A.+"), [false, true, true, false]);
        assert_eq!(matches("A.*"), [true, true, true, false]);
    }

    #[test]
    fn arguments_are_read_as_lean_does() {
        let parse = |text: &str| {
            let words: Vec<String> = text.split_whitespace().map(String::from).collect();
            LeanArguments::parse(&words).map(|parsed| (parsed.options.join(" "), parsed.stack_kilobytes))
        };
        assert_eq!(parse(""), Ok((String::new(), None)));
        assert_eq!(parse("-Da=1 --tstack=400 -D b=2"), Ok(("-Da=1 -Db=2".into(), Some(400))));
        assert_eq!(parse("-s400 --tstack 500 -s 600"), Ok((String::new(), Some(600))));
        for (text, reason) in [("-Da=1 -M100", "-M100"), ("--tstack=much", "--tstack=much"), ("-s", "-s"), ("x", "x")] {
            assert_eq!(parse(text), Err(reason.into()));
        }
    }
}
