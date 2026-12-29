//! Lake's record of a compiled module: a hash of everything that the module was made from, and hashes of what was made.
//!
//! Loial computes the same as Lake, so each accepts the compiled files of the other.

use crate::header::{Header, Import};
use crate::lake::{START, hash_of_text, mix, mix_all};
use crate::module_graph::relative_module_path;
use crate::project::Cache;
use crate::workspace::{Library, Workspace};
use serde_json::{Value, json};
use std::path::{Path, PathBuf};

/// The compiled files of a module: `.olean`, and in the module system also `.olean.server`, `.olean.private`, `.ir.sig`,
/// and `.ir`.
pub const PARTS: [&str; 5] = ["olean", "olean.server", "olean.private", "ir.sig", "ir"];

/// What a compiled module shows to those that import it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Interface {
    /// The hashes of `PARTS`.
    pub parts: Vec<u64>,
    imports: Imported,
}

/// Lake's hashes of everything that a module's imports show, for each way to import the module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Imported {
    public: u64,
    meta: u64,
    all: u64,
    /// For files without `module`.
    legacy: u64,
    /// What code generation reads.
    signatures: u64,
}

/// How a file sees an import.
#[derive(Clone, Copy)]
enum View {
    Public,
    Meta,
    All,
    Legacy,
    Signatures,
}

impl Interface {
    fn is_module(&self) -> bool {
        self.parts.len() == PARTS.len()
    }

    /// What Lake calls the hash of the import's own files, and that of its imports.
    fn seen(&self, view: View) -> [(&'static str, u64); 2] {
        let of = |numbers: &[usize]| mix_all(numbers.iter().filter_map(|&number| self.parts.get(number)).copied());
        let all: &[usize] = if self.is_module() { &[0, 1, 2, 3, 4] } else { &[0] };
        match view {
            View::Public => [(" transitive imports (public)", self.imports.public), (":importArts", of(&[0]))],
            View::Meta => [(" transitive imports (meta)", self.imports.meta), (":importArts (meta)", of(&[0, 3, 4]))],
            View::All => [(" transitive imports (all)", self.imports.all), (":importAllArts", of(all))],
            View::Legacy => [(" transitive imports (legacy)", self.imports.legacy), (":importAllArts", of(all))],
            View::Signatures => {
                [(" transitive imports (leanir)", self.imports.signatures), (":importArts (leanir)", of(&[0, 3]))]
            }
        }
    }
}

fn hex(hash: u64) -> String {
    format!("{hash:016x}")
}

/// Everything that a module is made from, for Lake.
pub struct Inputs {
    pub hash: u64,
    parts: [Tree; 9],
    imported: Imported,
}

impl Inputs {
    /// `imports` has the header's imports that belong to a package, in their order.
    pub fn new(
        workspace: &Workspace,
        library: &Library,
        module: &str,
        source: (&Path, u64),
        header: &Header,
        imports: &[(&Import, &Interface)],
    ) -> Inputs {
        let package = &workspace.packages[library.package];
        let mut imported = Imported { public: START, meta: START, all: START, legacy: START, signatures: START };
        let mut direct = Vec::new();
        let mut signatures = Vec::new();
        for (import, interface) in imports {
            let add = |hash: &mut u64, view: View| {
                *hash = interface.seen(view).iter().fold(*hash, |hash, (_, part)| mix(hash, *part));
            };
            let own = if import.is_meta { View::Meta } else { View::Public };
            let view = match (header.is_module, import.import_all) {
                (false, _) => View::Legacy,
                (_, true) => View::All,
                _ => own,
            };
            let named = |view: View| {
                interface.seen(view).map(|(name, hash)| Tree::Leaf((format!("{}{name}", import.module), hash)))
            };
            direct.extend(named(view));
            signatures.extend(named(if import.import_all { View::All } else { View::Signatures }));
            add(&mut imported.legacy, View::Legacy);
            add(&mut imported.all, if import.import_all { View::All } else { own });
            add(&mut imported.meta, View::Meta);
            if import.is_exported {
                add(&mut imported.public, own);
                add(&mut imported.signatures, View::Signatures);
            }
        }
        let mut dependencies = vec![
            Tree::Node(
                format!("{}/{}:extraDep", package.name, library.name),
                vec![Tree::Leaf((format!("@{}:extraDep", package.name), START))],
            ),
            Tree::Node("imports".into(), direct),
        ];
        // From 4.38 on, Lean also reads the signatures of the imports' code. `Plan::only_lake` leaves the libraries to Lake that
        // postpone the generation of code.
        if header.is_module && workspace.minor_version() >= 38 {
            dependencies.push(Tree::Node("imports (leanir)".into(), signatures));
        }
        let nothing = |name: &str| (name.to_string(), START);
        let arguments = format!("Module.leanArgs: #[{}]", library.arguments.join(", "));
        let options = library.options.iter().map(|(name, _, value)| format!("-D{name}={value}"));
        let is_module = if header.is_module { 11 } else { 13 };
        let tree = [
            Tree::Node("deps".into(), dependencies),
            Tree::Node(
                "libs".into(),
                ["import dynlibs", "package external libraries", "module dynlibs", "module plugins"]
                    .map(|name| Tree::Leaf(nothing(name)))
                    .into(),
            ),
            Tree::Leaf((workspace.lean_text.clone(), workspace.lean_hash)),
            Tree::Leaf((source.0.display().to_string(), source.1)),
            Tree::Node(
                "options".into(),
                options.map(|option| Tree::Leaf((option.clone(), hash_of_text(&option)))).collect(),
            ),
            Tree::Leaf((format!("isModule: {}", header.is_module), mix(START, is_module))),
            Tree::Leaf((format!("Module.name: {module}"), mix(START, name_hash(module)))),
            Tree::Leaf((format!("Package.id?: {}", package.id_text), package.id_hash)),
            Tree::Leaf((arguments, mix_all(library.arguments.iter().map(|argument| hash_of_text(argument))))),
        ];
        let hash = mix_all(tree.iter().map(Tree::hash));
        Inputs { hash, parts: tree, imported }
    }

    /// The parts of the hash, as Lake writes them down.
    fn to_json(&self) -> Value {
        self.parts.iter().map(Tree::to_json).collect()
    }

    /// The same without the place of the source file, for comparing two folders.
    pub fn content(&self) -> Value {
        let is_source = |place: usize| place == 3;
        let part = |(place, part): (usize, &Tree)| match part {
            Tree::Leaf((_, hash)) if is_source(place) => Tree::Leaf(("source".into(), *hash)).to_json(),
            part => part.to_json(),
        };
        self.parts.iter().enumerate().map(part).collect()
    }

    /// What importers see after the module was made.
    pub fn interface(&self, parts: Vec<u64>) -> Interface {
        Interface { parts, imports: self.imported }
    }
}

enum Tree {
    Leaf((String, u64)),
    Node(String, Vec<Tree>),
}

impl Tree {
    fn hash(&self) -> u64 {
        match self {
            Tree::Leaf((_, hash)) => *hash,
            Tree::Node(_, parts) => mix_all(parts.iter().map(Tree::hash)),
        }
    }

    fn to_json(&self) -> Value {
        match self {
            Tree::Node(name, parts) if !parts.is_empty() => {
                json!([name, parts.iter().map(Tree::to_json).collect::<Vec<_>>()])
            }
            Tree::Leaf((name, _)) | Tree::Node(name, _) => json!([name, hex(self.hash())]),
        }
    }
}

/// Lean's hash of a name.
fn name_hash(name: &str) -> u64 {
    let path = relative_module_path(name, "");
    // The path ends with the dot of the missing extension.
    let path = path.to_string_lossy();
    let parts = path.strip_suffix('.').unwrap_or(&path).split('/');
    parts.fold(START, |hash, part| mix(hash, crate::lake::string_hash(part.as_bytes())))
}

/// Hashes of a module's compiled files.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Outputs {
    pub parts: Vec<u64>,
    pub ilean: u64,
    pub c: u64,
}

/// What Lake or Loial has written down beside the compiled files.
pub struct Record {
    /// `Inputs::hash` at that time.
    pub inputs: u64,
    pub outputs: Outputs,
    pub sorry: Sorry,
}

/// What Lean's messages say of `sorry`. For an `example`, nothing else does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sorry {
    NotNamed,
    Named,
    /// Only `lean` could check the file, and it can have been silent.
    MayBeHidden,
}

/// The start of Lean's warning.
const SORRY_WARNING: &str = "declaration uses `";
/// The start of the note that Loial puts beside Lean's messages, for later builds.
const HIDDEN_SORRY_NOTE: &str = "`sorry` may be hidden here: ";

impl Sorry {
    fn in_messages<'a>(messages: impl Iterator<Item = &'a str>) -> Sorry {
        let mut found = Sorry::NotNamed;
        for message in messages {
            if message.contains(SORRY_WARNING) {
                return Sorry::Named;
            }
            if message.contains(HIDDEN_SORRY_NOTE) {
                found = Sorry::MayBeHidden;
            }
        }
        found
    }

    /// What is to be added to the messages of `lean` for a file without errors. A worker keeps the warning on for each
    /// `example`, but `lean` follows the file. `was_seen`: a worker has seen a `sorry` that isn't in the text, and as `lean` has no
    /// error, it isn't what is left of one. `can_be_silent`: the file or the options can hide one.
    pub fn missing_message(messages: &[Value], was_seen: bool, can_be_silent: bool) -> Option<Value> {
        let texts = messages.iter().filter_map(|message| message["data"].as_str());
        if Sorry::in_messages(texts) == Sorry::Named {
            return None;
        }
        let (severity, text) = if was_seen {
            ("warning", format!("{SORRY_WARNING}sorry`, and the warning about it is off"))
        } else if can_be_silent {
            // As a warning, it would stop `lake build --wfail` for a word in a comment.
            let reason = "only `lean` could check this file, and the warning about `sorry` can be off";
            ("information", format!("{HIDDEN_SORRY_NOTE}{reason}"))
        } else {
            return None;
        };
        Some(json!({"severity": severity, "data": text, "pos": {"line": 1, "column": 0}}))
    }

    /// Why the file doesn't count as proved, if no declaration explains it.
    pub fn reason(self) -> Option<&'static str> {
        match self {
            Sorry::NotNamed => None,
            Sorry::Named => Some("`sorry` in a command without a name"),
            Sorry::MayBeHidden => Some(
                "a possibly hidden `sorry`: only `lean` could check the file, and the warning about `sorry` can be off",
            ),
        }
    }
}

impl Record {
    pub fn read(path: &Path) -> Option<Record> {
        let record: Value = serde_json::from_str(&std::fs::read_to_string(path).ok()?).ok()?;
        let hash = |value: &Value| u64::from_str_radix(value.as_str()?.split('.').next()?, 16).ok();
        let outputs = &record["outputs"];
        let mut parts = outputs["o"].as_array()?.iter().map(hash).collect::<Option<Vec<_>>>()?;
        if outputs["m"] == true {
            parts.extend([hash(&outputs["rs"])?, hash(&outputs["r"])?]);
        }
        (parts.len() == 1 || parts.len() == PARTS.len()).then_some(())?;
        let outputs = Outputs { parts, ilean: hash(&outputs["i"])?, c: hash(&outputs["c"])? };
        let messages = record["log"].as_array().into_iter().flatten().filter_map(|entry| entry["message"].as_str());
        let sorry = Sorry::in_messages(messages);
        Some(Record { inputs: hash(&record["depHash"])?, outputs, sorry })
    }

    /// The record in Lake's format. `log` has what Lake shows when it meets the module again.
    pub fn to_json(inputs: &Inputs, outputs: &Outputs, log: &[Value]) -> Value {
        let name = |hash: u64, extension: &str| format!("{}.{extension}", hex(hash));
        let is_module = outputs.parts.len() == PARTS.len();
        let names: Vec<String> = outputs.parts.iter().zip(PARTS).map(|(hash, part)| name(*hash, part)).collect();
        let mut described = json!({
            "m": is_module,
            "o": names.iter().take(3).collect::<Vec<_>>(),
            "i": name(outputs.ilean, "ilean"),
            "c": name(outputs.c, "c"),
        });
        if let [_, _, _, signature, code] = &names[..] {
            described["rs"] = signature.clone().into();
            described["r"] = code.clone().into();
        }
        json!({
            "schemaVersion": "2025-09-10",
            "depHash": hex(inputs.hash),
            "inputs": inputs.to_json(),
            "outputs": described,
            "log": log,
            "synthetic": false,
        })
    }
}

/// Lake keeps the hash of a file beside it.
pub fn hash_path(path: &Path) -> PathBuf {
    let mut beside = path.as_os_str().to_owned();
    beside.push(".hash");
    beside.into()
}

/// Where the compiled file with a hash is: in the package's folder, or in Lake's cache.
pub fn locate(
    folder: &Path,
    artifacts: &Path,
    module: &str,
    extension: &str,
    hash: u64,
    cache: &Cache,
) -> Option<PathBuf> {
    let local = folder.join(relative_module_path(module, extension));
    // Where Lake has written down the hash of the file itself, it has to be this one.
    let is_this = || cache.hash_text(&hash_path(&local)).is_none_or(|text| *text == *hex(hash));
    if local.is_file() && is_this() {
        return Some(local);
    }
    let cached = artifacts.join(format!("{}.{extension}", hex(hash)));
    cached.is_file().then_some(cached)
}
