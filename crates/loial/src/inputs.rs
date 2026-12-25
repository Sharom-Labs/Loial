//! What a file sees of its project: for each module that it imports, the compiled file that belongs to the source as it
//! is now, or a version that the worker has made from that source.

use crate::lake::Trace;
use crate::project::{Cache, Project};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// A version of a module that the current worker has checked and keeps in memory.
#[derive(Clone, Debug)]
pub struct Made {
    pub source: u64,
    /// The keys of the project's modules that it imports directly.
    pub inputs: Vec<(String, String)>,
    pub key: String,
    /// The compiled version that it was compared with, if there is one.
    pub baseline: Option<Arc<Trace>>,
    /// Whether importers see exactly the same as of `baseline`.
    pub same_interface: bool,
    /// Declarations that are new or gone, or that say something else than in `baseline`, directly or through others.
    pub changed: BTreeSet<String>,
    /// Whether something changed that has effects without being named, such as a `simp` lemma or a notation.
    pub has_silent_changes: bool,
    pub answer: Value,
}

#[derive(Clone, Debug)]
pub enum Input {
    Compiled {
        trace: Arc<Trace>,
        /// For the worker.
        source: Value,
        /// It was compiled against another version of a module that it sees, but its text names nothing that changed.
        is_assumed: bool,
    },
    Made(Made),
}

impl Input {
    pub fn key(&self) -> String {
        match self {
            Input::Compiled { source, .. } => source["key"].as_str().unwrap_or_default().into(),
            Input::Made(made) => made.key.clone(),
        }
    }

    fn to_json(&self) -> Value {
        match self {
            Input::Compiled { source, .. } => source.clone(),
            Input::Made(made) => json!({"key": made.key, "parts": [], "irParts": []}),
        }
    }
}

/// All modules of the project that a file sees.
#[derive(Debug, Default)]
pub struct Inputs(pub BTreeMap<String, Input>);

impl Inputs {
    pub fn to_json(&self) -> Value {
        self.0.iter().map(|(module, input)| json!([module, input.to_json()])).collect()
    }

    fn made(&self) -> impl Iterator<Item = &Made> {
        self.0.values().filter_map(|input| match input {
            Input::Made(made) => Some(made),
            Input::Compiled { .. } => None,
        })
    }

    pub fn changed_names(&self) -> BTreeSet<String> {
        self.made().flat_map(|made| made.changed.iter().cloned()).collect()
    }

    pub fn has_silent_changes(&self) -> bool {
        self.made().any(|made| made.has_silent_changes)
    }

    pub fn assumed(&self) -> Vec<&str> {
        let assumed = self.0.iter().filter(|(_, input)| matches!(input, Input::Compiled { is_assumed: true, .. }));
        assumed.map(|(module, _)| module.as_str()).collect()
    }

    pub fn keys_of_imports(&self, project: &Project, module: &str) -> Vec<(String, String)> {
        let key = |import: &str| Some((import.to_string(), self.0.get(import)?.key()));
        project.imports(module).filter_map(key).collect()
    }

    /// Finds a version of `module` that belongs to its source, when those of its imports are known. `None` if it has
    /// to be checked.
    pub fn find(
        &self,
        project: &Project,
        module: &str,
        made: &BTreeMap<String, Made>,
        cache: &mut Cache,
    ) -> Option<Input> {
        let source = &project.sources[module];
        let keys = self.keys_of_imports(project, module);
        if let Some(made) = made.get(module)
            && made.source == source.hash
            && made.inputs == keys
        {
            return Some(Input::Made(made.clone()));
        }
        let imports: Vec<_> = source.header.imports.iter().filter(|i| self.0.contains_key(&i.module)).collect();
        for compiled in project.compiled(module, cache) {
            if compiled.trace.source != source.hash {
                continue;
            }
            let was_compiled_with_these = imports.iter().all(|import| {
                let trace = match &self.0[&import.module] {
                    Input::Compiled { trace, .. } => Some(trace),
                    // These importers see proofs or code, which aren't compared.
                    Input::Made(_) if import.import_all || import.is_meta => None,
                    Input::Made(made) => made.baseline.as_ref(),
                };
                trace.is_some_and(|trace| compiled.trace.saw(&import.module, trace))
            });
            if !was_compiled_with_these {
                continue;
            }
            let closure = project.closure(module);
            let changed: Vec<&Made> = self
                .0
                .iter()
                .filter(|(name, _)| closure.contains(name.as_str()))
                .filter_map(|(_, input)| match input {
                    Input::Made(made) if !made.same_interface => Some(made),
                    _ => None,
                })
                .collect();
            if !changed.is_empty() {
                let names = changed.iter().flat_map(|made| &made.changed);
                match std::fs::read_to_string(&source.path) {
                    Ok(text) if !mentions(&text, names) => {}
                    _ => return None,
                }
            }
            let (parts, code) = compiled.paths(module);
            return Some(Input::Compiled {
                source: json!({"key": compiled.key(), "parts": parts, "irParts": code}),
                trace: compiled.trace,
                is_assumed: !changed.is_empty(),
            });
        }
        None
    }
}

/// Whether the text contains the last part of one of the names as a word. Shorter forms of a name end with it, too.
pub fn mentions<'a>(text: &str, names: impl Iterator<Item = &'a String>) -> bool {
    let words: BTreeSet<&str> = text.split(|c: char| !(c.is_alphanumeric() || "_'!?".contains(c))).collect();
    // A made-up name such as `foo._proof_1` or `instFooBar` doesn't show in a text. `foo` does.
    names.into_iter().any(|name| name.split('.').any(|part| !is_common(part) && words.contains(part)))
}

/// Parts of names that say nothing: a namespace of the whole project would be found everywhere.
fn is_common(part: &str) -> bool {
    part.is_empty() || part.chars().next().is_some_and(char::is_uppercase)
}
