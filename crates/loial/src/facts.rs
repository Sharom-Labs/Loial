//! Whether two builds have proved the same: statements, definitions, and axioms of every declaration.
//!
//! Proofs may differ, and so may the bytes of compiled files.

use crate::experiment::{Configuration, import_to_json};
use crate::module_graph::{ModuleGraph, relative_module_path};
use crate::setup::{merge_setups, read_setup};
use crate::worker::Worker;
use serde_json::{Map, Value, json};
use std::path::Path;

/// Reads the compiled files of runs, and writes what they say beside them.
pub fn write_facts(configuration: &Configuration, runs: &[String]) -> Result<(), String> {
    let graph = ModuleGraph::read(&configuration.source_roots, &configuration.modules)?;
    let setup_path = |module: &str| configuration.setup_root.join(relative_module_path(module, "setup.json"));
    let setups = configuration.modules.iter().map(|m| read_setup(&setup_path(m))).collect::<Result<Vec<_>, _>>()?;
    let merged = merge_setups(&setups)?;
    let start = |is_module: bool| -> Result<Worker, String> {
        let mut worker = Worker::start(configuration.command(&configuration.worker))?;
        let request = json!({"command": "load", "setup": merged, "isModule": is_module, "files": []});
        worker.ask(&request, configuration.time_limit)?;
        Ok(worker)
    };
    let mut current: Option<Worker> = None;
    for module in &configuration.modules {
        let index = graph.find(module).ok_or_else(|| format!("{module} doesn't exist"))?;
        let header = &graph.modules[index].header;
        let imports: Vec<Value> = header.imports.iter().map(import_to_json).collect();
        let path =
            |run: &String, extension| configuration.output.join(run).join(relative_module_path(module, extension));
        let present: Vec<&String> = runs.iter().filter(|run| path(run, "olean").exists()).collect();
        if present.is_empty() {
            continue;
        }
        let oleans: Vec<_> = present.iter().map(|run| path(run, "olean")).collect();
        let request = json!({"command": "facts", "imports": imports, "oleans": oleans});
        let known = current.as_mut().map(|worker| worker.ask(&request, configuration.time_limit));
        let answer = match known {
            Some(Ok(answer)) => answer,
            // The process of another file can be the wrong one for this file.
            Some(Err(_)) | None => {
                let worker = current.insert(start(header.is_module)?);
                worker.ask(&request, configuration.time_limit)?
            }
        };
        for (number, run) in present.iter().enumerate() {
            let target = path(run, "facts");
            std::fs::write(&target, answer.value["facts"][number].to_string())
                .map_err(|e| format!("{}: {e}", target.display()))?;
        }
    }
    Ok(())
}

/// What differs between two builds of a module.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Difference {
    pub declarations: usize,
    /// Declarations that only one build has, or that say something else or need other axioms.
    pub changed: Vec<String>,
    /// Extensions with other entries. These can matter to later files, for example instances and `simp` lemmas.
    pub entries: Vec<String>,
    /// Declarations that Lean has added and that aren't compared by themselves, in both builds.
    pub left_out: [u64; 2],
}

pub fn compare(left: &Value, right: &Value) -> Difference {
    let empty = Map::new();
    let of = |facts: &'_ Value, part: &str| facts[part].as_object().cloned().unwrap_or_else(|| empty.clone());
    let differing = |part: &str| {
        let (left, right) = (of(left, part), of(right, part));
        let mut names: Vec<String> = left.keys().chain(right.keys()).cloned().collect();
        names.sort_unstable();
        names.dedup();
        names.retain(|name| left.get(name) != right.get(name));
        names
    };
    Difference {
        declarations: of(left, "declarations").len(),
        changed: differing("declarations"),
        entries: differing("contents"),
        left_out: [left, right].map(|facts| facts["leftOut"].as_u64().unwrap_or(0)),
    }
}

pub fn read_facts(folder: &Path, run: &str, module: &str) -> Option<Value> {
    let text = std::fs::read_to_string(folder.join(run).join(relative_module_path(module, "facts"))).ok()?;
    serde_json::from_str(&text).ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn statements_axioms_and_missing_names_count() {
        let left = json!({"declarations": {"a": ["1", []], "b": ["2", []], "c": ["3", []]}, "contents": {"simp": "1"}});
        let right = json!({"declarations": {"a": ["1", []], "b": ["2", ["sorryAx"]], "d": ["3", []]}, "contents": {"simp": "2"}});
        let difference = compare(&left, &right);
        assert_eq!(difference.declarations, 3);
        assert_eq!(difference.changed, ["b", "c", "d"]);
        assert_eq!(difference.entries, ["simp"]);
        assert_eq!(compare(&left, &left), Difference { declarations: 3, ..Difference::default() });
    }
}
