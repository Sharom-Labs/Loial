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
    let merged = configuration.output.join("facts.setup.json");
    std::fs::write(&merged, merge_setups(&setups)?.to_string()).map_err(|e| format!("{}: {e}", merged.display()))?;
    let mut worker = Worker::start(configuration.command(&configuration.worker))?;
    let mut is_loaded = false;
    for module in &configuration.modules {
        let index = graph.find(module).ok_or_else(|| format!("{module} doesn't exist"))?;
        let header = &graph.modules[index].header;
        let imports: Vec<Value> = header.imports.iter().map(import_to_json).collect();
        if !is_loaded {
            let request = json!({"command": "load", "setup": merged, "isModule": header.is_module, "imports": imports});
            ask(&mut worker, &request, configuration)?;
            is_loaded = true;
        }
        let path =
            |run: &String, extension| configuration.output.join(run).join(relative_module_path(module, extension));
        let present: Vec<&String> = runs.iter().filter(|run| path(run, "olean").exists()).collect();
        let oleans: Vec<_> = present.iter().map(|run| path(run, "olean")).collect();
        let answer =
            ask(&mut worker, &json!({"command": "facts", "imports": imports, "oleans": oleans}), configuration)?;
        for (number, run) in present.iter().enumerate() {
            let target = path(run, "facts");
            std::fs::write(&target, answer["facts"][number].to_string())
                .map_err(|e| format!("{}: {e}", target.display()))?;
        }
    }
    Ok(())
}

fn ask(worker: &mut Worker, request: &Value, configuration: &Configuration) -> Result<Value, String> {
    let answer = worker.ask(request, configuration.time_limit)?;
    match answer.value["error"].as_str() {
        Some(problem) => Err(problem.into()),
        None => Ok(answer.value),
    }
}

/// What differs between two builds of a module.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Difference {
    pub declarations: usize,
    /// Declarations that only one build has, or that say something else or need other axioms.
    pub changed: Vec<String>,
    /// Extensions with another number of entries. Their entries can matter to later files, for example `simp` lemmas.
    pub entries: Vec<String>,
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
        entries: differing("entries"),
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
        let left = json!({"declarations": {"a": ["1", []], "b": ["2", []], "c": ["3", []]}, "entries": {"simp": 1}});
        let right = json!({"declarations": {"a": ["1", []], "b": ["2", ["sorryAx"]], "d": ["3", []]}, "entries": {}});
        let difference = compare(&left, &right);
        assert_eq!(difference.declarations, 3);
        assert_eq!(difference.changed, ["b", "c", "d"]);
        assert_eq!(difference.entries, ["simp"]);
        assert_eq!(compare(&left, &left), Difference { declarations: 3, ..Difference::default() });
    }
}
