//! How long a full build takes at least, and which files limit it.

use crate::experiment::Configuration;
use crate::module_graph::{ModuleGraph, ModuleIndex};
use crate::setup::read_setup;
use loial_decide::schedule::{Cost, Machine, critical_chain, guess_cost, lower_bounds, saved_by_split, simulate};
use serde_json::Value;
use std::fmt::Write;
use std::path::Path;

/// `costs` is a JSON object from module names to what their last check needed. Files that aren't in it get a guess.
pub fn describe_limits(configuration: &Configuration, costs: &Path, machine: Machine) -> Result<String, String> {
    let graph = ModuleGraph::read(&configuration.source_roots, &configuration.modules)?;
    let (files, imports) = imports_between(&graph, &configuration.modules);
    let known = read_setup(costs)?;
    let (costs, is_guess) = costs_of(&graph, &files, &known)?;
    let timeline = simulate(&imports, &costs, machine).ok_or("the files aren't in the order of their imports")?;
    let (chain, work) = lower_bounds(&imports, &costs, machine);
    let mut text = String::new();
    let seconds = |milliseconds: u64| milliseconds as f64 / 1000.0;
    let mut line = |content: std::fmt::Arguments| writeln!(text, "{content}").expect("writing to a string can't fail");
    let guesses = is_guess.iter().filter(|is_guess| **is_guess).count();
    line(format_args!("{} files, {guesses} of them with a guessed cost", files.len()));
    line(format_args!("planned: {:.0} s with {} cores", seconds(timeline.total), machine.cores));
    line(format_args!("at least: {:.0} s for all work on all cores", seconds(work)));
    line(format_args!("at least: {:.0} s for the longest chain:", seconds(chain)));
    let milliseconds: Vec<u64> = costs.iter().map(|cost| cost.on(machine).milliseconds).collect();
    for file in critical_chain(&imports, &milliseconds) {
        let saved = saved_by_split(&imports, &milliseconds, file);
        let name = &graph.modules[files[file]].name;
        let mark = if is_guess[file] { "guessed, " } else { "" };
        let time = seconds(milliseconds[file]);
        line(format_args!("  {time:7.1} s  {name} ({mark}split in two: {:.1} s less)", seconds(saved)));
    }
    Ok(text)
}

/// The files in dependency order, and for each of them the others that it needs, by their position in this order.
/// Modules outside the project count as finished, but a path through them is kept.
fn imports_between(graph: &ModuleGraph, modules: &[String]) -> (Vec<ModuleIndex>, Vec<Vec<usize>>) {
    let mut files: Vec<ModuleIndex> = modules.iter().filter_map(|module| graph.find(module)).collect();
    files.sort_unstable();
    files.dedup();
    let mut position_of = vec![None; graph.modules.len()];
    files.iter().enumerate().for_each(|(position, &file)| position_of[file] = Some(position));
    let mut behind: Vec<Vec<usize>> = Vec::with_capacity(graph.modules.len());
    for module in &graph.modules {
        let mut needed: Vec<usize> = Vec::new();
        for &import in &module.imports {
            match position_of[import] {
                Some(position) => needed.push(position),
                None => needed.extend(&behind[import]),
            }
        }
        needed.sort_unstable();
        needed.dedup();
        behind.push(needed);
    }
    let imports = files.iter().map(|&file| behind[file].clone()).collect();
    (files, imports)
}

/// Similar files are those in the same folder, or all files if none there has a known cost.
fn costs_of(graph: &ModuleGraph, files: &[ModuleIndex], known: &Value) -> Result<(Vec<Cost>, Vec<bool>), String> {
    let known_cost = |file: ModuleIndex| -> Option<Cost> {
        let cost = &known[&graph.modules[file].name];
        let number = |field: &str| cost[field].as_u64();
        Some(Cost { milliseconds: number("milliseconds")?, cores: number("cores")?, megabytes: number("megabytes")? })
    };
    let size = |file: ModuleIndex| std::fs::metadata(&graph.modules[file].source).map(|data| data.len()).unwrap_or(0);
    let mut costs = Vec::new();
    let mut is_guess = Vec::new();
    for &file in files {
        is_guess.push(known_cost(file).is_none());
        if let Some(cost) = known_cost(file) {
            costs.push(cost);
            continue;
        }
        let folder = graph.modules[file].source.parent();
        let in_folder = |other: &&ModuleIndex| graph.modules[**other].source.parent() == folder;
        let mut similar: Vec<(u64, Cost)> =
            files.iter().filter(in_folder).filter_map(|&other| Some((size(other), known_cost(other)?))).collect();
        if similar.is_empty() {
            similar = files.iter().filter_map(|&other| Some((size(other), known_cost(other)?))).collect();
        }
        let guess = |part: fn(&Cost) -> u64| {
            let pairs: Vec<(u64, u64)> = similar.iter().map(|(size, cost)| (*size, part(cost))).collect();
            guess_cost(size(file), &pairs).ok_or("no file has a known cost")
        };
        // Cores and memory hardly depend on the size, so the largest of the similar files is the careful guess.
        let largest = |part: fn(&Cost) -> u64| similar.iter().map(|(_, cost)| part(cost)).max().unwrap_or(1);
        costs.push(Cost {
            milliseconds: guess(|cost| cost.milliseconds)?,
            cores: largest(|cost| cost.cores),
            megabytes: largest(|cost| cost.megabytes),
        });
    }
    Ok((costs, is_guess))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::SourceTree;
    use serde_json::json;

    #[test]
    fn paths_through_other_modules_are_kept() {
        let tree = SourceTree::new(&[
            ("Init", "module\nprelude"),
            ("First", "module"),
            ("Outside", "module\nimport First"),
            ("Last", "module\nimport Outside"),
        ]);
        let graph = tree.graph(&["Last"]);
        let (files, imports) = imports_between(&graph, &["Last".into(), "First".into()]);
        assert_eq!(files.len(), 2);
        assert_eq!(imports, [vec![], vec![0]]);
    }

    #[test]
    fn unknown_files_cost_as_much_as_similar_ones() {
        let tree = SourceTree::new(&[
            ("Init", "module\nprelude"),
            ("Folder.Known", "module      "),
            ("Folder.Unknown", "module"),
            ("Other", "module"),
        ]);
        let graph = tree.graph(&["Folder.Known", "Folder.Unknown", "Other"]);
        let files: Vec<ModuleIndex> =
            ["Folder.Known", "Folder.Unknown", "Other"].iter().map(|name| graph.find(name).unwrap()).collect();
        let known = json!({
            "Folder.Known": {"milliseconds": 1200, "cores": 2, "megabytes": 900},
            "Other": {"milliseconds": 7, "cores": 1, "megabytes": 100},
        });
        let (costs, is_guess) = costs_of(&graph, &files, &known).unwrap();
        assert_eq!(is_guess, [false, true, false]);
        assert_eq!(costs[1], Cost { milliseconds: 600, cores: 2, megabytes: 900 });
    }
}
