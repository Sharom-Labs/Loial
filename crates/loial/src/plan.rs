//! What to check when, and which files share a loaded set of imports.

use crate::header::{Header, Import};
use crate::module_graph::{ModuleGraph, ModuleIndex};
use crate::visibility::{Visibility, visible_modules};
use loial_decide::rounds_before;
use std::collections::HashMap;

/// Files that one worker checks from one loaded state.
#[derive(Clone, Debug)]
pub struct Group {
    /// What the worker loads.
    pub header: Header,
    pub files: Vec<ModuleIndex>,
}

/// The rounds of a plan. A file's imports are finished before its round starts.
pub type Rounds = Vec<Vec<Group>>;

/// Splits the files into rounds: a file comes one round after the last of the given files that it needs.
fn split_into_rounds(graph: &ModuleGraph, files: &[ModuleIndex]) -> Vec<Vec<ModuleIndex>> {
    let mut is_requested = vec![false; graph.modules.len()];
    for &file in files {
        is_requested[file] = true;
    }
    let imports: Vec<Vec<ModuleIndex>> = graph.modules.iter().map(|module| module.imports.clone()).collect();
    let mut rounds: Vec<Vec<ModuleIndex>> = Vec::new();
    for (file, before) in rounds_before(&imports, &is_requested).into_iter().enumerate() {
        if is_requested[file] {
            rounds.resize_with(rounds.len().max(before + 1), Vec::new);
            rounds[before].push(file);
        }
    }
    rounds
}

/// Groups files with the same import lines, in the same order. Every file sees exactly what it imports.
///
/// The order counts because Lean numbers the loaded modules, and registers their extensions, in import order.
pub fn plan_same_imports(graph: &ModuleGraph, files: &[ModuleIndex]) -> Rounds {
    split_into_rounds(graph, files).into_iter().map(|round| group_by_header(graph, &round)).collect()
}

fn group_by_header(graph: &ModuleGraph, files: &[ModuleIndex]) -> Vec<Group> {
    let mut groups: Vec<Group> = Vec::new();
    let mut group_of: HashMap<&Header, usize> = HashMap::new();
    for &file in files {
        let header = &graph.modules[file].header;
        let group = *group_of.entry(header).or_insert_with(|| {
            groups.push(Group { header: header.clone(), files: Vec::new() });
            groups.len() - 1
        });
        groups[group].files.push(file);
    }
    groups
}

/// Groups files that need nearly the same modules, and loads what any of them needs.
///
/// A file joins a group only if no file of the group then loads more than `extra_modules` modules beyond its own.
pub fn plan_shared_superset(graph: &ModuleGraph, files: &[ModuleIndex], extra_modules: usize) -> Rounds {
    let plan_round = |round: Vec<ModuleIndex>| {
        let mut candidates: Vec<Candidate> = Vec::new();
        for group in group_by_header(graph, &round) {
            let next = Candidate::new(graph, group);
            let merged = candidates.iter().enumerate().find_map(|(position, candidate)| {
                Some((position, candidate.merged_with(graph, &next, extra_modules)?))
            });
            match merged {
                Some((position, merged)) => candidates[position] = merged,
                None => candidates.push(next),
            }
        }
        candidates.into_iter().map(|candidate| candidate.group).collect()
    };
    split_into_rounds(graph, files).into_iter().map(plan_round).collect()
}

struct Candidate {
    group: Group,
    loaded: usize,
    /// The smallest number of modules that a file of the group loads on its own.
    smallest: usize,
}

impl Candidate {
    fn new(graph: &ModuleGraph, group: Group) -> Candidate {
        let loaded = count_loaded(&visible_with(graph, &group.header));
        Candidate { group, loaded, smallest: loaded }
    }

    fn merged_with(&self, graph: &ModuleGraph, other: &Candidate, extra_modules: usize) -> Option<Candidate> {
        let (left, right) = (&self.group.header, &other.group.header);
        // `import all` shows private data, which other files must not see.
        let shows_private_data = |header: &Header| !header.is_module || header.imports.iter().any(|i| i.import_all);
        if shows_private_data(left) || shows_private_data(right) || left.is_prelude != right.is_prelude {
            return None;
        }
        // The union is at least as large as its largest part, which is quick to check.
        let smallest = self.smallest.min(other.smallest);
        if self.loaded.max(other.loaded) > smallest + extra_modules {
            return None;
        }
        let header = Header { imports: union_of_imports(&left.imports, &right.imports), ..left.clone() };
        let visible = visible_with(graph, &header);
        let loaded = count_loaded(&visible);
        let files: Vec<ModuleIndex> = self.group.files.iter().chain(&other.group.files).copied().collect();
        // A file can't be checked where its own compiled version is loaded.
        if loaded > smallest + extra_modules || files.iter().any(|&file| visible[file].is_loaded()) {
            return None;
        }
        Some(Candidate { group: Group { header, files }, loaded, smallest })
    }
}

/// The visibility of every module for a file with this header, whose imports are all in the graph.
pub fn visible_with(graph: &ModuleGraph, header: &Header) -> Vec<Visibility> {
    let index_of = |import: &Import| graph.find(&import.module).expect("the graph contains the imports of its modules");
    let imports: Vec<ModuleIndex> = header.imports.iter().map(index_of).collect();
    visible_modules(graph, header, &imports)
}

pub fn count_loaded(visible: &[Visibility]) -> usize {
    visible.iter().filter(|module| module.is_loaded()).count()
}

/// The imports of `left`, then those that only `right` has. `public` wins over its absence. `meta` and ordinary
/// imports stay separate, because neither contains the other.
fn union_of_imports(left: &[Import], right: &[Import]) -> Vec<Import> {
    let mut union = left.to_vec();
    for import in right {
        match union.iter_mut().find(|known| known.module == import.module && known.is_meta == import.is_meta) {
            Some(known) => known.is_exported |= import.is_exported,
            None => union.push(import.clone()),
        }
    }
    union
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::SourceTree;

    fn library() -> ModuleGraph {
        SourceTree::new(&[
            ("Init", "module\nprelude"),
            ("Base", "module"),
            ("Extra", "module"),
            ("First", "module\npublic import Base"),
            ("Second", "module\npublic import Base"),
            ("Third", "module\npublic import Base\nimport Extra"),
            ("Private", "module\nimport all Base"),
            ("Last", "module\npublic import First\npublic import Third"),
        ])
        .graph(&["Second", "Private", "Last"])
    }

    fn files(graph: &ModuleGraph, names: &[&str]) -> Vec<ModuleIndex> {
        names.iter().map(|name| graph.find(name).unwrap()).collect()
    }

    /// The plan as text: `|` between rounds, `/` between groups.
    fn shown(graph: &ModuleGraph, rounds: &Rounds) -> String {
        let group = |group: &Group| {
            group.files.iter().map(|&file| graph.modules[file].name.as_str()).collect::<Vec<_>>().join(" ")
        };
        let round = |round: &Vec<Group>| round.iter().map(group).collect::<Vec<_>>().join(" / ");
        rounds.iter().map(round).collect::<Vec<_>>().join(" | ")
    }

    #[test]
    fn files_with_the_same_header_share_a_group() {
        let graph = library();
        let rounds = plan_same_imports(&graph, &files(&graph, &["First", "Second", "Third", "Last"]));
        assert_eq!(shown(&graph, &rounds), "Second First / Third | Last");
    }

    #[test]
    fn rounds_count_only_requested_files() {
        let graph = library();
        assert_eq!(shown(&graph, &plan_same_imports(&graph, &files(&graph, &["Last"]))), "Last");
    }

    #[test]
    fn supersets_respect_the_limit_and_private_data() {
        let graph = library();
        let requested = files(&graph, &["First", "Second", "Third", "Private"]);
        let with_limit = |limit| shown(&graph, &plan_shared_superset(&graph, &requested, limit));
        assert_eq!(with_limit(0), "Second First / Private / Third");
        assert_eq!(with_limit(1), "Second First Third / Private");
    }

    #[test]
    fn a_superset_never_contains_its_own_files() {
        let graph = library();
        let candidate = |name| Candidate::new(&graph, group_by_header(&graph, &files(&graph, &[name])).remove(0));
        assert!(candidate("First").merged_with(&graph, &candidate("Last"), 1000).is_none());
    }
}
