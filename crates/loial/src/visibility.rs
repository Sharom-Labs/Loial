//! Which modules Lean loads for a file, and how much of each it can see.
//!
//! The rules are those of `Lean.importModulesCore` (Lean v4.36.0, `Lean/Environment.lean`, from line 2472). The result
//! is a least fixed point, so the order of the visits doesn't matter.

use crate::header::Header;
use crate::module_graph::{ModuleGraph, ModuleIndex};

/// How a file sees one module.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Visibility {
    /// Its private data, too (`import all`, or any import of a file without `module`).
    pub private_data: bool,
    /// In statements and exposed definitions, not only in proofs.
    pub exported: bool,
    /// Its constants and extension entries, not only its compiled code.
    pub data: bool,
    /// Its code can run while the file is checked, with the code of everything that it imports.
    pub code: bool,
}

impl Visibility {
    pub fn is_loaded(self) -> bool {
        self.data || self.code || self.private_data
    }

    fn join(self, other: Visibility) -> Visibility {
        Visibility {
            private_data: self.private_data || other.private_data,
            exported: self.exported || other.exported,
            data: self.data || other.data,
            code: self.code || other.code,
        }
    }
}

/// The visibility of every module of the graph for a file with the given header.
pub fn visible_modules(graph: &ModuleGraph, header: &Header, imports: &[ModuleIndex]) -> Vec<Visibility> {
    let mut search = Search {
        ignores_module_system: !header.is_module,
        visible: vec![Visibility::default(); graph.modules.len()],
        open: Vec::new(),
    };
    let root = Visibility { private_data: true, exported: true, data: true, code: false };
    search.follow(header, imports, root);
    while let Some(index) = search.open.pop() {
        let module = &graph.modules[index];
        search.follow(&module.header, &module.imports, search.visible[index]);
    }
    search.visible
}

struct Search {
    ignores_module_system: bool,
    visible: Vec<Visibility>,
    /// Modules whose imports have to be visited (again).
    open: Vec<ModuleIndex>,
}

impl Search {
    fn follow(&mut self, header: &Header, imports: &[ModuleIndex], from: Visibility) {
        for (import, &target) in header.imports.iter().zip(imports) {
            let data = from.data && (import.is_exported || from.private_data);
            let found = Visibility {
                data,
                private_data: self.ignores_module_system || (from.private_data && import.import_all),
                // Without `module`, there is only one scope, and everything is in it.
                exported: self.ignores_module_system || (from.exported && import.is_exported),
                code: from.code || (data && import.is_meta),
            };
            let joined = self.visible[target].join(found);
            if found.is_loaded() && joined != self.visible[target] {
                self.visible[target] = joined;
                self.open.push(target);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::SourceTree;

    fn seen_from_top(modules: &[(&str, &str)], name: &str) -> Visibility {
        let mut all = vec![("Init", "module\nprelude")];
        all.extend_from_slice(modules);
        let graph = SourceTree::new(&all).graph(&["Top"]);
        let top = &graph.modules[graph.find("Top").unwrap()];
        visible_modules(&graph, &top.header, &top.imports)[graph.find(name).unwrap()]
    }

    #[test]
    fn private_imports_stop_at_the_next_module() {
        let modules = [("Deep", "module"), ("Middle", "module\nimport Deep"), ("Top", "module\npublic import Middle")];
        assert!(!seen_from_top(&modules, "Deep").is_loaded());
        let public = Visibility { exported: true, data: true, ..Visibility::default() };
        assert_eq!(seen_from_top(&modules, "Middle"), public);
    }

    #[test]
    fn public_imports_are_passed_on_at_the_weaker_level() {
        let modules = [("Deep", "module"), ("Middle", "module\npublic import Deep"), ("Top", "module\nimport Middle")];
        assert_eq!(seen_from_top(&modules, "Deep"), Visibility { data: true, ..Visibility::default() });
    }

    #[test]
    fn import_all_shows_private_imports() {
        let modules = [("Deep", "module"), ("Middle", "module\nimport Deep"), ("Top", "module\nimport all Middle")];
        assert_eq!(seen_from_top(&modules, "Deep"), Visibility { data: true, ..Visibility::default() });
        assert!(seen_from_top(&modules, "Middle").private_data);
    }

    #[test]
    fn meta_imports_load_code_through_private_imports() {
        let modules = [("Deep", "module"), ("Middle", "module\nimport Deep"), ("Top", "module\nmeta import Middle")];
        assert_eq!(seen_from_top(&modules, "Deep"), Visibility { code: true, ..Visibility::default() });
    }

    #[test]
    fn files_without_module_see_everything() {
        let modules = [("Deep", "module"), ("Middle", "module\nimport Deep"), ("Top", "import Middle")];
        let deep = seen_from_top(&modules, "Deep");
        assert!(deep.private_data && deep.exported && deep.data);
    }

    #[test]
    fn a_second_path_can_raise_the_level() {
        let modules = [
            ("Deep", "module"),
            ("Middle", "module\npublic import Deep"),
            ("Top", "module\nimport Middle\npublic import Deep"),
        ];
        assert!(seen_from_top(&modules, "Deep").exported);
    }
}
