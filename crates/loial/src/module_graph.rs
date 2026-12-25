//! The modules of a project and their imports, read from the sources.

use crate::header::{Header, split_header};
use std::collections::HashMap;
use std::path::PathBuf;

pub type ModuleIndex = usize;

pub struct Module {
    pub name: String,
    pub source: PathBuf,
    pub header: Header,
    /// The source up to the end of the last import.
    pub header_text: String,
    /// The module behind each entry of `header.imports`.
    pub imports: Vec<ModuleIndex>,
}

/// Modules in dependency order: a module comes after everything that it imports.
#[derive(Default)]
pub struct ModuleGraph {
    pub modules: Vec<Module>,
    index: HashMap<String, ModuleIndex>,
}

impl ModuleGraph {
    /// Reads the given modules and everything that they import. `source_roots` are searched in order.
    pub fn read(source_roots: &[PathBuf], targets: &[String]) -> Result<ModuleGraph, String> {
        let mut graph = ModuleGraph::default();
        for target in targets {
            graph.add_with_imports(source_roots, target)?;
        }
        Ok(graph)
    }

    pub fn find(&self, name: &str) -> Option<ModuleIndex> {
        self.index.get(name).copied()
    }

    /// Depth first, with an explicit stack: import chains can be thousands of modules long.
    fn add_with_imports(&mut self, source_roots: &[PathBuf], target: &str) -> Result<(), String> {
        if self.index.contains_key(target) {
            return Ok(());
        }
        let mut open = vec![read_module(source_roots, target, None)?];
        while let Some(module) = open.last() {
            let missing = module.header.imports.iter().find(|import| !self.index.contains_key(&import.module));
            if let Some(import) = missing {
                if open.iter().any(|importer| importer.name == import.module) {
                    return Err(format!("import cycle through {} and {}", import.module, module.name));
                }
                let next = read_module(source_roots, &import.module, Some(&module.name))?;
                open.push(next);
            } else if let Some(mut module) = open.pop() {
                module.imports = module.header.imports.iter().map(|import| self.index[&import.module]).collect();
                self.index.insert(module.name.clone(), self.modules.len());
                self.modules.push(module);
            }
        }
        Ok(())
    }
}

/// The path of a module below a source or output root, with the given file extension.
pub fn relative_module_path(module: &str, extension: &str) -> PathBuf {
    let mut path = PathBuf::new();
    let mut rest = module;
    while !rest.is_empty() {
        let (component, after) = match rest.strip_prefix('«').and_then(|quoted| quoted.split_once('»')) {
            Some((component, after)) => (component, after.strip_prefix('.').unwrap_or(after)),
            None => rest.split_once('.').unwrap_or((rest, "")),
        };
        path.push(component);
        rest = after;
    }
    path.as_mut_os_string().push(".");
    path.as_mut_os_string().push(extension);
    path
}

fn read_module(source_roots: &[PathBuf], name: &str, importer: Option<&str>) -> Result<Module, String> {
    let relative = relative_module_path(name, "lean");
    let source = source_roots.iter().map(|root| root.join(&relative)).find(|path| path.is_file()).ok_or_else(|| {
        let by = importer.map_or(String::new(), |importer| format!(", imported by {importer}"));
        format!("no source file for module {name}{by}")
    })?;
    let text = std::fs::read_to_string(&source).map_err(|problem| format!("{}: {problem}", source.display()))?;
    let (header, header_text) = split_header(&text).map_err(|problem| format!("{}: {problem}", source.display()))?;
    Ok(Module { name: name.into(), header, header_text: header_text.into(), source, imports: Vec::new() })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::SourceTree;

    #[test]
    fn imports_come_first() {
        let tree = SourceTree::new(&[
            ("Init", "prelude"),
            ("Library.Base", "module"),
            ("Library.Left", "module\npublic import Library.Base"),
            ("Library.Right", "module\npublic import Library.Base"),
            ("Library.Top", "module\nimport Library.Left\nimport Library.Right"),
        ]);
        let graph = tree.graph(&["Library.Top"]);
        assert_eq!(graph.modules.len(), 5);
        for (index, module) in graph.modules.iter().enumerate() {
            assert!(module.imports.iter().all(|import| *import < index));
        }
    }

    #[test]
    fn cycles_and_missing_files_are_errors() {
        let tree = SourceTree::new(&[
            ("Init", "prelude"),
            ("First", "import Second"),
            ("Second", "import First"),
            ("Third", "import Absent"),
        ]);
        let roots = [tree.root().to_path_buf()];
        let cycle = ModuleGraph::read(&roots, &["First".into()]).err().unwrap();
        assert!(cycle.contains("import cycle"), "{cycle}");
        let missing = ModuleGraph::read(&roots, &["Third".into()]).err().unwrap();
        assert!(missing.contains("Absent, imported by Third"), "{missing}");
    }

    #[test]
    fn quoted_components_are_file_names() {
        assert_eq!(relative_module_path("A.«b.c».D", "lean"), PathBuf::from("A/b.c/D.lean"));
    }
}
