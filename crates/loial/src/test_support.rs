//! Source trees in a temporary directory, for tests.

use crate::module_graph::{ModuleGraph, relative_module_path};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

pub struct SourceTree {
    root: PathBuf,
}

impl SourceTree {
    pub fn new(modules: &[(&str, &str)]) -> SourceTree {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let number = NEXT.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!("loial-test-{}-{number}", std::process::id()));
        std::fs::create_dir_all(&root).unwrap();
        for (name, text) in modules {
            let path = root.join(relative_module_path(name, "lean"));
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        SourceTree { root }
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn graph(&self, targets: &[&str]) -> ModuleGraph {
        let targets: Vec<String> = targets.iter().map(|target| target.to_string()).collect();
        ModuleGraph::read(std::slice::from_ref(&self.root), &targets).unwrap()
    }
}

impl Drop for SourceTree {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.root);
    }
}
