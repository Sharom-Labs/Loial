//! Compares the runs of an experiment: what they cost, and whether they wrote the same files.

use crate::module_graph::relative_module_path;
use serde_json::Value;
use std::collections::BTreeSet;
use std::fmt::Write;
use std::path::Path;

/// Everything that a check writes. Not every file has every part.
const PARTS: [&str; 8] = ["olean", "olean.server", "olean.private", "ir.sig", "ir", "ilean", "c", "messages"];

struct Run {
    name: String,
    results: Vec<Value>,
}

impl Run {
    fn read(folder: &Path, name: &str) -> Result<Run, String> {
        let path = folder.join(name).join("results.jsonl");
        let text = std::fs::read_to_string(&path).map_err(|problem| format!("{}: {problem}", path.display()))?;
        let results = text.lines().map(serde_json::from_str).collect::<Result<_, _>>();
        Ok(Run { name: name.into(), results: results.map_err(|problem| format!("{}: {problem}", path.display()))? })
    }

    fn sum(&self, step: Option<&str>, field: &str) -> f64 {
        let wanted = self.results.iter().filter(|result| step.is_none_or(|step| result["step"] == step));
        wanted.filter_map(|result| result[field].as_f64()).sum()
    }

    fn count(&self, step: &str) -> usize {
        self.results.iter().filter(|result| result["step"] == step).count()
    }

    fn largest_gigabytes(&self, field: &str) -> f64 {
        self.results.iter().filter_map(|result| result[field].as_f64()).fold(0.0, f64::max) / 1e9
    }

    fn modules(&self) -> BTreeSet<&str> {
        self.results.iter().filter(|result| result["step"] == "check").filter_map(|r| r["module"].as_str()).collect()
    }
}

/// The text of the report. `reference` is the run that the others have to equal.
pub fn report(folder: &Path, reference: &str, others: &[String]) -> Result<String, String> {
    let reference = Run::read(folder, reference)?;
    let mut runs = vec![reference];
    for name in others {
        runs.push(Run::read(folder, name)?);
    }
    let mut text = String::from(
        "| Run | Files | Loads | Fallbacks | Processor s | of it loading s | Elapsed s | Resident GB | Private GB |\n\
         |---|--:|--:|--:|--:|--:|--:|--:|--:|\n",
    );
    for run in &runs {
        let seconds = |step, field| run.sum(step, field) / 1000.0;
        writeln!(
            text,
            "| {} | {} | {} | {} | {:.1} | {:.1} | {:.1} | {:.2} | {:.2} |",
            run.name,
            run.modules().len(),
            run.count("load"),
            run.count("fallback"),
            seconds(None, "processor_ms"),
            seconds(Some("load"), "processor_ms"),
            seconds(None, "elapsed_ms"),
            run.largest_gigabytes("resident_bytes"),
            run.largest_gigabytes("private_bytes"),
        )
        .expect("writing to a string can't fail");
    }
    for run in &runs[1..] {
        text.push_str(&compare(folder, &runs[0], run)?);
    }
    Ok(text)
}

fn compare(folder: &Path, reference: &Run, run: &Run) -> Result<String, String> {
    let mut text = format!("\n{} compared with {}:\n", run.name, reference.name);
    if reference.modules() != run.modules() {
        return Err(format!("{} and {} checked different files", reference.name, run.name));
    }
    for part in PARTS {
        let mut equal = 0;
        let mut different = Vec::new();
        for module in run.modules() {
            let relative = relative_module_path(module, part);
            let read = |run: &Run| std::fs::read(folder.join(&run.name).join(&relative)).ok();
            match (read(reference), read(run)) {
                (None, None) => {}
                (left, right) if left == right => equal += 1,
                _ => different.push(module),
            }
        }
        if equal + different.len() == 0 {
            continue;
        }
        text.push_str(&format!("- .{part}: {equal} equal"));
        if !different.is_empty() {
            text.push_str(&format!(", {} different or missing ({})", different.len(), different.join(", ")));
        }
        text.push('\n');
    }
    for problem in run.results.iter().filter(|result| result["problem"].is_string()) {
        let field = |name: &str| problem[name].as_str().unwrap_or_default();
        text.push_str(&format!("- {} {}: {}\n", field("step"), field("module"), field("problem")));
    }
    Ok(text)
}
