//! Compares the runs of an experiment: what they cost, and whether they proved the same.

use crate::facts::{compare as compare_facts, read_facts};
use serde_json::Value;
use std::collections::BTreeSet;
use std::fmt::Write;
use std::path::Path;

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

    /// What the last check of a file has said.
    fn accepts(&self, module: &str) -> bool {
        let mut checks = self.results.iter().filter(|r| r["step"] == "check" && r["module"] == module);
        checks.next_back().is_some_and(|result| result["ok"] == true)
    }

    fn modules(&self) -> BTreeSet<&str> {
        self.results.iter().filter(|result| result["step"] == "check").filter_map(|r| r["module"].as_str()).collect()
    }
}

/// The text of the report, and whether every other run accepted the same files as `reference` and proved the same.
pub fn report(folder: &Path, reference: &str, others: &[String]) -> Result<(String, bool), String> {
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
            // Files that run side by side have more time together than the run.
            if run.count("run") > 0 { seconds(Some("run"), "elapsed_ms") } else { seconds(None, "elapsed_ms") },
            run.largest_gigabytes("resident_bytes"),
            run.largest_gigabytes("private_bytes"),
        )
        .expect("writing to a string can't fail");
    }
    let mut all_same = true;
    for run in &runs[1..] {
        let (comparison, is_same) = compare(folder, &runs[0], run)?;
        text.push_str(&comparison);
        all_same &= is_same;
    }
    Ok((text, all_same))
}

fn compare(folder: &Path, reference: &Run, run: &Run) -> Result<(String, bool), String> {
    let mut text = format!("\n{} compared with {}:\n", run.name, reference.name);
    if reference.modules() != run.modules() {
        return Err(format!("{} and {} checked different files", reference.name, run.name));
    }
    let mut is_same = true;
    let mut left_out = [0, 0];
    let mut declarations = 0;
    let mut missing = Vec::new();
    let mut lines = String::new();
    for module in reference.modules() {
        let accepted = [reference, run].map(|run| run.accepts(module));
        if accepted[0] != accepted[1] {
            is_same = false;
            lines.push_str(&format!("- {module}: accepted by only one of them\n"));
        }
        if accepted == [false, false] {
            continue;
        }
        let facts = |run: &Run| read_facts(folder, &run.name, module);
        let (Some(left), Some(right)) = (facts(reference), facts(run)) else {
            missing.push(module);
            continue;
        };
        let difference = compare_facts(&left, &right);
        declarations += difference.declarations;
        is_same &= difference.changed.is_empty() && difference.entries.is_empty();
        for (sum, count) in left_out.iter_mut().zip(difference.left_out) {
            *sum += count;
        }
        for (what, names) in [("declarations", &difference.changed), ("extensions", &difference.entries)] {
            if !names.is_empty() {
                lines.push_str(&format!("- {module}: {} different {what}: {}\n", names.len(), names.join(", ")));
            }
        }
    }
    let [left, right] = left_out;
    text.push_str(&format!(
        "- {declarations} declarations compared; {left} and {right} left out that Lean has added without a place in the \
         source, and that count where they are used\n{lines}"
    ));
    if !missing.is_empty() {
        is_same = false;
        text.push_str(&format!("- no facts for {}\n", missing.join(", ")));
    }
    for problem in run.results.iter().filter(|result| result["problem"].is_string()) {
        let field = |name: &str| problem[name].as_str().unwrap_or_default();
        text.push_str(&format!("- {} {}: {}\n", field("step"), field("module"), field("problem")));
    }
    Ok((text, is_same))
}
