//! What `loial build` says in the end.

use crate::build::{Summary, Unfinished};
use serde_json::{Value, json};
use std::path::Path;

/// How many errors of a file, files, and lines of an error are shown. `--json` has all of them.
const ERRORS: usize = 3;
const FILES: usize = 20;
const LINES: usize = 12;

pub fn summary_to_json(summary: &Summary) -> String {
    let unfinished = summary.unfinished.iter().map(|file| {
        json!({
            "module": file.module,
            "file": file.file,
            "status": if file.reason.is_some() { "not checked" } else { "rejected" },
            "reason": file.reason,
            "messages": file.messages,
        })
    });
    let result = json!({
        "ok": summary.exit_code() == 0,
        // Without `strict`, a build can be ok without that.
        "proved": summary.unfinished.is_empty() && summary.waiting.is_empty() && summary.unproved.is_empty(),
        "strict": summary.strict,
        "files": summary.files,
        "finishedBefore": summary.finished_before,
        "built": summary.built,
        "fromStore": summary.from_store,
        "replayed": summary.replayed,
        "replayedBefore": summary.replayed_before,
        "incompleteUses": summary.incomplete_uses,
        "recordingsProblem": summary.recordings_problem,
        "unfinished": unfinished.collect::<Vec<_>>(),
        "unproved": summary.unproved,
        "waiting": summary.waiting,
        "warnings": summary.warnings,
        "elapsedMilliseconds": summary.elapsed.as_millis() as u64,
        "processorMilliseconds": summary.processor_time.as_millis() as u64,
        "averageCores": summary.average_cores(),
        "peakPrivateMegabytes": summary.peak_private_bytes >> 20,
        "workers": summary.workers,
        "checkedByLean": summary.checked_by_lean,
        "checkedByLeanBecause": summary.lean_reasons,
    });
    result.to_string()
}

pub fn summary_to_text(summary: &Summary, here: &Path) -> String {
    let mut lines = Vec::new();
    for file in summary.unfinished.iter().take(FILES) {
        describe(file, here, &mut lines);
    }
    let hidden = summary.unfinished.len().saturating_sub(FILES);
    if hidden > 0 {
        lines.push(format!("{hidden} more files failed; --json lists them"));
    }
    for (file, reason) in summary.unproved.iter().take(FILES) {
        lines.push(format!("{}: has {reason}", file.strip_prefix(here).unwrap_or(file).display()));
    }
    if summary.unproved.len() > FILES {
        lines.push(format!("{} more files have such gaps; --json lists them", summary.unproved.len() - FILES));
    }
    if let Some(first) = summary.waiting.first() {
        lines.push(format!("{} files wait for these, such as {first}", summary.waiting.len()));
    }
    for (reason, count) in &summary.lean_reasons {
        lines.push(format!("slow: {count} files were checked by lean, with a process for each: {reason}"));
    }
    if let Some(first) = summary.incomplete_uses.first() {
        lines.push(format!(
            "{} files, such as {first}, were built from recordings of an earlier version. Their proofs are checked, but the \
             compiled files don't say all modules that they use. Tools for import lists, such as `lake shake`, need that: \
             `loial build --fresh FILE...` first",
            summary.incomplete_uses.len()
        ));
    }
    lines.extend(summary.recordings_problem.clone());
    let failed = summary.unfinished.len();
    let state = match (failed, summary.unproved.len()) {
        (0, 0) => "finished".to_string(),
        (0, count) if summary.strict => format!("built, but {count} not proved"),
        (0, 1) => "built, but 1 file has `sorry` or an axiom that isn't allowed (--strict rejects that)".to_string(),
        (0, count) => {
            format!("built, but {count} files have `sorry` or axioms that aren't allowed (--strict rejects that)")
        }
        _ => format!("{failed} failed"),
    };
    let warnings = if summary.warnings == 0 { String::new() } else { format!(", {} warnings", summary.warnings) };
    let replayed = match (summary.replayed, summary.replayed_before) {
        (0, 0) => String::new(),
        (count, 0) => format!("; {count} proofs replayed, checked by the kernel (--fresh runs their texts)"),
        (0, count) => {
            format!("; {count} proofs replayed by earlier builds, checked by the kernel (--fresh runs their texts)")
        }
        (now, before) => format!(
            "; {now} proofs replayed, and {before} by earlier builds, checked by the kernel (--fresh runs their texts)"
        ),
    };
    let shared =
        if summary.from_store == 0 { String::new() } else { format!(", {} from the store", summary.from_store) };
    lines.push(format!(
        "{state}: {} files, {} built{shared}, {} up to date{warnings}{replayed}; {:.1} s, {:.1} s of processor time ({:.1} cores), {:.1} GB",
        summary.files,
        summary.built,
        summary.finished_before,
        summary.elapsed.as_secs_f64(),
        summary.processor_time.as_secs_f64(),
        summary.average_cores(),
        summary.peak_private_bytes as f64 / 1e9,
    ));
    lines.join("\n")
}

fn describe(file: &Unfinished, here: &Path, lines: &mut Vec<String>) {
    let path = file.file.strip_prefix(here).unwrap_or(&file.file).display();
    if let Some(reason) = &file.reason {
        lines.push(format!("{path}: {reason}"));
        return;
    }
    let errors: Vec<&Value> = file.messages.iter().filter(|message| message["severity"] == "error").collect();
    for error in errors.iter().take(ERRORS) {
        let (line, column) = (&error["pos"]["line"], &error["pos"]["column"]);
        let text: Vec<&str> = error["data"].as_str().unwrap_or_default().trim().lines().collect();
        lines.push(format!("{path}:{line}:{column}: {}", text[..text.len().min(LINES)].join("\n")));
        if text.len() > LINES {
            lines.push(format!("  ({} more lines)", text.len() - LINES));
        }
    }
    if errors.len() > ERRORS {
        lines.push(format!("{path}: {} more errors", errors.len() - ERRORS));
    }
}
