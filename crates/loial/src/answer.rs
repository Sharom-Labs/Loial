//! How an answer looks. It is made for an agent that reads it once: what matters comes first, and nothing is long.

use crate::service::{Report, Verdict};
use serde_json::{Value, json};
use std::fmt::Write;
use std::path::Path;

pub const NOT_CHECKED: u8 = 2;

/// The result of a file without errors that isn't proved. It must not look like that of one that is.
const ACCEPTED: &str = "accepted";

/// Longer messages are cut, unless the user wants all of it.
const LINES: usize = 40;
const CHARACTERS: usize = 4000;
const NAMES: usize = 8;

#[derive(Clone, Copy, Debug, Default)]
pub struct Style {
    pub full: bool,
    pub json: bool,
}

pub fn to_json(report: &Report, root: &Path) -> Value {
    let messages: Vec<Value> = report
        .messages
        .iter()
        .map(|message| {
            json!({
                "file": message.file, "line": message.line, "column": message.column,
                "declaration": message.declaration, "severity": message.severity, "text": message.text,
            })
        })
        .collect();
    json!({
        "file": report.file.strip_prefix(root).unwrap_or(&report.file),
        "result": match report.verdict {
            Verdict::Passed => "checked",
            Verdict::Unproved => ACCEPTED,
            Verdict::Failed => "rejected",
            Verdict::Incomplete => "not checked",
        },
        "reason": report.reason,
        "strict": report.strict,
        "unproved": report.unproved,
        "messages": messages,
        "hints": report.hints,
        "declarations": report.declarations,
        "reused": report.reused,
        "anew": report.anew,
        "milliseconds": report.milliseconds,
        "own_milliseconds": report.own_milliseconds,
        "changed": report.changed,
        "added": report.added,
        "removed": report.removed,
        "built_with_replays": report.was_replayed,
        "untested": report.untested,
        "untested_names": report.untested_names,
        "skipped": report.skipped,
        "skipped_names": report.skipped_names,
        "importers": {
            "checked": report.importers_checked,
            "failed": report.importers_failed,
            "open": report.importers_open,
            "unproved": report.importers_unproved,
        },
    })
}

/// The output for all files, and the exit code.
pub fn render(reports: &Value, style: Style) -> (String, u8) {
    let none = Vec::new();
    let mut reports: Vec<&Value> = reports.as_array().unwrap_or(&none).iter().collect();
    let code = reports.iter().map(|report| code_of(report)).fold(None, |all, code| match (all, code) {
        // A file that Lean rejects is wrong, whatever else is open.
        (Some(1), _) | (_, 1) => Some(1),
        (Some(all), code) => Some(u8::max(all, code)),
        (None, code) => Some(code),
    });
    let code = code.unwrap_or(NOT_CHECKED);
    if style.json {
        return (format!("{}\n", json!({"exit": code, "files": reports})), code);
    }
    // The first word has to fit the exit code.
    reports.sort_by_key(|report| match code_of(report) {
        1 => 0,
        0 if report["result"] == ACCEPTED => 2,
        0 => 3,
        _ => 1,
    });
    let mut text = String::new();
    for report in &reports {
        // Writing to a text can't fail.
        let _ = render_one(report, style, &mut text);
    }
    if reports.is_empty() {
        text.push_str("not checked: the answer is empty\n");
    }
    (text, code)
}

fn code_of(report: &Value) -> u8 {
    match report["result"].as_str() {
        Some("checked" | ACCEPTED) => 0,
        Some("rejected") => 1,
        _ => NOT_CHECKED,
    }
}

fn render_one(report: &Value, style: Style, text: &mut String) -> std::fmt::Result {
    let number = |value: &Value| value.as_u64().unwrap_or(0);
    let seconds = |value: &Value| format!("{:.1} s", number(value) as f64 / 1000.0);
    write!(text, "{}", report["result"].as_str().unwrap_or("not checked"))?;
    if let Some(file) = report["file"].as_str() {
        write!(text, " {file}")?;
    }
    text.push(':');
    let messages = report["messages"].as_array().map(Vec::as_slice).unwrap_or_default();
    let count = |severity: &str| messages.iter().filter(|message| message["severity"] == severity).count();
    let mut parts = Vec::new();
    if let Some(reason) = report["reason"].as_str() {
        parts.push(reason.trim_end().to_string());
    }
    let gaps = |list: &Value| {
        let entries = list.as_array().into_iter().flatten();
        let describe = |entry: &Value| Some(format!("{} has {}", entry[0].as_str()?, entry[1].as_str()?));
        short_list(&json!(entries.filter_map(describe).collect::<Vec<_>>()), style)
    };
    if report["result"] == ACCEPTED {
        parts.push(format!("no errors, but {} (--strict rejects that)", gaps(&report["unproved"])));
    }
    if report["built_with_replays"] == true {
        parts.push("built with replayed proofs, so checked anew".into());
    }
    match (code_of(report), count("error")) {
        (0, _) => {
            parts.push(plural(number(&report["declarations"]), "declaration"));
            parts.push(format!("{} reused, {} anew", number(&report["reused"]), number(&report["anew"])));
            if number(&report["untested"]) > 0 {
                let proofs = plural(number(&report["untested"]), "proof");
                let names = short_list(&report["untested_names"], style);
                parts.push(format!("{proofs} from earlier versions, not run (--fresh runs them): {names}"));
                let skipped = number(&report["skipped"]);
                parts.push(match number(&report["untested"]).saturating_sub(skipped) {
                    _ if skipped == 0 => "the kernel has checked them now".into(),
                    0 => "the kernel has checked them in an earlier check, and not again now".into(),
                    now => format!("the kernel has checked {now} of them now, and {skipped} only in an earlier check"),
                });
            }
        }
        (_, 0) => {}
        (_, errors) => parts.push(plural(errors as u64, "error")),
    }
    if report["milliseconds"].is_u64() {
        let own = &report["own_milliseconds"];
        parts.push(format!("{} (Lean {}, the rest is Loial's)", seconds(&report["milliseconds"]), seconds(own)));
    }
    for (field, name) in [("changed", "says something else now"), ("added", "new"), ("removed", "gone")] {
        let names = &report[field];
        if names.as_array().is_some_and(|names| !names.is_empty()) {
            parts.push(format!("{name}: {}", short_list(names, style)));
        }
    }
    let importers = &report["importers"];
    if number(&importers["checked"]) > 0 {
        parts.push(format!("{} checked that import it", plural(number(&importers["checked"]), "file")));
    }
    if number(&importers["open"]) > 0 {
        let files = plural(number(&importers["open"]), "importer");
        parts.push(format!("not checked: {files} that could see a change (--importers checks them)"));
    }
    if importers["unproved"].as_array().is_some_and(|list| !list.is_empty()) && report["strict"] != true {
        parts.push(format!("and what imports it: {}", gaps(&importers["unproved"])));
    }
    let warnings = count("warning");
    if warnings > 0 && !style.full {
        parts.push(format!("{} (--full shows them)", plural(warnings as u64, "warning")));
    }
    writeln!(text, " {}", parts.join("; "))?;
    for message in messages {
        let severity = message["severity"].as_str().unwrap_or("error");
        if severity == "warning" && !style.full {
            continue;
        }
        let file = message["file"].as_str().unwrap_or_default();
        write!(text, "{file}:{}:{}: {severity}", message["line"], message["column"])?;
        if let Some(name) = message["declaration"].as_str() {
            write!(text, " in {name}")?;
        }
        writeln!(text, ": {}", cut(message["text"].as_str().unwrap_or_default(), style))?;
    }
    for hint in report["hints"].as_array().into_iter().flatten().filter_map(Value::as_str) {
        writeln!(text, "hint: {hint}")?;
    }
    Ok(())
}

fn plural(count: u64, word: &str) -> String {
    format!("{count} {word}{}", if count == 1 { "" } else { "s" })
}

fn short_list(names: &Value, style: Style) -> String {
    let names: Vec<&str> = names.as_array().into_iter().flatten().filter_map(Value::as_str).collect();
    let shown = if style.full { names.len() } else { NAMES };
    let mut text = names.iter().take(shown).copied().collect::<Vec<_>>().join(", ");
    if names.len() > shown {
        text.push_str(&format!(", and {} more", names.len() - shown));
    }
    text
}

fn cut(text: &str, style: Style) -> String {
    if style.full {
        return text.into();
    }
    let text = text.trim_end();
    let lines: Vec<&str> = text.lines().collect();
    let characters = text.chars().count();
    if lines.len() <= LINES && characters <= CHARACTERS {
        return text.into();
    }
    // The beginning says what is wrong, and the end has the goal, after all that is known about it.
    let (start, end) = if lines.len() > LINES {
        (lines[..LINES / 2].join("\n"), lines[lines.len() - LINES / 2..].join("\n"))
    } else {
        (text.into(), text.into())
    };
    let start: String = start.chars().take(CHARACTERS / 2).collect();
    let end: String = end.chars().skip(end.chars().count().saturating_sub(CHARACTERS / 2)).collect();
    format!("{start}\n[cut; the message has {} lines, --full shows all]\n{end}", lines.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn code_and_start(results: &[&str]) -> (u8, String) {
        let reports: Vec<Value> = results.iter().map(|result| json!({"result": result, "file": "A.lean"})).collect();
        let (text, code) = render(&json!(reports), Style::default());
        (code, text.split(" A.lean").next().unwrap().into())
    }

    #[test]
    fn the_first_words_fit_the_exit_code() {
        assert_eq!(code_and_start(&["checked", "checked"]), (0, "checked".into()));
        assert_eq!(code_and_start(&["checked", "not checked", "rejected"]), (1, "rejected".into()));
        assert_eq!(code_and_start(&["checked", "not checked"]), (2, "not checked".into()));
        assert_eq!(code_and_start(&["checked", "accepted"]), (0, "accepted".into()));
        assert_eq!(code_and_start(&["accepted", "not checked"]), (2, "not checked".into()));
        assert_eq!(code_and_start(&["checked", "something new"]).0, 2);
        let (text, code) = render(&json!([]), Style::default());
        assert!(code == 2 && text.starts_with("not checked"), "{text}");
    }

    #[test]
    fn long_messages_are_cut_with_a_note() {
        let text = format!("unsolved goals\n{}⊢ goal\n", "h : True\n".repeat(98));
        let short = cut(&text, Style::default());
        assert!(short.lines().count() == LINES + 1 && short.contains("100 lines"), "{short}");
        assert!(short.starts_with("unsolved goals\n") && short.ends_with("\n⊢ goal"), "{short}");
        let long_line = cut(&"x".repeat(10_000), Style::default());
        assert!(
            long_line.contains("--full") && (CHARACTERS..CHARACTERS + 100).contains(&long_line.len()),
            "{long_line}"
        );
        assert_eq!(cut(&text, Style { full: true, json: false }), text);
        assert_eq!(cut("⊢ goal\n", Style::default()), "⊢ goal");
    }
}
