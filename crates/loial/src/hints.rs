//! Help with unknown names: where a name is declared, or which names are similar.
//!
//! This reads the texts of the project and its packages, so it finds what isn't imported, too. It is only a hint, made
//! after an error, and it doesn't know names that commands make, such as `foo.mk`.

use crate::plan::in_parallel;
use crate::project::{find_sources, module_name, similar_names};
use crate::service::Message;
use crate::workspace::Workspace;
use std::collections::HashSet;
use std::path::{Path, PathBuf};

const KEYWORDS: [&str; 10] =
    ["theorem", "lemma", "def", "abbrev", "structure", "class", "inductive", "instance", "axiom", "opaque"];
/// At most so many names are looked up, and so many places are shown for each.
const NAMES: usize = 3;
const PLACES: usize = 4;

/// The unknown names in Lean's messages.
fn unknown_names(messages: &[Message]) -> Vec<&str> {
    let mut names = Vec::new();
    for message in messages.iter().filter(|message| message.severity == "error") {
        for start in ["Unknown identifier `", "Unknown constant `"] {
            for (place, _) in message.text.match_indices(start) {
                if let Some((name, _)) = message.text[place + start.len()..].split_once('`')
                    && !names.contains(&name)
                {
                    names.push(name);
                }
            }
        }
    }
    names.truncate(NAMES);
    names
}

/// The declared names in a text, with their namespaces.
fn declared_names(text: &str) -> Vec<String> {
    let mut names = Vec::new();
    let mut open: Vec<Option<&str>> = Vec::new();
    for line in text.lines() {
        // Declarations inside of others are indented.
        if line.starts_with([' ', '-', '/']) {
            continue;
        }
        let mut words = line.split_whitespace().peekable();
        while let Some(word) = words.next() {
            match word {
                "namespace" => open.push(words.next()),
                "section" => open.push(None),
                "end" => drop(open.pop()),
                _ if KEYWORDS.contains(&word) => {
                    let is_end = |c: char| matches!(c, ':' | '(' | '{' | '[' | '⦃');
                    let name = words.next().unwrap_or_default();
                    let name = name.split(".{").next().unwrap_or_default().split(is_end).next().unwrap_or_default();
                    if !name.is_empty() {
                        let spaces = open.iter().flatten().copied();
                        names.push(match name.strip_prefix("_root_.") {
                            Some(name) => name.into(),
                            None => spaces.chain([name]).collect::<Vec<_>>().join("."),
                        });
                    }
                }
                // Attributes and modifiers come before the keyword.
                _ if word.starts_with('@') || word.ends_with(']') || word.ends_with(',') => continue,
                "public" | "private" | "protected" | "noncomputable" | "meta" | "partial" | "unsafe" | "nonrec" => {
                    continue;
                }
                _ => {}
            }
            break;
        }
    }
    names
}

fn last_part(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

/// `is_imported` says whether the file sees a module.
pub fn hints(
    workspace: &Workspace,
    messages: &[Message],
    threads: usize,
    is_imported: impl Fn(&str) -> bool,
) -> Vec<String> {
    let wanted = unknown_names(messages);
    if wanted.is_empty() {
        return Vec::new();
    }
    let mut files = Vec::new();
    let mut seen = HashSet::new();
    for folder in workspace.libraries.iter().map(|library| &library.source).filter(|folder| seen.insert(*folder)) {
        let mut found = Vec::new();
        find_sources(folder, Path::new(""), &mut found);
        files.extend(found.into_iter().map(|path| (folder, path)));
    }
    let read = |(folder, path): &(&PathBuf, PathBuf)| {
        let names = std::fs::read_to_string(folder.join(path)).map(|text| declared_names(&text));
        (module_name(path), names.unwrap_or_default())
    };
    let declared = in_parallel(&files, threads, read);
    let mut lines = Vec::new();
    for name in wanted {
        let is_it = |other: &str| other == name || other.strip_suffix(name).is_some_and(|start| start.ends_with('.'));
        let mut places = Vec::new();
        for (module, names) in &declared {
            for other in names.iter().filter(|other| is_it(other)) {
                places.push((other.len(), other, module));
            }
        }
        places.sort_unstable();
        places.dedup();
        for (_, other, module) in places.iter().take(PLACES) {
            lines.push(if is_imported(module) {
                format!(
                    "`{other}` is declared in {module}, which is imported. Write the full name, or open its namespace."
                )
            } else {
                format!("`{other}` is declared in {module}, which isn't imported")
            });
        }
        if places.is_empty() {
            let visible = declared.iter().filter(|(module, _)| is_imported(module)).flat_map(|(_, names)| names);
            let mut visible: Vec<&str> = visible.map(|name| last_part(name)).collect();
            visible.sort_unstable();
            visible.dedup();
            let similar = similar_names(last_part(name), visible.into_iter());
            if !similar.is_empty() {
                lines.push(format!(
                    "no `{name}` anywhere in the project or its packages; similar: {}",
                    similar.join(", ")
                ));
            }
        }
    }
    lines
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_are_found_with_their_namespaces() {
        let text = "namespace A\nsection\n@[simp, grind] theorem b.c (n : Nat) : n = n := rfl\nend\n\
            private noncomputable def d: Nat := 1\n  def inner := 1\nend A\ntheorem _root_.e.{u} : True := trivial\n\
            instance : Inhabited Nat := ⟨1⟩\nset_option x true in\nlemma f{n : Nat} : n = n := rfl";
        assert_eq!(declared_names(text), ["A.b.c", "A.d", "e", "f"]);
    }

    #[test]
    fn names_are_taken_from_messages() {
        let text = "Unknown identifier `foo.bar`\nmore; Unknown constant `x`";
        let message = |severity: &str| Message {
            file: PathBuf::new(),
            line: 1,
            column: 0,
            declaration: None,
            severity: severity.into(),
            text: text.into(),
        };
        assert_eq!(unknown_names(&[message("error"), message("error")]), ["foo.bar", "x"]);
        assert!(unknown_names(&[message("warning")]).is_empty());
    }
}
