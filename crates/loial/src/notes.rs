//! What Loial remembers about the files that it has built in a project.

use serde_json::{Value, json};
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};

/// A number for what Loial writes into compiled files. It goes up when a mistake there is corrected.
///
/// Lake's key doesn't depend on Loial, so without this, files with the mistake would count as finished forever.
/// - 0: some files had wrong lists of namespaces.
pub const FORMAT: u64 = 1;

/// What Loial knows about a file from its last build, besides Lake's record.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Note {
    /// `Inputs::hash` at that time. The rest is good only for this, except for the time.
    pub inputs: u64,
    /// `FORMAT` of the version that has built the file.
    pub made_by: u64,
    pub milliseconds: u64,
    /// How many proofs were replayed.
    pub replayed: u64,
    /// Other files that were read, with the hashes of their content.
    pub files_read: Vec<(PathBuf, u64)>,
}

fn notes_to_json(notes: &BTreeMap<String, Note>) -> String {
    let notes = notes.iter().map(|(module, note)| {
        let files: Vec<Value> = note.files_read.iter().map(|(path, hash)| json!([path, hash])).collect();
        (module.clone(), json!([note.inputs, note.milliseconds, note.replayed, files, note.made_by]))
    });
    Value::Object(notes.collect()).to_string()
}

fn notes_from_json(text: &str) -> Option<BTreeMap<String, Note>> {
    let file = |file: &Value| Some((PathBuf::from(file[0].as_str()?), file[1].as_u64()?));
    let note = |note: &Value| {
        Some(Note {
            inputs: note[0].as_u64()?,
            // The first versions didn't write it.
            made_by: note[4].as_u64().unwrap_or(0),
            milliseconds: note[1].as_u64()?,
            replayed: note[2].as_u64()?,
            files_read: note[3].as_array()?.iter().map(file).collect::<Option<_>>()?,
        })
    };
    let notes: Value = serde_json::from_str(text).ok()?;
    notes.as_object()?.iter().map(|(module, value)| Some((module.clone(), note(value)?))).collect()
}

fn path_in(root: &Path) -> PathBuf {
    root.join(".lake/build/loial/files.json")
}

pub fn read_notes(root: &Path) -> BTreeMap<String, Note> {
    let text = std::fs::read_to_string(path_in(root)).ok();
    text.and_then(|text| notes_from_json(&text)).unwrap_or_default()
}

pub fn write_notes(root: &Path, notes: &BTreeMap<String, Note>) -> Result<(), String> {
    let path = path_in(root);
    std::fs::write(&path, notes_to_json(notes)).map_err(|problem| format!("{}: {problem}", path.display()))
}

/// Files of versions with a mistake, with their `Inputs::hash` at that time.
pub fn read_faulty(root: &Path) -> HashMap<String, u64> {
    let notes = read_notes(root).into_iter().filter(|(_, note)| note.made_by != FORMAT);
    notes.map(|(module, note)| (module, note.inputs)).collect()
}
