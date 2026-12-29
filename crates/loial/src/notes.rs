//! What Loial remembers about the files that it has built in a project.

use serde_json::{Value, json};
use std::collections::{BTreeMap, HashMap};
use std::io::Write;
use std::path::{Path, PathBuf};

/// A number for what Loial writes into compiled files. It goes up when a mistake there is corrected.
///
/// Lake's key doesn't depend on Loial, so without this, files with the mistake would count as finished forever.
/// - 0: some files had wrong lists of namespaces.
/// - 1: if a file was changed during a build and then changed back, the record was about a text that Lean hadn't seen.
/// - 2: an error of `grind` in a build could get lost, and only its `sorry` was left.
pub const FORMAT: u64 = 3;

/// What Loial knows about a file from its last build, besides Lake's record.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Note {
    /// `Inputs::hash` at that time. The rest is good only for this, except for the time.
    pub inputs: u64,
    /// `FORMAT` of the version that has built the file.
    pub made_by: u64,
    /// The version of the worker that has checked the file, here or in another worktree, or `lean`. Empty if a version of
    /// Loial that didn't write it down has built the file.
    pub checked_by: String,
    pub milliseconds: u64,
    /// How many proofs were replayed.
    pub replayed: u64,
    /// Whether some of these recordings are of a version that didn't note all modules that a text uses.
    pub has_incomplete_uses: bool,
    /// `lean_arguments` of the project at that time. Lake doesn't know them, so its record doesn't depend on them.
    pub arguments: Vec<String>,
    /// Whether Lean has rejected the text when nothing was replayed. Then no build and no check may replay anything for these
    /// inputs, because that could hide it.
    pub fails: bool,
    /// Other files that were read, with the hashes of their content.
    pub files_read: Vec<(PathBuf, u64)>,
}

fn notes_to_json(notes: &BTreeMap<String, Note>) -> String {
    let notes = notes.iter().map(|(module, note)| {
        let files: Vec<Value> = note.files_read.iter().map(|(path, hash)| json!([path, hash])).collect();
        (
            module.clone(),
            json!([
                note.inputs,
                note.milliseconds,
                note.replayed,
                files,
                note.made_by,
                note.has_incomplete_uses,
                note.checked_by,
                note.arguments,
                note.fails
            ]),
        )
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
            // The versions that didn't write it had only such recordings.
            has_incomplete_uses: note[5].as_bool().unwrap_or(note[2].as_u64()? > 0),
            checked_by: note[6].as_str().unwrap_or_default().into(),
            arguments: note[7].as_array().into_iter().flatten().filter_map(|a| a.as_str().map(String::from)).collect(),
            fails: note[8] == true,
            files_read: note[3].as_array()?.iter().map(file).collect::<Option<_>>()?,
        })
    };
    let notes: Value = serde_json::from_str(text).ok()?;
    notes.as_object()?.iter().map(|(module, value)| Some((module.clone(), note(value)?))).collect()
}

fn path_in(root: &Path) -> PathBuf {
    root.join(".lake/build/loial/files.json")
}

/// Notes of a build that hasn't ended, one line for each file. It can have been killed.
fn journal_in(root: &Path) -> PathBuf {
    root.join(".lake/build/loial/files.new.jsonl")
}

/// Where all notes of a project are.
pub fn files(root: &Path) -> [PathBuf; 2] {
    [path_in(root), journal_in(root)]
}

pub fn read_notes(root: &Path) -> BTreeMap<String, Note> {
    let text = std::fs::read_to_string(path_in(root)).ok();
    let mut notes = text.and_then(|text| notes_from_json(&text)).unwrap_or_default();
    let journal = std::fs::read_to_string(journal_in(root)).unwrap_or_default();
    // The last line can be incomplete. Its file has no record then.
    notes.extend(journal.lines().filter_map(notes_from_json).flatten());
    notes
}

/// Writes one note down at once. This has to happen before the file gets its record.
pub fn add_note(root: &Path, module: &str, note: &Note) -> Result<(), String> {
    let path = journal_in(root);
    let line = notes_to_json(&BTreeMap::from([(module.to_string(), note.clone())])) + "\n";
    let file = std::fs::File::options().create(true).append(true).open(&path);
    file.and_then(|mut file| file.write_all(line.as_bytes()))
        .map_err(|problem| format!("{}: {problem}", path.display()))
}

pub fn write_notes(root: &Path, notes: &BTreeMap<String, Note>) -> Result<(), String> {
    let path = path_in(root);
    let new = path.with_extension("json.new");
    let written = std::fs::write(&new, notes_to_json(notes)).and_then(|()| std::fs::rename(&new, &path));
    written.map_err(|problem| format!("{}: {problem}", path.display()))?;
    let _ = std::fs::remove_file(journal_in(root));
    Ok(())
}

/// Which compiled files of a project don't count although Lake would take them.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Faulty {
    /// Files of versions of Loial with a mistake, or that were built with other `lean_arguments`, with their `Inputs::hash` at
    /// that time.
    wrong: HashMap<String, u64>,
    /// If the project has `lean_arguments`, the files that were built with them. Lake hasn't used them, so no others count.
    right: Option<HashMap<String, u64>>,
    /// Files whose texts Lean has rejected.
    fails: HashMap<String, u64>,
    /// Files of which Lean has run every text.
    without_replays: HashMap<String, u64>,
}

impl Faulty {
    pub fn read(root: &Path, arguments: &[String]) -> Faulty {
        let is_right = |note: &Note| note.made_by == FORMAT && note.arguments == arguments && !note.fails;
        let notes = read_notes(root);
        let is_failure = |note: &&Note| note.fails && note.arguments == arguments;
        let fails =
            notes.iter().filter(|(_, note)| is_failure(note)).map(|(module, note)| (module.clone(), note.inputs));
        let fails = fails.collect();
        let has_none = notes.iter().filter(|(_, note)| note.replayed == 0);
        let without_replays = has_none.map(|(module, note)| (module.clone(), note.inputs)).collect();
        let notes = notes.into_iter();
        let (right, wrong): (Vec<_>, Vec<_>) = notes.partition(|(_, note)| is_right(note));
        let inputs =
            |notes: Vec<(String, Note)>| notes.into_iter().map(|(module, note)| (module, note.inputs)).collect();
        Faulty { wrong: inputs(wrong), right: (!arguments.is_empty()).then(|| inputs(right)), fails, without_replays }
    }

    pub fn has(&self, module: &str, inputs: u64) -> bool {
        self.wrong.get(module) == Some(&inputs)
            || self.right.as_ref().is_some_and(|right| right.get(module) != Some(&inputs))
    }

    /// Whether Loial has built the file with these inputs and hasn't replayed anything.
    pub fn has_no_replays(&self, module: &str, inputs: u64) -> bool {
        self.without_replays.get(module) == Some(&inputs)
    }

    /// Whether the text was rejected with these inputs when nothing was replayed.
    pub fn fails(&self, module: &str, inputs: u64) -> bool {
        self.fails.get(module) == Some(&inputs)
    }

    /// The module was built again, or replaced by one from the store.
    pub fn forget(&mut self, module: &str, inputs: u64) {
        self.wrong.remove(module);
        self.fails.remove(module);
        if let Some(right) = &mut self.right {
            right.insert(module.into(), inputs);
        }
    }
}
