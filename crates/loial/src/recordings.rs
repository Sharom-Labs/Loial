//! Recorded proof searches: one file per Lean file, below `.loial/`.
//!
//! A file is a CBOR sequence of two values: a map that says how to read the rest, and an array of the recordings. Only
//! this module knows the format; the Lean worker sends and gets text.

use crate::cbor::{Value, read_head};
use std::fmt;
use std::io::{BufReader, Read};
use std::path::Path;

/// Changes when the meaning or the layout of the entries changes.
const FORMAT_VERSION: u64 = 1;

/// Changes when the worker computes fingerprints in another way, so that earlier recordings fit no goal anymore. 1: without
/// what `h.foo` stands for, among other things. 2: all imports and all text above count, except for theorems.
pub const FINGERPRINTS: u64 = 3;

/// Two hashes with different seeds, as the worker computes them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Fingerprint(pub u128);

impl fmt::Display for Fingerprint {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{:032x}", self.0)
    }
}

impl std::str::FromStr for Fingerprint {
    type Err = String;

    fn from_str(text: &str) -> Result<Fingerprint, String> {
        match u128::from_str_radix(text, 16) {
            Ok(number) if text.len() == 32 => Ok(Fingerprint(number)),
            _ => Err(format!("{text:?} is not a fingerprint")),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// A tactic that does the same as the recorded one without its search.
    Replacement,
    /// The finished proof of the goal, in the worker's text form.
    Proof,
}

impl Kind {
    pub fn name(self) -> &'static str {
        match self {
            Kind::Replacement => "replacement",
            Kind::Proof => "proof",
        }
    }

    pub fn from_name(name: &str) -> Option<Kind> {
        [Kind::Replacement, Kind::Proof].into_iter().find(|kind| kind.name() == name)
    }
}

/// One recorded search. The recordings of a declaration are in the order in which they appear in it.
#[derive(Clone, Debug, PartialEq)]
pub struct Recording {
    pub declaration: String,
    pub goal: Fingerprint,
    pub tactic: Fingerprint,
    /// What was left to prove. A replacement that leaves something else must not be used.
    pub remaining: Fingerprint,
    pub kind: Kind,
    pub text: String,
    pub search_microseconds: u64,
}

impl Recording {
    /// Whether it says all modules that its text uses, and all constants that the text names. Earlier versions left some out.
    /// The first line of the worker's text shows it.
    pub fn has_all_uses(&self) -> bool {
        self.text.lines().next().is_some_and(|line| line.starts_with('{') && line.contains("\"names\":["))
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct RecordingFile {
    pub lean_version: String,
    /// `FINGERPRINTS` of the Loial that has written the file.
    pub fingerprints: u64,
    pub recordings: Vec<Recording>,
}

impl RecordingFile {
    pub fn new(lean_version: String, recordings: Vec<Recording>) -> RecordingFile {
        RecordingFile { lean_version, fingerprints: FINGERPRINTS, recordings }
    }

    pub fn encode(&self) -> Vec<u8> {
        let head = Value::Map(vec![
            ("format".into(), Value::Unsigned(FORMAT_VERSION)),
            ("lean".into(), Value::Text(self.lean_version.clone())),
            ("fingerprints".into(), Value::Unsigned(self.fingerprints)),
            ("compression".into(), Value::Text("none".into())),
        ]);
        let mut output = Vec::new();
        head.encode(&mut output);
        Value::Array(self.recordings.iter().map(encode_recording).collect()).encode(&mut output);
        output
    }

    pub fn decode(mut input: &[u8]) -> Result<RecordingFile, String> {
        let head = Value::decode(&mut input)?;
        let format = head.get("format").and_then(Value::as_unsigned).ok_or("not a file of recordings")?;
        if format != FORMAT_VERSION {
            return Err(format!("the recordings have format {format}, but this Loial reads format {FORMAT_VERSION}"));
        }
        let compression = head.get("compression").and_then(Value::as_text).unwrap_or("none");
        if compression != "none" {
            return Err(format!("the recordings are compressed with {compression}, which this Loial can't read"));
        }
        let lean_version = head.get("lean").and_then(Value::as_text).ok_or("the Lean version is missing")?.to_string();
        let Value::Array(entries) = Value::decode(&mut input)? else {
            return Err("the list of recordings is missing".into());
        };
        let recordings: Vec<Recording> =
            entries.iter().map(decode_recording).collect::<Option<_>>().ok_or("a recording is broken")?;
        let fingerprints = head.get("fingerprints").and_then(Value::as_unsigned);
        let fingerprints = fingerprints.unwrap_or(if recordings.iter().any(is_of_first_kind) { 1 } else { 2 });
        Ok(RecordingFile { lean_version, fingerprints, recordings })
    }

    pub fn read(path: &Path) -> Result<RecordingFile, String> {
        let bytes = std::fs::read(path).map_err(|problem| format!("{}: {problem}", path.display()))?;
        RecordingFile::decode(&bytes).map_err(|problem| format!("{}: {problem}", path.display()))
    }

    /// The declarations with recordings, without reading their proofs, which are nearly all of the file.
    pub fn declarations(path: &Path) -> std::io::Result<Vec<String>> {
        // Most reads are of a few bytes between two texts that are skipped.
        let mut input = BufReader::with_capacity(512, std::fs::File::open(path)?);
        let skip = |input: &mut BufReader<std::fs::File>| match read_head(input)? {
            (2 | 3, length) => input.seek_relative(i64::try_from(length).map_err(|_| std::io::ErrorKind::InvalidData)?),
            _ => Ok(()),
        };
        let (_, entries) = read_head(&mut input)?;
        for _ in 0..entries {
            skip(&mut input)?;
            skip(&mut input)?;
        }
        let (_, count) = read_head(&mut input)?;
        let mut names = Vec::new();
        for _ in 0..count {
            let (_, fields) = read_head(&mut input)?;
            let (_, length) = read_head(&mut input)?;
            let mut name = String::new();
            input.by_ref().take(length).read_to_string(&mut name)?;
            names.push(name);
            for _ in 1..fields {
                skip(&mut input)?;
            }
        }
        Ok(names)
    }

    /// Writes the file under a temporary name first, so that a stopped build never leaves half a file.
    pub fn write(&self, path: &Path) -> std::io::Result<()> {
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent)?;
        }
        let temporary = path.with_extension(format!("temporary-{}", std::process::id()));
        std::fs::write(&temporary, self.encode())?;
        std::fs::rename(&temporary, path)
    }
}

impl fmt::Display for RecordingFile {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let RecordingFile { lean_version, fingerprints, recordings } = self;
        writeln!(formatter, "Lean {lean_version}, fingerprints {fingerprints}, {} recordings", recordings.len())?;
        for recording in &self.recordings {
            let milliseconds = recording.search_microseconds as f64 / 1000.0;
            let kind = recording.kind.name();
            writeln!(formatter, "\n{} ({kind}, searched for {milliseconds:.1} ms)", recording.declaration)?;
            writeln!(formatter, "  goal {}, tactic {}", recording.goal, recording.tactic)?;
            for line in recording.text.lines() {
                writeln!(formatter, "  {line}")?;
            }
        }
        Ok(())
    }
}

/// The first files didn't say how their fingerprints were computed. The first line of a proof shows it.
fn is_of_first_kind(recording: &Recording) -> bool {
    recording.kind == Kind::Proof && !recording.text.lines().next().is_some_and(|line| line.contains("\"named\":"))
}

/// Entries are arrays, because field names in every entry would take about as much room as a short recording.
fn encode_recording(recording: &Recording) -> Value {
    let fingerprint = |fingerprint: Fingerprint| Value::Bytes(fingerprint.0.to_be_bytes().to_vec());
    Value::Array(vec![
        Value::Text(recording.declaration.clone()),
        fingerprint(recording.goal),
        fingerprint(recording.tactic),
        fingerprint(recording.remaining),
        Value::Text(recording.kind.name().into()),
        Value::Text(recording.text.clone()),
        Value::Unsigned(recording.search_microseconds),
    ])
}

fn decode_recording(value: &Value) -> Option<Recording> {
    let fingerprint = |value: &Value| match value {
        Value::Bytes(bytes) => Some(Fingerprint(u128::from_be_bytes(bytes.as_slice().try_into().ok()?))),
        _ => None,
    };
    let Value::Array(fields) = value else { return None };
    let [declaration, goal, tactic, remaining, kind, text, search_microseconds] = fields.as_slice() else {
        return None;
    };
    Some(Recording {
        declaration: declaration.as_text()?.into(),
        goal: fingerprint(goal)?,
        tactic: fingerprint(tactic)?,
        remaining: fingerprint(remaining)?,
        kind: Kind::from_name(kind.as_text()?)?,
        text: text.as_text()?.into(),
        search_microseconds: search_microseconds.as_unsigned()?,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn example() -> RecordingFile {
        let recording = Recording {
            declaration: "Library.example".into(),
            goal: Fingerprint(1),
            tactic: Fingerprint(u128::MAX),
            remaining: Fingerprint(0),
            kind: Kind::Replacement,
            text: "simp only [Nat.add_zero, ← h]".into(),
            search_microseconds: 12_345,
        };
        let proof = Recording { kind: Kind::Proof, text: "line\nline".into(), ..recording.clone() };
        RecordingFile::new("4.36.0".into(), vec![recording, proof])
    }

    #[test]
    fn reads_what_it_wrote() {
        let file = example();
        assert_eq!(RecordingFile::decode(&file.encode()).unwrap(), file);
    }

    #[test]
    fn finds_declarations_without_the_rest() {
        let folder = crate::test_support::SourceTree::new(&[]);
        let path = folder.root().join("Example.cbor");
        let mut file = example();
        file.recordings[1].text = "long ".repeat(1000);
        file.recordings[1].declaration = "Library.other".into();
        file.write(&path).unwrap();
        assert_eq!(RecordingFile::declarations(&path).unwrap(), ["Library.example", "Library.other"]);
        std::fs::write(&path, &file.encode()[..100]).unwrap();
        assert!(RecordingFile::declarations(&path).is_err());
    }

    #[test]
    fn knows_the_first_fingerprints() {
        let encode = |text: &str| {
            let mut file = example();
            file.recordings[1].text = text.into();
            let mut bytes = Vec::new();
            let head = [("format", Value::Unsigned(FORMAT_VERSION)), ("lean", Value::Text("4.36.0".into()))];
            Value::Map(head.map(|(name, value)| (name.into(), value)).into()).encode(&mut bytes);
            Value::Array(file.recordings.iter().map(encode_recording).collect()).encode(&mut bytes);
            RecordingFile::decode(&bytes).unwrap().fingerprints
        };
        assert_eq!(encode("{\"uses\":[]}\n\"named\":"), 1);
        assert_eq!(encode("{\"named\":[],\"uses\":[]}\nproof"), 2);
    }

    #[test]
    fn refuses_unknown_formats_and_compression() {
        let problem = |format, compression: &str| {
            let mut bytes = Vec::new();
            Value::Map(vec![
                ("format".into(), Value::Unsigned(format)),
                ("compression".into(), Value::Text(compression.into())),
            ])
            .encode(&mut bytes);
            RecordingFile::decode(&bytes).unwrap_err()
        };
        assert!(problem(2, "none").contains("format 2"));
        assert!(problem(1, "lz4").contains("lz4"));
    }

    #[test]
    fn broken_files_are_errors() {
        let bytes = example().encode();
        assert!((0..bytes.len()).all(|length| RecordingFile::decode(&bytes[..length]).is_err()));
    }

    #[test]
    fn fingerprints_read_back_from_text() {
        let fingerprint = Fingerprint(0xabc);
        assert_eq!(fingerprint.to_string().parse(), Ok(fingerprint));
        assert!("abc".parse::<Fingerprint>().is_err());
    }

    #[test]
    fn shown_text_has_the_recording() {
        assert!(example().to_string().contains("  simp only [Nat.add_zero, ← h]\n"));
    }
}
