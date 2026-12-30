//! What Lake wrote down about a compiled module, and whether the module still belongs to its source.

use crate::module_graph::relative_module_path;
use serde_json::Value;
use std::io::Read;
use std::path::{Path, PathBuf};

const FACTOR: u64 = 0xc6a4_a793_5bd1_e995;

/// Lean's hash of a string (MurmurHash64A).
pub fn string_hash(text: &[u8]) -> u64 {
    let (blocks, rest) = text.as_chunks::<8>();
    end_of_hash(hash_blocks(start_of_hash(text.len() as u64), blocks), rest)
}

fn start_of_hash(length: u64) -> u64 {
    11 ^ length.wrapping_mul(FACTOR)
}

fn hash_blocks(mut hash: u64, blocks: &[[u8; 8]]) -> u64 {
    for block in blocks {
        let mut part = u64::from_le_bytes(*block).wrapping_mul(FACTOR);
        part ^= part >> 47;
        hash = (hash ^ part.wrapping_mul(FACTOR)).wrapping_mul(FACTOR);
    }
    hash
}

fn end_of_hash(mut hash: u64, rest: &[u8]) -> u64 {
    if !rest.is_empty() {
        let last = rest.iter().rev().fold(0, |last, byte| last << 8 | u64::from(*byte));
        hash = (hash ^ last).wrapping_mul(FACTOR);
    }
    hash = (hash ^ (hash >> 47)).wrapping_mul(FACTOR);
    hash ^ (hash >> 47)
}

/// How much of a file is in memory at a time while it is hashed. A multiple of eight.
const PIECE: usize = 1 << 18;

/// The same as `hash_of_bytes` of the content, without memory for all of it.
pub fn hash_of_file(path: &Path) -> std::io::Result<u64> {
    let mut file = std::fs::File::open(path)?;
    let mut left = file.metadata()?.len();
    let mut hash = start_of_hash(left);
    let mut piece = vec![0; usize::try_from(left).unwrap_or(PIECE).min(PIECE)];
    while left >= 8 {
        let length = usize::try_from(left).unwrap_or(PIECE).min(PIECE) / 8 * 8;
        file.read_exact(&mut piece[..length])?;
        hash = hash_blocks(hash, piece[..length].as_chunks::<8>().0);
        left -= length as u64;
    }
    let rest = &mut piece[..left as usize];
    file.read_exact(rest)?;
    Ok(mix(START, end_of_hash(hash, rest)))
}

/// `mixHash` (`lean_uint64_mix_hash` in `lean.h`).
pub fn mix(hash: u64, other: u64) -> u64 {
    let mut other = other.wrapping_mul(FACTOR);
    other ^= other >> 47;
    other ^= FACTOR;
    (hash ^ other).wrapping_mul(FACTOR)
}

/// Lake starts every combined hash with this number (`Hash.nil`).
pub const START: u64 = 1723;

pub fn mix_all(hashes: impl Iterator<Item = u64>) -> u64 {
    hashes.fold(START, mix)
}

/// Lake's hash of a text (`Hash.ofString`).
pub fn hash_of_text(text: &str) -> u64 {
    hash_of_bytes(text.as_bytes())
}

/// Lake's hash of a file that isn't a text (`Hash.ofByteArray`).
pub fn hash_of_bytes(bytes: &[u8]) -> u64 {
    mix(START, string_hash(bytes))
}

/// Lake's hash of a source file (`Hash.ofText`).
pub fn source_hash(text: &str) -> u64 {
    if text.contains('\r') { hash_of_text(&text.replace("\r\n", "\n")) } else { hash_of_text(text) }
}

/// The record that Lake keeps beside a compiled module.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Trace {
    /// Unknown if Lake took the module from its artifact cache.
    pub source: Option<u64>,
    /// The hashes of `.olean`, `.olean.server`, `.olean.private`, `.ir.sig`, and `.ir`.
    pub parts: Vec<u64>,
    /// For each import, which of its parts were visible, and their combined hash.
    imports: Vec<(String, &'static [usize], u64)>,
}

/// The names that Lake gives to the combined hashes of an import, and the parts that are in them.
const IMPORT_KINDS: [(&str, &[usize]); 4] = [
    (":importArts", &[0]),
    (":importArts (leanir)", &[0, 3]),
    (":importArts (meta)", &[0, 3, 4]),
    (":importAllArts", &[0, 1, 2, 3, 4]),
];

impl Trace {
    pub fn read(path: &Path, module: &str) -> Option<Trace> {
        Trace::parse(&std::fs::read_to_string(path).ok()?, module)
    }

    fn parse(text: &str, module: &str) -> Option<Trace> {
        let trace: Value = serde_json::from_str(text).ok()?;
        let hash = |value: &Value| u64::from_str_radix(value.as_str()?.split('.').next()?, 16).ok();
        let outputs = &trace["outputs"];
        let mut parts = outputs["o"].as_array()?.iter().map(hash).collect::<Option<Vec<_>>>()?;
        for part in ["rs", "r"] {
            parts.extend(hash(&outputs[part]));
        }
        let source_name = format!("/{}", relative_module_path(module, "lean").display());
        let mut source = None;
        let mut imports = Vec::new();
        let mut open: Vec<&Value> = trace["inputs"].as_array()?.iter().collect();
        while let Some(input) = open.pop() {
            let (Some(name), value) = (input[0].as_str(), &input[1]) else { continue };
            if let Some(inner) = value.as_array() {
                open.extend(inner);
            } else if name.ends_with(&source_name) {
                source = hash(value);
            } else if let Some((import, parts)) = split_import(name) {
                imports.push((import.to_string(), parts, hash(value)?));
            }
        }
        let is_complete = source.is_some() || trace["synthetic"] == true;
        is_complete.then_some(Trace { source, parts, imports })
    }

    /// Whether this module was compiled against exactly this version of an import.
    pub fn saw(&self, import: &str, compiled: &Trace) -> bool {
        self.imports.iter().filter(|(name, ..)| name == import).all(|(_, parts, hash)| {
            // A module of the old system has only the first part.
            let present = parts.iter().filter_map(|part| compiled.parts.get(*part));
            present.fold(START, |all, part| mix(all, *part)) == *hash
        })
    }
}

/// Whether Lean has made a compiled file for Lake, by Lake's record, which then has the command. A file from Lake's artifact cache doesn't
/// count, because Loial can have built what is there.
pub fn is_by_lake(path: &Path) -> bool {
    let trace = std::fs::read_to_string(path).ok().and_then(|text| serde_json::from_str::<Value>(&text).ok());
    trace.is_some_and(|trace| {
        let mut log = trace["log"].as_array().into_iter().flatten();
        trace["synthetic"] != true && log.any(|entry| entry["level"] == "trace")
    })
}

fn split_import(name: &str) -> Option<(&str, &'static [usize])> {
    IMPORT_KINDS.iter().find_map(|(kind, parts)| Some((name.strip_suffix(kind)?, *parts)))
}

/// The compiled files of a module below a folder such as `.lake/build/lib/lean`: for data, and for running code.
pub fn compiled_parts(folder: &Path, module: &str) -> (Vec<PathBuf>, Vec<PathBuf>) {
    let present = |extensions: &[&str]| {
        let paths = extensions.iter().map(|extension| folder.join(relative_module_path(module, extension)));
        paths.filter(|path| path.is_file()).collect()
    };
    (present(&["olean", "olean.server", "olean.private"]), present(&["ir.sig", "ir"]))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hashes_are_those_of_lean() {
        // From `#eval (hash "", hash "a", hash "abcdefgh", hash "abcdefghi", mixHash 1 2)`.
        assert_eq!(string_hash(b""), 9877294847684254529);
        assert_eq!(string_hash(b"a"), 15917291556903334389);
        assert_eq!(string_hash(b"abcdefgh"), 4343876127666658534);
        assert_eq!(string_hash(b"abcdefghi"), 4853633868021991863);
        assert_eq!(mix(1, 2), 16582581243253999004);
        assert_eq!(source_hash("a\r\nb"), source_hash("a\nb"));
    }

    #[test]
    fn a_file_has_the_hash_of_its_content() {
        let path = std::env::temp_dir().join(format!("loial-hash-{}", std::process::id()));
        for length in [0, 1, 8, 9, PIECE - 1, PIECE, PIECE + 1, PIECE + 8, 2 * PIECE + 15] {
            let content: Vec<u8> = (0..length).map(|number| (number * 5) as u8).collect();
            std::fs::write(&path, &content).unwrap();
            assert_eq!(hash_of_file(&path).unwrap(), hash_of_bytes(&content), "{length} bytes");
        }
        std::fs::remove_file(&path).unwrap();
    }

    #[test]
    fn an_import_that_was_compiled_again_is_noticed() {
        let import = Trace { source: Some(1), parts: vec![0xf690_0f5f_09ea_b7d2, 2, 3, 4, 5], imports: Vec::new() };
        let text = r#"{"outputs": {"o": ["0a.olean"], "rs": "0b.ir.sig", "r": "0c.ir"}, "inputs": [
            ["deps", [["imports", [["A.B:importArts", "f14829b49aeae2fb"], ["A.B transitive imports (public)", "01"]]]]],
            ["/project/A/C.lean", "0d"], ["isModule: true", "0e"]]}"#;
        let trace = Trace::parse(text, "A.C").unwrap();
        assert_eq!((trace.source, &trace.parts[..]), (Some(13), &[10, 11, 12][..]));
        assert!(trace.saw("A.B", &import));
        assert!(!trace.saw("A.B", &Trace { parts: vec![7], ..import }));
    }
}
