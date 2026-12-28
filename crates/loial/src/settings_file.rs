//! Files with settings in TOML: which names there are, what may stand behind them, and what Loial says about mistakes.
//!
//! Nothing in a file is ignored. An unknown name or a value that can't be meant is an error with the file and the line.

use std::collections::BTreeMap;
use std::fmt::{self, Display, Formatter};
use std::path::Path;
use std::time::Duration;
use toml::Spanned;
use toml::de::{DeTable, DeValue};

/// What may stand behind a name.
#[derive(Clone, Copy, Debug)]
pub enum Kind {
    Flag,
    /// At least 1.
    Count,
    /// Bytes, from this number up.
    Size(u64),
    /// From this number of seconds up.
    Time(u64),
    Choice(&'static [&'static str]),
    Folder,
    Folders,
    Texts,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Flag(bool),
    Count(u64),
    Bytes(u64),
    Time(Duration),
    Text(String),
    Texts(Vec<String>),
}

const SIZES: [(&str, u64); 2] = [("GB", 1_000_000_000), ("MB", 1_000_000)];
const TIMES: [(&str, u64); 3] = [("h", 3600), ("min", 60), ("s", 1)];

/// Reads a whole number and its unit.
fn with_unit(text: &str, units: &[(&str, u64)]) -> Option<u64> {
    let digits = text.find(|c: char| !c.is_ascii_digit()).unwrap_or(text.len());
    let (number, unit) = text.split_at(digits);
    let unit = units.iter().find(|(name, _)| *name == unit.trim_start())?.1;
    number.parse::<u64>().ok()?.checked_mul(unit)
}

/// Writes it in the largest unit that needs no fraction. `number` is a multiple of the smallest one.
fn in_units(number: u64, units: &[(&str, u64)]) -> String {
    let fits = units.iter().find(|(_, size)| number.is_multiple_of(*size));
    let (name, size) = fits.or(units.last()).copied().unwrap_or(("", 1));
    format!("{}{name}", number / size)
}

impl Display for Value {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        match self {
            Value::Flag(value) => write!(f, "{value}"),
            Value::Count(value) => write!(f, "{value}"),
            Value::Bytes(value) => write!(f, "\"{}\"", in_units(*value, &SIZES)),
            Value::Time(value) => write!(f, "\"{}\"", in_units(value.as_secs(), &TIMES)),
            Value::Text(value) => f.write_str(&quoted(value)),
            Value::Texts(values) => {
                write!(f, "[{}]", values.iter().map(|value| quoted(value)).collect::<Vec<_>>().join(", "))
            }
        }
    }
}

/// TOML has the same escapes as JSON, except for one character that JSON leaves as it is.
fn quoted(text: &str) -> String {
    serde_json::Value::from(text).to_string().replace('\u{7f}', "\\u007f")
}

impl Kind {
    /// What to write, for messages about mistakes.
    fn description(self) -> String {
        match self {
            Kind::Flag => "true or false".into(),
            Kind::Count => "a whole number, at least 1".into(),
            Kind::Size(0) => "a size with its unit, MB or GB, such as \"12GB\"".into(),
            Kind::Size(least) => {
                format!("a size with its unit, MB or GB, such as \"12GB\", at least {}", Value::Bytes(least))
            }
            Kind::Time(0) => "a time with its unit, s, min, or h, such as \"3min\"".into(),
            Kind::Time(least) => {
                let least = Value::Time(Duration::from_secs(least));
                format!("a time with its unit, s, min, or h, such as \"3min\", at least {least}")
            }
            Kind::Choice(names) => {
                let names: Vec<String> = names.iter().map(|name| format!("\"{name}\"")).collect();
                format!("one of {}", names.join(", "))
            }
            Kind::Folder => "a path from the root, such as \"/path/to/a/folder\"".into(),
            Kind::Folders => "a list of paths from the root, such as [\"/path/to/a/folder\"]".into(),
            Kind::Texts => "a list of texts, such as [\"one\", \"two\"]".into(),
        }
    }

    fn read(self, value: &DeValue) -> Option<Value> {
        let text = value.as_str();
        match self {
            Kind::Flag => value.as_bool().map(Value::Flag),
            Kind::Count => {
                let number = value.as_integer()?;
                let number = u64::from_str_radix(number.as_str(), number.radix()).ok()?;
                (number > 0).then_some(Value::Count(number))
            }
            Kind::Size(least) => with_unit(text?, &SIZES).filter(|size| *size >= least).map(Value::Bytes),
            Kind::Time(least) => {
                let seconds = with_unit(text?, &TIMES).filter(|seconds| *seconds >= least)?;
                Some(Value::Time(Duration::from_secs(seconds)))
            }
            Kind::Choice(names) => names.contains(&text?).then(|| Value::Text(text.unwrap_or_default().into())),
            Kind::Folder => text.filter(|path| Path::new(path).is_absolute()).map(|path| Value::Text(path.into())),
            Kind::Folders | Kind::Texts => {
                let texts = value.as_array()?.iter().map(|item| item.get_ref().as_str().map(String::from));
                let texts = texts.collect::<Option<Vec<String>>>()?;
                let is_right = |text: &String| !matches!(self, Kind::Folders) || Path::new(text).is_absolute();
                texts.iter().all(is_right).then_some(Value::Texts(texts))
            }
        }
    }
}

/// A name that can be in a file. Without a table, it stands before all of them.
#[derive(Clone, Copy, Debug)]
pub struct Name {
    pub table: &'static str,
    pub key: &'static str,
    pub kind: Kind,
}

impl Display for Name {
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        if self.table.is_empty() {
            write!(f, "\"{}\"", self.key)
        } else {
            write!(f, "\"{}\" in [{}]", self.key, self.table)
        }
    }
}

/// What a file says, by table and key.
pub type Found = BTreeMap<(&'static str, &'static str), Value>;

pub fn read(path: &Path, names: &[Name]) -> Result<Found, String> {
    let text = std::fs::read_to_string(path).map_err(|problem| format!("{}: {problem}", path.display()))?;
    parse(&text, names).map_err(|(line, problem)| format!("{}, line {line}: {problem}", path.display()))
}

/// A mistake comes with its line.
pub fn parse(text: &str, names: &[Name]) -> Result<Found, (usize, String)> {
    let at = |position: usize, problem: String| {
        let before = &text.as_bytes()[..position.min(text.len())];
        (1 + before.iter().filter(|byte| **byte == b'\n').count(), problem)
    };
    let file = DeTable::parse(text).map_err(|problem| {
        at(problem.span().map_or(0, |span| span.start), problem.message().trim().replace('\n', ", "))
    })?;
    let mut found = Found::new();
    let mut add = |table: &str, key: &Spanned<_>, value: &Spanned<DeValue>| {
        let (start, key): (usize, &std::borrow::Cow<str>) = (key.span().start, key.get_ref());
        let name = names.iter().find(|name| name.table == table && name.key == *key);
        let name = name.ok_or_else(|| at(start, unknown(table, key, names)))?;
        let problem = || at(value.span().start, format!("{name} has to be {}", name.kind.description()));
        found.insert((name.table, name.key), name.kind.read(value.get_ref()).ok_or_else(problem)?);
        Ok(())
    };
    for (key, value) in file.get_ref() {
        let name = key.get_ref();
        match value.get_ref().as_table() {
            Some(entries) if names.iter().any(|known| !known.table.is_empty() && known.table == *name) => {
                for (key, value) in entries {
                    add(name, key, value)?;
                }
            }
            Some(_) if !names.iter().any(|known| known.table.is_empty() && known.key == *name) => {
                return Err(at(key.span().start, unknown_table(name, names)));
            }
            _ => add("", key, value)?,
        }
    }
    Ok(found)
}

fn unknown_table(table: &str, names: &[Name]) -> String {
    let mut tables: Vec<&str> = names.iter().map(|name| name.table).filter(|table| !table.is_empty()).collect();
    tables.dedup();
    let nearest = tables.iter().min_by_key(|known| distance(known, table));
    let hint =
        nearest.map_or("Names stand without a table here".into(), |nearest| format!("Did you mean [{nearest}]?"));
    format!("there is no table [{table}]. {hint}")
}

fn unknown(table: &str, key: &str, names: &[Name]) -> String {
    // The right name in the wrong table is nearer than another name in the right one.
    let far = |name: &&Name| (2 * distance(name.key, key) + usize::from(name.table != table), name.key);
    let nearest = names.iter().min_by_key(far).map(|name| format!(". Did you mean {name}?")).unwrap_or_default();
    let place = if table.is_empty() { "outside of the tables".into() } else { format!("in [{table}]") };
    format!("there is no \"{key}\" {place}{nearest}")
}

/// How many letters have to be added, removed, or replaced.
fn distance(left: &str, right: &str) -> usize {
    let right: Vec<char> = right.chars().collect();
    let mut row: Vec<usize> = (0..=right.len()).collect();
    for (line, a) in left.chars().enumerate() {
        let mut before = std::mem::replace(&mut row[0], line + 1);
        for (column, b) in right.iter().enumerate() {
            let changed = before + usize::from(a != *b);
            before = row[column + 1];
            row[column + 1] = changed.min(before + 1).min(row[column] + 1);
        }
    }
    row[right.len()]
}

#[cfg(test)]
mod tests {
    use super::*;

    const NAMES: &[Name] = &[
        Name { table: "", key: "axioms", kind: Kind::Texts },
        Name { table: "limits", key: "cores", kind: Kind::Count },
        Name { table: "limits", key: "memory", kind: Kind::Size(1_000_000) },
        Name { table: "files", key: "keep_for", kind: Kind::Time(0) },
        Name { table: "files", key: "folder", kind: Kind::Folder },
        Name { table: "files", key: "others", kind: Kind::Folders },
        Name { table: "files", key: "mode", kind: Kind::Choice(&["on", "off"]) },
        Name { table: "files", key: "is_on", kind: Kind::Flag },
    ];

    #[test]
    fn values_are_read_with_their_units() {
        let one = |line: &str| {
            let table = NAMES.iter().find(|name| line.starts_with(name.key)).unwrap().table;
            let text = if table.is_empty() { line.into() } else { format!("[{table}]\n{line}") };
            parse(&text, NAMES).unwrap().into_values().next().unwrap()
        };
        let time = |seconds| Value::Time(Duration::from_secs(seconds));
        for (line, value) in [
            ("cores = 7", Value::Count(7)),
            ("cores = 0x10 # sixteen", Value::Count(16)),
            ("memory = \"12GB\"", Value::Bytes(12_000_000_000)),
            ("memory = \"1500 MB\"", Value::Bytes(1_500_000_000)),
            ("keep_for = \"0s\"", time(0)),
            ("keep_for = \"90s\"", time(90)),
            ("keep_for = \"3min\"", time(180)),
            ("keep_for = \"4h\"", time(14400)),
            ("folder = '/a b'", Value::Text("/a b".into())),
            ("others = [\"/a\", \"/b\"]", Value::Texts(vec!["/a".into(), "/b".into()])),
            ("mode = \"off\"", Value::Text("off".into())),
            ("is_on = true", Value::Flag(true)),
            ("axioms = []", Value::Texts(Vec::new())),
        ] {
            let read = one(line);
            assert_eq!(read, value, "{line}");
            // What is printed means the same.
            assert_eq!(one(&format!("{} = {read}", line.split(' ').next().unwrap())), value, "{read}");
        }
    }

    #[test]
    fn each_mistake_is_named_with_its_line() {
        for (text, line, parts) in [
            ("\n[limits]\ncore = 3", 3, &["no \"core\" in [limits]", "\"cores\" in [limits]?"][..]),
            ("[limits]\nkeep_for = \"3min\"", 2, &["no \"keep_for\" in [limits]", "\"keep_for\" in [files]?"]),
            ("cores = 3", 1, &["no \"cores\" outside of the tables", "\"cores\" in [limits]?"]),
            ("axioms = []\n[limit]", 2, &["no table [limit]", "[limits]?"]),
            ("[limits]\ncores = 0", 2, &["\"cores\" in [limits] has to be a whole number, at least 1"]),
            ("[limits]\ncores = -1", 2, &["at least 1"]),
            ("[limits]\ncores = 1.5", 2, &["at least 1"]),
            ("[limits]\ncores = \"3\"", 2, &["at least 1"]),
            ("[limits]\ncores = 99999999999999999999999", 2, &["at least 1"]),
            ("[limits]\nmemory = 12", 2, &["with its unit, MB or GB"]),
            ("[limits]\nmemory = \"12\"", 2, &["with its unit, MB or GB"]),
            ("[limits]\nmemory = \"12gb\"", 2, &["with its unit, MB or GB"]),
            ("[limits]\nmemory = \"-1GB\"", 2, &["with its unit, MB or GB"]),
            ("[limits]\nmemory = \"99999999999999GB\"", 2, &["with its unit, MB or GB"]),
            ("[limits]\nmemory = \"0MB\"", 2, &["at least \"1MB\""]),
            ("[files]\nkeep_for = \"3GB\"", 2, &["s, min, or h"]),
            ("[files]\nkeep_for = \"3 minutes\"", 2, &["s, min, or h"]),
            ("[files]\nfolder = \"a\"", 2, &["a path from the root"]),
            ("[files]\nothers = \"/a\"", 2, &["a list of paths"]),
            ("[files]\nothers = [\n\"/a\",\n\"b\"]", 2, &["a list of paths"]),
            ("[files]\nmode = \"maybe\"", 2, &["one of \"on\", \"off\""]),
            ("[files]\nis_on = \"true\"", 2, &["true or false"]),
            ("[files]\nis_on = true\nis_on = true", 3, &["duplicate key"]),
            ("limits = 3", 1, &["no \"limits\" outside of the tables"]),
            ("[axioms]\na = 1", 1, &["\"axioms\" has to be a list of texts"]),
            ("[limits]\ncores =", 2, &[]),
            ("[limits\ncores = 3", 1, &[]),
        ] {
            let (found, problem) = parse(text, NAMES).unwrap_err();
            assert_eq!(found, line, "{text}: {problem}");
            assert!(!problem.is_empty() && parts.iter().all(|part| problem.contains(part)), "{text}: {problem}");
        }
    }

    #[test]
    fn the_nearest_name_has_the_fewest_changes() {
        for (left, right, count) in [("", "abc", 3), ("abc", "abc", 0), ("cores", "core", 1), ("kitten", "sitting", 3)]
        {
            assert_eq!((distance(left, right), distance(right, left)), (count, count), "{left} {right}");
        }
    }
}
