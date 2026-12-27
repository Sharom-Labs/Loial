//! How many cores a command may use.

use serde_json::Value;
use std::num::NonZeroUsize;

pub const VARIABLE: &str = "LOIAL_JOBS";

/// One limit for everything that a command runs: files side by side, and proofs within a file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Jobs(NonZeroUsize);

impl Jobs {
    /// The command line comes before the environment, and that before the project's configuration. If none of them says
    /// anything, all cores are used.
    pub fn choose(argument: Option<&str>, variable: Option<&str>, setting: &Value) -> Result<Jobs, String> {
        if let Some(text) = argument {
            return Jobs::parse(text).ok_or_else(|| problem("--jobs", text));
        }
        if let Some(text) = variable {
            return Jobs::parse(text).ok_or_else(|| problem(VARIABLE, text));
        }
        if !setting.is_null() {
            let number = setting.as_u64().and_then(|number| Jobs::parse(&number.to_string()));
            return number.ok_or_else(|| problem("\"jobs\" in the configuration", &setting.to_string()));
        }
        Ok(Jobs(NonZeroUsize::new(all_cores()).unwrap_or(NonZeroUsize::MIN)))
    }

    fn parse(text: &str) -> Option<Jobs> {
        // `parse` would also accept a sign.
        text.bytes().all(|byte| byte.is_ascii_digit()).then(|| text.parse().ok().map(Jobs)).flatten()
    }

    pub fn count(self) -> usize {
        self.0.get()
    }
}

/// How many cores this machine has for the process.
pub fn all_cores() -> usize {
    std::thread::available_parallelism().map_or(1, NonZeroUsize::get)
}

fn problem(place: &str, text: &str) -> String {
    format!("{place} is {text:?}, but it has to be a number of cores, at least 1")
}

/// Takes `-j N`, `-jN`, `--jobs N`, and `--jobs=N` out of the arguments. The last one counts.
pub fn take_argument(arguments: &mut Vec<String>) -> Result<Option<String>, String> {
    let mut found = None;
    let mut others = Vec::new();
    let mut remaining = std::mem::take(arguments).into_iter();
    while let Some(argument) = remaining.next() {
        if argument == "-j" || argument == "--jobs" {
            found = Some(remaining.next().ok_or_else(|| format!("{argument} needs a number of cores"))?);
        } else if let Some(value) = argument.strip_prefix("--jobs=") {
            found = Some(value.into());
        } else if let Some(value) = argument.strip_prefix("-j") {
            found = Some(value.into());
        } else {
            others.push(argument);
        }
    }
    *arguments = others;
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn the_nearest_setting_counts() {
        let count = |argument, variable, setting| Jobs::choose(argument, variable, &setting).unwrap().count();
        assert_eq!(count(Some("2"), Some("3"), json!(4)), 2);
        assert_eq!(count(None, Some("3"), json!(4)), 3);
        assert_eq!(count(None, None, json!(4)), 4);
        assert_eq!(count(None, None, Value::Null), std::thread::available_parallelism().unwrap().get());
    }

    #[test]
    fn nonsense_is_an_error_wherever_it_is() {
        for text in ["0", "-1", "+2", "", "two", "1.5"] {
            assert!(Jobs::choose(Some(text), None, &Value::Null).unwrap_err().contains("--jobs"), "{text}");
            assert!(Jobs::choose(None, Some(text), &Value::Null).unwrap_err().contains(VARIABLE), "{text}");
        }
        for setting in [json!(0), json!(-1), json!("4"), json!(1.5)] {
            assert!(Jobs::choose(None, None, &setting).unwrap_err().contains("configuration"), "{setting}");
        }
    }

    #[test]
    fn all_spellings_are_taken_out() {
        for spelling in [&["-j", "4"][..], &["-j4"], &["--jobs", "4"], &["--jobs=4"]] {
            let mut arguments: Vec<String> =
                ["check"].iter().chain(spelling).chain(&["A.lean"]).map(|s| s.to_string()).collect();
            assert_eq!(take_argument(&mut arguments).unwrap().as_deref(), Some("4"));
            assert_eq!(arguments, ["check", "A.lean"]);
        }
        assert!(take_argument(&mut vec!["-j".into()]).is_err());
    }
}
