//! The setup files that Lake writes for Lean: a module's options, and where its imports' compiled files are.

use serde_json::{Map, Value, json};
use std::path::Path;

pub fn read_setup(path: &Path) -> Result<Value, String> {
    let text = std::fs::read_to_string(path).map_err(|problem| format!("{}: {problem}", path.display()))?;
    serde_json::from_str(&text).map_err(|problem| format!("{}: {problem}", path.display()))
}

/// One setup for loading the imports of several modules at once.
///
/// Fails if the modules need different options, plugins, or libraries: Lean has these once per process.
pub fn merge_setups(setups: &[Value]) -> Result<Value, String> {
    let first = setups.first().ok_or("there is no setup to merge")?;
    let mut artifacts = Map::new();
    for setup in setups {
        for field in ["isModule", "options", "plugins", "dynlibs"] {
            if setup[field] != first[field] {
                return Err(format!("{} and {} differ in {field}", first["name"], setup["name"]));
            }
        }
        for (module, files) in setup["importArts"].as_object().into_iter().flatten() {
            let merged = match artifacts.get(module) {
                Some(known) => merge_artifacts(known, files).ok_or_else(|| {
                    format!("{} and another file use different compiled files of {module}", setup["name"])
                })?,
                None => files.clone(),
            };
            artifacts.insert(module.clone(), merged);
        }
    }
    Ok(json!({
        "name": "_loial",
        "isModule": first["isModule"],
        "options": first["options"],
        "plugins": first["plugins"],
        "dynlibs": first["dynlibs"],
        "importArts": artifacts,
    }))
}

/// Lake lists only the parts of a module that the importing file may see, so one list can be the start of the other.
/// The entries are lists of file names, or lists of such lists.
fn merge_artifacts(left: &Value, right: &Value) -> Option<Value> {
    match (left, right) {
        (Value::Array(left), Value::Array(right)) => {
            let (short, long) = if left.len() <= right.len() { (left, right) } else { (right, left) };
            let mut merged = long.clone();
            for (position, item) in short.iter().enumerate() {
                merged[position] = merge_artifacts(item, &long[position])?;
            }
            Some(Value::Array(merged))
        }
        _ => (left == right).then(|| left.clone()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn setup(artifacts: Value, options: Value) -> Value {
        json!({"name": "A", "isModule": true, "options": options, "plugins": [], "dynlibs": [], "importArts": artifacts})
    }

    #[test]
    fn keeps_every_part_that_any_file_needs() {
        let public = setup(json!({"B": [["b.olean"], ["b.ir.sig", "b.ir"]]}), json!({}));
        let private = setup(json!({"B": [["b.olean", "b.olean.server"], ["b.ir.sig"]], "C": [["c.olean"]]}), json!({}));
        let merged = merge_setups(&[public, private]).unwrap();
        let expected = json!({"B": [["b.olean", "b.olean.server"], ["b.ir.sig", "b.ir"]], "C": [["c.olean"]]});
        assert_eq!(merged["importArts"], expected);
    }

    #[test]
    fn refuses_contradictions() {
        let one = setup(json!({"B": [["old.olean"]]}), json!({}));
        let two = setup(json!({"B": [["new.olean"]]}), json!({}));
        assert!(merge_setups(&[one.clone(), two]).unwrap_err().contains("compiled files of B"));
        let other_options = setup(json!({}), json!({"autoImplicit": false}));
        assert!(merge_setups(&[one, other_options]).unwrap_err().contains("options"));
    }
}
