//! The setup files that Lake writes for Lean: a module's options, and where its imports' compiled files are.

use serde_json::{Map, Value, json};
use std::path::Path;

pub fn read_setup(path: &Path) -> Result<Value, String> {
    let text = std::fs::read_to_string(path).map_err(|problem| format!("{}: {problem}", path.display()))?;
    serde_json::from_str(&text).map_err(|problem| format!("{}: {problem}", path.display()))
}

/// Adds the parts for `import all` to those that Lake lists for other imports.
///
/// The worker reads them to judge what initializers do. Without them, it doesn't know the code, and checks nothing in a
/// process that several files share. They change nothing that a file sees.
pub fn add_private_parts(setup: &mut Value) {
    for files in setup["importArts"].as_object_mut().into_iter().flat_map(Map::values_mut) {
        let Some(parts) = files[0].as_array_mut() else { continue };
        // Of a module that is imported for its public part only, Lake lists one file.
        let known = parts.len();
        let Some(first) = parts.first().and_then(Value::as_str).filter(|_| known < 3) else { continue };
        let others = [".server", ".private"].map(|part| format!("{first}{part}"));
        if others[known - 1..].iter().all(|path| Path::new(path).is_file()) {
            parts.extend(others.into_iter().skip(known - 1).map(Value::from));
        }
    }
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

    #[test]
    fn private_parts_are_added_only_if_they_exist() {
        let folder = std::env::temp_dir().join(format!("loial-setup-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        for file in ["b.olean.private", "e.olean.server", "e.olean.private"] {
            std::fs::write(folder.join(file), "").unwrap();
        }
        let path = |name: &str| folder.join(name).display().to_string();
        let parts = |name: &str| json!([[path(name), path(&format!("{name}.server"))], []]);
        let mut found = setup(
            json!({"B": parts("b.olean"), "C": parts("c.olean"), "D": [[path("b.olean")]], "E": [[path("e.olean")]]}),
            json!({}),
        );
        let before = found.clone();
        add_private_parts(&mut found);
        assert_eq!(found["importArts"]["B"][0][2], path("b.olean.private"));
        assert_eq!(found["importArts"]["C"], before["importArts"]["C"]);
        assert_eq!(found["importArts"]["D"], before["importArts"]["D"]);
        assert_eq!(
            found["importArts"]["E"][0],
            json!(["", ".server", ".private"].map(|part| path(&format!("e.olean{part}"))))
        );
        std::fs::remove_dir_all(folder).unwrap();
    }
}
