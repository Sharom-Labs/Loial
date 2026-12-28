//! Reading the header of a Lean file: `module`, `prelude`, and the import lines.
//!
//! This follows `Lean.Parser.Module.header` and `Lean.Elab.HeaderSyntax.imports` (Lean v4.35.0 to v4.38.0-rc2). Loial needs the
//! header before any Lean process runs, so it can't ask Lean for it.

use std::fmt;

/// One import with its modifiers, as Lean sees it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Import {
    pub module: String,
    /// `public import`, or any import of a file without `module`.
    pub is_exported: bool,
    pub is_meta: bool,
    pub import_all: bool,
}

impl fmt::Display for Import {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_exported {
            formatter.write_str("public ")?;
        }
        if self.is_meta {
            formatter.write_str("meta ")?;
        }
        formatter.write_str("import ")?;
        if self.import_all {
            formatter.write_str("all ")?;
        }
        formatter.write_str(&self.module)
    }
}

/// The header of a file. `imports` includes the imports of `Init` that Lean adds without `prelude`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Header {
    pub is_module: bool,
    pub is_prelude: bool,
    pub imports: Vec<Import>,
}

/// Parses the header at the start of `source`.
pub fn parse_header(source: &str) -> Result<Header, String> {
    Ok(split_header(source)?.0)
}

/// The header, and the text of `source` up to the end of the last import.
pub fn split_header(source: &str) -> Result<(Header, &str), String> {
    let mut scanner = Scanner { rest: source };
    scanner.skip_space()?;
    let is_module = scanner.take_word("module");
    let mut after_header = if is_module { scanner.rest } else { source };
    scanner.skip_space()?;
    let is_prelude = scanner.take_word("prelude");
    if is_prelude {
        after_header = scanner.rest;
    }
    let mut imports = Vec::new();
    if !is_prelude {
        for is_meta in [false, true] {
            imports.push(Import { module: "Init".into(), is_exported: true, is_meta, import_all: false });
        }
    }
    loop {
        scanner.skip_space()?;
        let is_public = scanner.take_word("public");
        scanner.skip_space()?;
        let is_meta = scanner.take_word("meta");
        scanner.skip_space()?;
        if !scanner.take_word("import") {
            // `public section` or `meta def`, for example: the header is over.
            break;
        }
        scanner.skip_space()?;
        let import_all = scanner.take_word("all");
        scanner.skip_space()?;
        let module = scanner.take_module_name()?;
        imports.push(Import { module, is_exported: is_public || !is_module, is_meta, import_all });
        after_header = scanner.rest;
    }
    Ok((Header { is_module, is_prelude, imports }, &source[..source.len() - after_header.len()]))
}

struct Scanner<'source> {
    rest: &'source str,
}

fn is_identifier_character(character: char) -> bool {
    character.is_alphanumeric() || matches!(character, '_' | '\'' | '!' | '?')
}

impl Scanner<'_> {
    /// Skips white space, line comments, and nested block comments. Documentation comments end the header.
    fn skip_space(&mut self) -> Result<(), String> {
        loop {
            self.rest = self.rest.trim_start();
            if self.rest.starts_with("--") {
                self.rest = self.rest.find('\n').map_or("", |end| &self.rest[end..]);
            } else if self.rest.starts_with("/-") && !self.rest.starts_with("/--") && !self.rest.starts_with("/-!") {
                self.skip_block_comment()?;
            } else {
                return Ok(());
            }
        }
    }

    fn skip_block_comment(&mut self) -> Result<(), String> {
        let mut depth = 0usize;
        let bytes = self.rest.as_bytes();
        let mut position = 0;
        while position + 1 < bytes.len() {
            match &bytes[position..position + 2] {
                b"/-" => {
                    depth += 1;
                    position += 2;
                }
                b"-/" => {
                    depth -= 1;
                    position += 2;
                    if depth == 0 {
                        self.rest = &self.rest[position..];
                        return Ok(());
                    }
                }
                _ => position += 1,
            }
        }
        Err("a comment before the imports is not closed".into())
    }

    fn take_word(&mut self, word: &str) -> bool {
        match self.rest.strip_prefix(word) {
            Some(after) if !after.starts_with(|next| is_identifier_character(next) || next == '.') => {
                self.rest = after;
                true
            }
            _ => false,
        }
    }

    /// Takes a dotted name. Components in `«»` keep their quotes, as in Lean's own output.
    fn take_module_name(&mut self) -> Result<String, String> {
        let start = self.rest;
        let mut length = 0;
        loop {
            let component = &start[length..];
            let component_length = if component.starts_with('«') {
                component.find('»').ok_or("a quoted name in an import is not closed")? + '»'.len_utf8()
            } else {
                component.find(|character| !is_identifier_character(character)).unwrap_or(component.len())
            };
            if component_length == 0 {
                let found: String = start.chars().take(20).collect();
                return Err(format!("expected a module name after `import`, found {found:?}"));
            }
            length += component_length;
            let has_next_component = start[length..]
                .strip_prefix('.')
                .is_some_and(|after| after.starts_with(|next| is_identifier_character(next) || next == '«'));
            if !has_next_component {
                break;
            }
            length += 1;
        }
        self.rest = &start[length..];
        Ok(start[..length].to_string())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn written_imports(source: &str) -> Vec<String> {
        parse_header(source).unwrap().imports[2..].iter().map(Import::to_string).collect()
    }

    #[test]
    fn reads_every_import_form() {
        let source = "/- license /- nested -/ -/\nmodule -- shake: keep\n\npublic import A.B\nimport all C\n\
                      public meta import «odd name».D\nmeta import E -- why\n\n/-! docs -/\nimport F";
        assert_eq!(
            written_imports(source),
            ["public import A.B", "import all C", "public meta import «odd name».D", "meta import E"]
        );
        assert!(parse_header(source).unwrap().is_module);
    }

    #[test]
    fn imports_of_other_files_are_exported() {
        assert_eq!(written_imports("import A B"), ["public import A"]);
        assert_eq!(written_imports("import A import B\ndef x := 1"), ["public import A", "public import B"]);
    }

    #[test]
    fn header_ends_before_other_commands() {
        let header = parse_header("module\nimport A\npublic section\nimport B").unwrap();
        assert_eq!(header.imports.len(), 3);
        assert_eq!(parse_header("importantName").unwrap().imports.len(), 2);
        assert!(!parse_header("module.foo").unwrap().is_module);
    }

    #[test]
    fn prelude_has_no_implicit_imports() {
        let header = parse_header("module\nprelude\npublic import Init.Core").unwrap();
        assert!(header.is_prelude);
        assert_eq!(header.imports.len(), 1);
    }

    #[test]
    fn header_text_ends_with_the_last_import() {
        let source = "module -- why\nimport A\nimport B -- because\n\npublic section";
        assert_eq!(split_header(source).unwrap().1, "module -- why\nimport A\nimport B");
        assert_eq!(split_header("/- note -/ def x := 1").unwrap().1, "");
    }

    #[test]
    fn broken_headers_are_errors() {
        assert!(parse_header("/- never closed\nimport A").is_err());
        assert!(parse_header("import 'A").is_ok());
        assert!(parse_header("import (").is_err());
    }
}
