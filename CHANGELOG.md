# Changelog

## Unreleased

### Fixed

- **A wrong file could be checked.** If two libraries of a project have different source folders (`srcDir`) and a module of the
  same name, `loial check` and `loial build` could read the other file instead of the one that was named, and call a false theorem
  checked. `loial build` without files left one of the two out and said nothing. Now, `loial check` reads the file that was named,
  and `loial build` refuses such files with a message.
- **An import could mean the module of the wrong package.** If a project and a package that it requires, or two packages, have
  a module of the same name, `lake build` refuses the import unless they are the same. Loial took the first of them. Now it always
  refuses the import.

Projects in which every module name belongs to one file weren't affected.
