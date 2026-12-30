# Changelog

The newest version comes first. In each version, the list of what was wrong comes first, and says which versions it affects.

## 0.1.1

### Fixed

- **A command could need a little more than `maxRecDepth` allows** (0.1.0 and earlier). `loial check` and `loial build`, also with
  `--fresh`, accepted theorems and definitions that Lean rejects with "maximum recursion depth has been reached". That happened only
  after `set_option ... in` or `open ... in`, or if a macro makes several commands, and only if the limit is missed by one step for each of
  these. The kernel had checked what was accepted. What 0.1.0 has built isn't built again because of this. To have the text of a file run again, use
  `loial check --fresh FILE`.
- `loial check` could reuse a proof from a file in Lake's artifact cache, although `loial build` had put the file there with a replayed
  proof (0.1.0). Now it runs all of such a file at the first check. We haven't seen a wrong answer from this.

### Changed

- `loial check` runs fewer proofs again after an edit. If a theorem further up has a new proof, those that name it needn't run again only
  because something else stands above it. Words such as `where` in comments don't count anymore.

## 0.1.0

The first release:

- `loial check` for files that are being edited, and `loial build` for files and whole projects
- finished proofs are recorded, and replayed instead of searched
- a store of built files for all worktrees of a project
- one server for all projects, which keeps to a number of cores and an amount of memory
- Lean 4.35.0, 4.36.0, 4.37.1, and 4.38.0-rc2
- macOS on Apple silicon, and Linux on x86-64 and ARM64
