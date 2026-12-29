# Changelog

## 0.1.0

The first release. It has `loial check` for files that are being edited, `loial build` for files and whole projects, recorded
proofs that are replayed instead of searched, a store of built files for all worktrees, and one server that keeps to a number of
cores and an amount of memory. It supports Lean 4.35.0, 4.36.0,
4.37.1, and 4.38.0-rc2. The last two were also compared with Lean on 39 files that use Mathlib, and with 4.36.0, Loial builds OSR-Lean.

These are the changes since the last published commit, ce88282:

### Changed

- `sorry`, and axioms that aren't allowed, don't fail a command anymore. The files are built, the output names them, and the exit code
  is 0. `--strict`, or `strict = true` in the project's `loial.toml`, makes them errors, as before. **So exit code 0 alone no longer
  means proved.** Use `--strict` in CI and for agents.
- `loial --help` is shorter. `loial help development` has the commands for work on Loial itself.

### Added

- `uv tool install loial` installs Loial, without Rust on macOS on Apple silicon and on Linux on ARM64 and x86-64.
- `loial build` works in projects whose default target is a program, such as those from `lake new`. It builds the Lean files and leaves
  linking to `lake build`.
- On file systems that can't clone files, such as ext4, the store has copies. Before, there was no store.
- `loial check` without files works before the first commit.

### Fixed

- **`loial check` could accept a text that no longer works**, because it used recordings for a file without a compiled version, which is also
  the state after a failed `lake build`, and because it believed builds with replayed proofs. Now it uses neither. After such a build, the
  first check of a file runs all of it.
- `loial check` could reuse a proof although a theorem above it had got a helper, such as a `let rec`, that changes what the text means.
- `loial check` could reject a file that is right, if a reused proof has a `let rec` whose function is used further down.
- **`loial build --since` left out changes in files that aren't Lean files**, and said "finished: 0 files". After a change of the lakefile,
  `lean-toolchain`, the manifest, or `loial.toml`, all files count as changed now, and files with `include_str` are looked at again. A line
  names what doesn't count.
- **`loial build` could miss a `sorry` in an `example`** where `lean` checks the file and `warn.sorry` is off, for example behind a macro or
  with an `initialize` in an import. It is named now, and where Loial can't tell, it says so and `--strict` rejects the file.
- **`loial build` could miss a `sorry`.** In a file with `module` in which `warn.sorry` is off, a declaration with `sorry` wasn't
  reported, neither for the file nor for those that import it, so the build said "finished" with exit code 0, also with `--strict`.
  `loial check` reported it. If the warning was on, `loial build` reported the file without the name of the declaration.
- **`loial build` could lose the error of a `grind` that fails.** The build named the declaration as one with `sorry`, although there is
  none in the text. Now the tactic itself always runs. As a second check that depends on no tactic, Lean gets every file that has
  `sorry` in a proof but not in its text. Warnings of `simpa` were lost in the same way.
- **`loial check` could reuse a proof whose text no longer works.** This happened if an import was built again after a change, for example of
  an argument from explicit to implicit, if a macro in an import had changed, and with `include_str` in a proof. Now a proof is reused only if
  nothing has changed that its text could notice. After a new or changed statement in an import, files that import it run completely.
- Tactics that need nearly all of `maxHeartbeats` could fail in Loial, because the search for something to record counted, too.
- Recordings of single tactics (`--recordings searches`) from earlier versions aren't used anymore, because they could hide a warning.
- **`loial build` didn't see what comes from a package.** If a theorem of the project used something of a downloaded package that rests
  on an axiom or on `sorry`, `loial build` said "finished", also with `--strict`. `loial check` reported it for the file itself, but not
  for files that import it. Now both say what `#print axioms` says.
- **A text that Lean never saw could count as built.** If a file was changed during a build and then changed back, as with `git stash`
  and `git stash pop`, the compiled file of the other text could get the record of this one, and could go to other worktrees through
  the store. Now Lean gets exactly the text that the record is about. The same holds for files that are read with `include_str`, and a
  build notices if another program builds the same project, or if a lakefile changes while Lake reads it.

  Because of these mistakes, nothing that earlier versions have built counts as finished. The first `loial build` builds the project's
  files again. Recorded proofs are still used.
- `loial check` missed `sorry` in the default value of a structure's field.
- `bv_decide` didn't find Lean's `cadical`, so proofs that need it were rejected.
- **`--since` and `loial check` without files could leave out changes without a word.** For a deleted or renamed file, the files that import
  it are built now, so the build fails as with Lake. A changed file that belongs to no library is named, and the exit code is 2. Changes
  in packages in the project's folder count. Changed files of other projects below the folder are named.
- Links to files and folders are followed, as Lake does. `loial build` left them out without a word. The same holds for files in folders
  whose names begin with a dot.
- **Old results could stay after a change outside of the project's files.** Now everything counts that decides which Lean and which packages
  are used: `lean-toolchain` in a folder above, an override or the default version of `elan`, another `lean` on the path,
  `.lake/package-overrides.json`, and lakefiles of packages with other names. Before, Loial could go on with the earlier version, or stop
  with "the worker was built for" another one.
- **`lean_arguments` in `loial.toml` counted only for files that were built anyway.** Now a change of them makes all files of the project
  out of date, and files that Lake has built don't count if there are any, because Lake doesn't know these arguments. Files that a `lean`
  process checks get them, too.
- **A failure under `--fresh` could disappear again.** If the text of a proof no longer works, `--fresh` rejects the file, but the next
  `loial build` replayed the recorded proof and called the file finished. Now nothing is replayed for a file that Lean has rejected, until
  the file or something that it depends on changes.
- `loial build` also says how many proofs earlier builds have replayed in files that are up to date or come from the store.
- An option for `sorry` in the lakefile's `moreLeanArgs`, and `include_str` through a macro of an imported file, are noticed, too.
- If less than 10 GB are free, no files are added to the store. `loial build` says so now.
- An answer names both `sorry` and additional axioms, not only the first kind. `debug.skipKernelTC` counts as not proved, too.
- If a compiled file was damaged, `loial check` says "not checked", and which one it is. It said "rejected".
- `loial check` could say "was initialized for another file" although nothing was wrong, if several projects shared the server.
- Modules of two libraries whose names differ only in upper and lower case are refused on macOS, where their compiled files are the same.
- **A wrong file could be checked.** If two libraries of a project have different source folders (`srcDir`) and a module of the
  same name, `loial check` and `loial build` could read the other file instead of the one that was named, and call a false theorem
  checked. `loial build` without files left one of the two out and said nothing. Now, `loial check` reads the file that was named,
  and `loial build` refuses such files with a message.
- **An import could mean the module of the wrong package.** If a project and a package that it requires, or two packages, have
  a module of the same name, `lake build` refuses the import unless they are the same. Loial took the first of them. Now it always
  refuses the import.

  Projects in which every module name belongs to one file weren't affected by these two mistakes.
- **A build could go on forever.** If a file's imports couldn't be loaded, and no other file was being checked, `loial build` tried again
  without end.
- Modules with names like those of Lean's own, such as `Std.More`, are refused. With such a module, Lean doesn't find its own ones, so
  `lake build` fails, but `loial check` could say "checked".
- **`loial stop --all` could end the servers of other work.** If `TMPDIR` was too long for a socket, Loial used the place of commands
  with `TMPDIR=/tmp`. Now it has a place of its own.
- A build without any files in its default targets said "finished". It is an error now.
- A missing package made `loial check` say "rejected" instead of "not checked".
- Unsupported versions of Lean, projects without Git, folders in place of files, and misspelled commands have messages that say what
  to do.
