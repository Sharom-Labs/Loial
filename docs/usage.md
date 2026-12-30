# Using Loial

The [README](../README.md) says what Loial is, and how to install it. This page has the details.

## Checking

`loial check FILE...` checks files while you edit them, and everything that they import. Without files, it checks all that differ
from the last commit, and new files that Git doesn't ignore. It writes nothing that Lake sees.

- **What an answer covers.** It covers the file and its imports. Files that import it are counted if they see a change, and
  `--importers` checks them.
- **Proofs from earlier versions.** If the answer says that proofs were taken from an earlier version, the kernel has checked them for
  today's statements, but their text wasn't run. If the kernel has accepted a proof in an earlier check, and nothing that it could
  notice has changed since, it isn't asked again, and the answer counts such proofs separately. `--fresh` runs all texts, and the
  kernel checks everything.
- **Time.** A command of a file, such as a theorem, may take 60 seconds. `--limit SECONDS` changes that.

## Building

`loial build` works in every folder of a Lake project. It asks Lake about the project, and writes compiled files where Lake expects
them, so `lake build` goes on from there. Downloaded packages have to be there already.

- `loial build FILE...` or `loial build --since COMMIT` builds only these files and what they import. `--importers` adds all that import
  them. CI needs that: a change can break a file that wasn't changed itself.
- With `--since`, all files count as changed if the lakefile, `lean-toolchain`, the manifest, or `loial.toml` differs. If another file that
  isn't a Lean file differs, the files that can read it with `include_str` are built, unless they are up to date. The output says in one
  line that such files don't count otherwise, and that changes in nested Git repositories don't count at all. Only what is in the
  project's folder is compared. `loial check` without files looks only at Lean files.
- With `--since`, the importers of a deleted or renamed file are always built. A changed file that belongs to no library can't be built.
  It is named, and the exit code is 2, while the other files are built all the same.
- A file with an error stops only what depends on it. The next run goes on with what isn't finished.
- `--fresh` replays no recorded proofs.
- Programs (`lean_exe`) aren't linked. Loial builds their Lean files, and `lake build NAME` does the rest.
- Files that need targets of another kind, such as C libraries, have to be built by Lake. Loial says so.
- `incompleteUses` in the output of `--json` lists files that were built from recordings of an earlier version, which didn't note
  all modules that a proof uses. Their proofs are checked, but `lake shake` and other tools for import lists can call a needed import
  superfluous there. `loial build --fresh FILE...` corrects that.

## Exit codes, `sorry`, and axioms

| Code | Meaning |
|--:|:--|
| 0 | No errors. With `--strict`, everything is proved, too. |
| 1 | Rejected by Lean. With `--strict`, also if something isn't proved. |
| 2 | Not checked: the output says why. This is never a pass. |

`loial check` also ends with 1 if there is no plan for the project's files, for example because an import doesn't exist or a module has a
name that Loial refuses. `loial build` ends with 2 then.

Without `--strict`, `sorry` and axioms that aren't allowed are no errors, as with Lake. The files are built, and so are those that
import them. But each answer names them, also if nothing had to be built, and also if they are only among the imports. `loial check`
says `accepted` for such a file, and never `checked`. With `--json`, `unproved` lists them. For `loial build`, `proved` says whether
everything is finished and nothing is in that list, and `ok` only says whether the exit code is 0.

`--strict` makes them errors for one command, and `strict = true` in the project's `loial.toml` for everyone. No option switches that
off. `allowed_axioms` in the same file allows some axioms, but `sorry` is never allowed. An answer always follows the command and the
project that it is for, whatever other commands or worktrees have asked for.

## What Loial doesn't notice

An answer depends on the project's files, the packages, the options, and the version of Lean. If one of these changes, Loial checks again
what depends on it. These things it doesn't notice:

- **What code in a file reads by itself.** A tactic, `run_cmd`, `#eval`, or a macro can read a file, the clock, or an environment
  variable. Lean tells nobody, so neither Lake nor Loial knows. If only such a thing changes, a file that depends on it stays as it is.
  `include_str` in the project's own files is noticed, also through a macro of the project, but not through a macro of a package.
- **A lakefile that reads something.** `lakefile.lean` is a program, too. Loial asks Lake again if the lakefile, the manifest, or a variable
  whose name begins with `LAKE` or `ELAN` changes, but not for another file or variable that the lakefile reads. After such a
  change, delete `.lake/build/loial/project.json`.
- **`weakLeanArgs` in a lakefile.** Lake doesn't build a file again if only these arguments change, and neither does Loial.
- **`sorry` in an `example` whose message something catches**, such as `#guard_msgs`. Nothing is left of an `example`, so only the message
  tells of it. Nothing can depend on it either. `sorry` in a theorem or a definition is always noticed. An additional axiom in an
  `example`, for example through `native_decide`, isn't noticed, and neither is an `example` that uses a theorem of a package which
  rests on `sorry` or on an axiom. Lean gives no warning there, either.
- **Code that changes the current folder**, such as `IO.Process.setCurrentDir`. Files that the same worker checks at that time can fail if they
  read a file by a relative path. Later files aren't affected.
- **`sorry` in an `example` that a macro of another file hides in a build**, if the macro also switches off `warn.sorry` and only `lean`
  can check the file, for example because of an `initialize` in an import. Where the file itself has `sorry`, `admit`, `stop`, or
  `warn.sorry`, and `lean` names none, the build says that a `sorry` may be hidden there, and `--strict` rejects that. The word can be in a
  comment. `loial check` keeps the warning on.
- **Proofs that were kept from the kernel in another way than by name.** With `--strict`, a file of the project that has the text
  `skipKernelTC` is refused, also in a comment. If a macro of a package sets this option, or if the package itself was built with it,
  Loial doesn't see that.
- **An axiom in a package that only another constructor names.** Before Lean 4.38, `#print axioms` can miss an axiom that stands only in the
  type of another constructor of the same inductive type, and for packages, Loial says what Lean has written down. No proof can hide
  this way: whatever uses the constructor with the axiom, or the recursor, is named. For packages whose private declarations the project uses
  through `import all`, `loial build` looks itself, so it can name such a type where `loial check` doesn't.
- **Copies of files behind links that lead in a circle.** A link to a folder above isn't followed. Lake follows it, and builds the same files
  again under longer and longer names, until the system refuses. If two folders have links to each other, both do that.
- **A name that a macro of another file puts together.** After a change of a proof, `loial check` reuses a proof further down only if its text
  can't notice the change. If an imported macro builds the name of the changed theorem itself, for example with `mkIdent`, and the text
  that uses the macro doesn't show that name, Loial could reuse a proof whose text no longer works. The reused proof is still one that the
  kernel has accepted for the same statement. We know this case only in theory.
- **A recursion limit before a command that a package or the project defines.** If `set_option maxRecDepth ... in` stands before such a
  command, and the command itself makes a theorem or definition, Loial can accept one step more than Lean. This doesn't concern macros.
- **Compiled files that something else has changed.** Records and compiled files are believed if they fit together. `loial build` doesn't read
  all compiled files again to compare them with their records.

If you have changed something of the kind, `loial check --fresh FILE...` runs the text of a file again. For the whole project, use a new
worktree, or delete `.lake/build`, and run `loial build --fresh`.

## Using Lake and Loial together

Both can be used in the same folder, in any order. Neither builds again what the other one has built, because Lake's records
don't say who has built a file.

**So `lake build` doesn't check what Loial has built.** That holds also in other folders if Lake's artifact cache can be
written: Lake then copies every file there that its record calls up to date, whoever has built it. Other worktrees, and a
separate final check, get Loial's files from the cache instead of compiling. Loial can't prevent that: Lake stores each file
that it accepts.

- In a folder where Loial builds, set `LAKE_ARTIFACT_CACHE=false` for Lake. `.lake/build/loial/log.jsonl` exists as soon as
  Loial has begun to build there, so a script can look for it. `loial check` writes nothing that Lake sees.
- To have Lake really compile everything, delete the project's `.lake/build`, or use a new worktree, and run
  `LAKE_ARTIFACT_CACHE=false lake build`.
- `enableArtifactCache` in a package's lakefile is stronger than this variable. If it is set to `true`, also set
  `LAKE_CACHE_DIR` to a new, empty folder.
- If Loial's files are in the cache already, the variable is enough to ignore them. Deleting the cache folder removes them.

## Recordings

By default, Loial records finished proofs, which replay fastest and take much room. `--recordings searches`
records only what searches found, such as `simp only [a, b]`.

A recording is replayed if the goal, the text of the proof, and what the text names are the same for Lean's tactics. The
kernel checks the proof again. But its text isn't run, so a replayed proof can count as checked although its text no longer
works in `lake build`. `loial build --fresh` finds that out. It can happen after changes in other files or further up in the file, such as
these:

- What a search looks up by itself has changed, such as the `simp` lemmas or the value of a definition or instance that is
  only in the goal.
- A new import brings `simp` lemmas, instances, or rules for a macro that the text uses only through another macro.
- A declaration that the text names has another attribute. Loial notices `reducible` and the like, and `elab_as_elim`.
- The text uses a macro, and something that the macro's result names has changed. Loial notices a change of the macro itself.

A replayed text also gives no warnings, so with `warningAsError`, a file can pass although `lake build` rejects it.

The output counts the replayed proofs, and `--fresh` runs all texts.

`loial check` never replays a recording, and says yes only to what Lean has accepted for this text. It takes proofs only from the last version
of the file that was accepted as a whole, by a check or by a build without replays. Such a proof is reused only if its text is the same, and
if nothing has changed that the text could notice: no option, nothing in an import except for proofs, and nothing above in the file except
for the statements and proofs of theorems that have no attribute and that nothing names. If the version of an import that the last build
used is gone, or if anything can't be compared, the text runs. The answer names the proofs that were reused.

If the last build has replayed proofs in the file, or if nobody knows whether it has, as with a file from Lake's artifact cache, the check
runs every text and says "built with replayed proofs, so checked anew". The next edits reuse what this check has accepted, with and without
the server, as long as a worker keeps the file ready (`[ready_files]` in the settings; by default, up to three minutes after the worker's
last command). After that, the next edit runs the file in full once more, unless `lake build` or `loial build --fresh` has built it. For the
same text, the answer stays in memory until Loial's process ends. A new file runs in full, too. For the imports of the file, it is enough
that the kernel has checked their proofs, also if these were replayed. With `--importers`, files that import it are checked like the file
itself.

After a replay, private helper constants of a proof, such as `foo._simp_1_1`, can be missing from the compiled file. So code that goes
through all constants can see fewer of them. `--fresh` makes the same file as Lean.

Proofs that move to a new file are replayed if their theorems keep their names.

Each checkout of a project has its own recordings. `loial build --recordings-from FOLDER` also replays those of another one,
for example in a new worktree, without changing them.

## Several worktrees

A file that one worktree has built isn't checked again in another one. `loial build` puts what it has built into a store in
`~/.cache/loial/store`, and takes a file from there if its text, everything that its imports show, the options, and the
versions of Lean and of Loial's worker are the same. The output counts these files (`from the store`, or `fromStore` with
`--json`). Each file is compared with its hash when it is taken. On a file system that can clone (APFS, or Btrfs or XFS
under Linux), the files take little room on the disk. Elsewhere, such as on ext4, they are copies: the store then takes room of its
own, up to `max_size` under `[store]`. Loial adds nothing to it when less than 10 GB are free.

`--fresh` takes nothing from the store. For builds that have to check everything themselves, such as landings, `LOIAL_STORE=write_only`
only adds files for the others, and `LOIAL_STORE=off` leaves the store alone. In a worktree that the settings of the machine
name in `write_only_worktrees`, no build takes files from the store, also not with `LOIAL_STORE=on`. Beyond `max_size`, the files
that weren't used for longest are removed. The store can be deleted at any time.

One process, the server, serves all worktrees. They share the workers for `loial check`, so that Mathlib's states and those of the
project's unchanged files are in memory once, and everything that Loial runs keeps to one number of cores and one amount of memory.
The first command that needs the server starts it and says so. It listens only on a socket in a private folder, so no other user can reach
it, and it ends after four hours without a command. If it can't start or doesn't answer, the command does the work without it and says why.
With `enabled = false` in the table `[server]` of the settings, or with `LOIAL_SERVER=off`, which counts more, each worktree has a
process of its own.

If there are more commands than cores, full builds take turns and say when they pause. With less memory, Loial keeps less for later
and checks fewer files at once, but it always finishes: a single file that needs more still runs, and the output says so. The workers
end after 30 minutes without a command. `loial stop` ends what runs for one worktree, and `loial stop --all` ends the process for all
of them. `loial check --fresh` always has a process of its own.

In CI and in containers, nothing has to be set. Without a home folder that can be written, Loial builds its worker in the folder for
temporary files. `XDG_CACHE_HOME` can name a place that is kept between runs.

## Settings of the machine

They are in `~/.config/loial/settings.toml`, or in the file that `LOIAL_SETTINGS` names. All of them are optional. `loial settings`
prints the values that count, and says which ones come from the file or from a variable. Without a file, for example:

```toml
# ~/.config/loial/settings.toml

[server]
enabled = true                           # one process for all worktrees; without it, each worktree has its own
stop_after_idle = "4h"                   # this process ends after so long without a command; default: 4h, or 10min without the server

[limits]
cores = 7                                # for all commands together, but only with the server; default: one less than the machine has
memory = "12GB"                          # for everything together, or without the server, for all builds; default: half of the machine's
usage_folder = "/home/you/.cache/loial/builds"  # where running commands record what they use, to keep to the limits together

[ready_files]
max_per_worker = 16                      # files that a worker keeps ready for a fast next edit; the memory limits count first, so it can be fewer
keep_for = "3min"                        # after a worker's last command
memory_per_worktree = "2GB"              # what its workers keep between commands, only without the server

[builds]
memory_per_build = "6GB"                 # the most that one build takes of the memory in [limits]
end_stuck_worker_after = "2min"          # after so long without any work, lean checks the worker's files

[checks]
use_compiled_files_of = []               # other checkouts whose compiled files `loial check` may read if they fit

[store]
mode = "on"                              # on, off, or write_only: put built files there, but take none
folder = "/home/you/.cache/loial/store"  # built files that worktrees share
max_size = "40GB"                        # beyond this, files that weren't used for longest are removed
write_only_worktrees = []                # worktrees that take nothing from the store, whatever the mode is

[worker]
# program = "/path/to/a/file"            # default: Loial builds one for the project's version of Lean
```

Sizes are in `MB` or `GB` (1,000,000 or 1,000,000,000 bytes), and times in `s`, `min`, or `h`. An unknown name, a wrong unit, or a
wrong type is an error with the file and the line, and nothing is checked. What runs already goes on with the earlier settings. A
correct change counts within a few seconds for the server and for its limits on running builds; each new command reads the file anew.

- **Memory without the server.** All builds that run at the same time share `memory`, and each uses up to `memory_per_build`. With less,
  a build checks fewer files at once, but never fewer than one, and it doesn't wait for other builds. The workers of a worktree keep
  up to `memory_per_worktree` between two commands. That is not part of `memory`.
- **Memory with the server.** `memory` is for everything together: builds, workers for checks, idle workers, and the server.
- **Ready files.** Each worker keeps the files that it has checked last, up to `max_per_worker`, so that the next edit of one of them is fast.
  There are at most two workers for checks with the server, and one for each worktree without it. The file that was checked last always
  stays, and the others only as far as the memory allows, at about 250 MB for each. So a larger number never needs more memory than
  the limits. After `keep_for`, a worker forgets all of them, but it stays with Mathlib. That also counts for the workers of builds.

## Settings of a project

A project can have a `loial.toml` in its folder. All of it is optional:

```toml
strict = true                                               # `sorry`, and axioms that aren't allowed, are errors for everyone
allowed_axioms = ["Project.trusted", "Project.native.*"]    # besides the three of Lean's library
lean_arguments = ["-DmaxHeartbeats=400000"]                 # for every file
jobs = 4                                                    # the number of cores for one command
```

## Number of cores

`-j N` (or `--jobs N`) limits every command that checks or builds: files that are checked side by side and proofs within
a file share N threads. Without it, `LOIAL_JOBS` counts, then `jobs` in the project's `loial.toml`, and otherwise all cores
are used. Anything but a number from 1 up is an error.

Each command prints how many cores it has used on average. A test samples the processor time of a worker during a run, and
fails if it uses more than N + 0.3 cores over any 5 seconds (`crates/loial/tests/busy_threads.rs`). For less than a second,
it can be more: Loial holds a thread back only where the next proof or part of a proof begins. `loial check` and
`loial build` have separate limits if they run at the same time, unless one server serves all worktrees (see "Several worktrees").

## A fixed version for a project

Lines for a `justfile`. Each version gets a folder of its own below `~/.cache/loial`, so working copies with different
versions don't disturb each other, and a repeated setup does nothing:

```just
export PATH := env_var('HOME') + "/.elan/bin:" + env_var('HOME') + "/.cargo/bin:" + env_var('PATH')
loial_rev := "COMMIT"
loial_dir := env_var_or_default('XDG_CACHE_HOME', env_var('HOME') + "/.cache") + "/loial/" + loial_rev
loial := loial_dir + "/bin/loial"

# Install Loial if this version isn't there yet.
setup-loial:
    @[ -x "{{loial}}" ] || command -v cargo >/dev/null || { echo "Loial needs Rust: https://rustup.rs" >&2; exit 2; }
    @[ -x "{{loial}}" ] || cargo install --quiet --locked --git https://github.com/Sharom-Labs/Loial --rev {{loial_rev}} --root "{{loial_dir}}" loial || exit 2

# Build everything, or only these files and what they import.
build *FILES: setup-loial
    "{{loial}}" build {{FILES}}

# Build what differs from a commit.
build-since REF: setup-loial
    "{{loial}}" build --since {{REF}}
```
