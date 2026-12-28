# Loial

A build tool for large Lean 4 projects.

**Loial is a command line tool, made for AI agents first.** It doesn't support editors or language servers. If you want
that, use Lake, which works on the same project.

**Status: early. `loial check` and `loial build` work, and are being tested on a large library.**

Lean's standard build starts a new process for every file, and each process loads the file's imports again. In a
project with thousands of files, that adds up to hours of processor time. Proof searches such as `simp` are also
repeated whenever a file is rechecked, although their result is known from the last time.

Loial's goals:

- **Load imports once.** A few long-running Lean processes check many files each. Every file starts from a state that
  has exactly its imports.
- **Recheck only what sees a change.** If only proofs in a file change, nothing that imports it is checked again.
- **Don't repeat a proof search.** Record what `simp`, `grind`, `linarith`, `aesop`, and similar tactics found, and
  replay it. If a recording no longer works, search again and record the new result. On by default.
- **Manage imports.** Find the imports that a file needs, write them into the file, and take the build order from them.
- **Stay compatible.** Write the same compiled files as Lean's standard build, so that both can be used on one project.

Lean's kernel checks every proof, as in a standard build. Loial decides what is checked, when, and where, but never
whether a proof is right.

## Installation

You need [Rust](https://rustup.rs), and the Lean project's own [elan](https://github.com/leanprover/elan). One command installs
a fixed version of Loial:

```sh
cargo install --locked --git https://github.com/Sharom-Labs/Loial --rev COMMIT loial
```

The worker has to be compiled with the project's version of Lean. Loial does that by itself the first time that a project
needs it, and keeps the result in `~/.cache/loial` for all projects and working copies. For now, that is Lean 4.35.0 and
4.36.0 only.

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

## Building

`loial build` works in every folder of a Lake project, and needs no configuration of its own. It asks Lake about the project,
and writes compiled files where Lake expects them, so `lake build` goes on from there. Downloaded packages have to be there
already: `lake exe cache get` gets Mathlib.

- `loial build FILE...` or `loial build --since COMMIT` builds only these files and what they import. The process stays for
  ten minutes, so the next request needn't load anything again. `loial stop` ends it.
- A file with an error stops only what depends on it. The next run goes on with what isn't finished.
- Exit code 0 means finished, 1 rejected by Lean or resting on `sorry` or an additional axiom, and 2 not checked.
- `--fresh` replays no recorded proofs.
- `incompleteUses` in the output of `--json` lists files that were built from recordings of an earlier version, which didn't note
  all modules that a proof uses. Their proofs are checked, but `lake shake` and other tools for import lists can call a
  needed import superfluous there. `loial build --fresh FILE...` corrects that. Files that are named in the command are listed also
  if they are finished.

### Using Lake and Loial together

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

Versions up to d6ed52d could write a wrong list of namespaces into compiled files. Lake doesn't notice, because its key
doesn't say who has built a file. Newer versions of Loial know from their notes in `.lake/build/loial/files.json` which files
these are, and build them again. If you want to use Lake alone, or if that file is gone, delete the project's `.lake/build`.

## For agents

A line for a project's `AGENTS.md`:

> Check Lean files with `loial check FILE...`, or with `loial check` for everything that differs from the last commit.
> Exit code 0 means checked, 1 rejected by Lean, and 2 not checked. "Not checked" is never a pass.
> Use `loial check --fresh` before landing.

An answer covers the file and everything that it imports. Files that import it are counted if they see a change, and
`--importers` checks them. If the answer says that proofs were taken from an earlier version, the kernel has checked them
for today's statements, but their text wasn't run. If the kernel has accepted a proof in an earlier check and nothing that it
could notice has changed since, it isn't asked again, and the answer counts such proofs separately. `--fresh` runs all texts, and
the kernel checks everything. So does `loial build`, except that it replays recordings.

`sorry` is always rejected, and so are additional axioms, wherever they are among the imports. A project can allow axioms in
its `loial.toml`: `allowed_axioms = ["Project.trusted", "Project.native.*"]`.

## Recordings

By default, Loial records finished proofs, which replay fastest and take much room. `--recordings searches`, or
`"recordings": "searches"` in the configuration, records only what searches found, such as `simp only [a, b]`.

A recording is replayed if the goal, the text of the proof, and what the text names are the same for Lean's tactics. The
kernel checks the proof again. But its text isn't run, so a replayed proof can count as checked although its text no longer
works, after one of these changes:

- What a search looks up by itself has changed, such as the `simp` lemmas or the value of a definition or instance that is
  only in the goal.
- A new import brings `simp` lemmas, instances, or rules for a macro that the text uses only through another macro.
- A declaration that the text names has another attribute. Loial notices `reducible` and the like, and `elab_as_elim`.
- The text uses a macro, and something that the macro's result names has changed. Loial notices a change of the macro itself.

The output counts the replayed proofs, and `--fresh` runs all texts. `loial check` reuses proofs of earlier versions and of
builds, with the same limits, and names them.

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

A project can have a `loial.toml` in its folder, with `allowed_axioms`, `lean_arguments` for every file (such as
`["-DmaxHeartbeats=400000"]`), and `jobs`, the number of cores for one command.

## Number of cores

`-j N` (or `--jobs N`) limits every command that checks or builds: files that are checked side by side and proofs within
a file share N threads. Without it, `LOIAL_JOBS` counts, then `jobs` in the project's `loial.toml`, and otherwise all cores
are used. Anything but a number from 1 up is an error.

Each command prints how many cores it has used on average. A test samples the processor time of a worker during a run, and
fails if it uses more than N + 0.3 cores over any 5 seconds (`crates/loial/tests/busy_threads.rs`). For less than a second,
it can be more: Loial holds a thread back only where the next proof or part of a proof begins. `loial check` and
`loial build` have separate limits if they run at the same time, unless one process serves all worktrees (see above).

The design, with its open questions, is in [docs/design.md](docs/design.md).

## License

Apache 2.0. See [LICENSE](LICENSE).
