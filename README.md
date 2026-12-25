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
needs it, and keeps the result in `~/.cache/loial` for all projects and working copies. For now, that is Lean 4.36.0 only.

For a `justfile`:

```just
loial_rev := "COMMIT"

setup-loial:
    @command -v cargo >/dev/null || { echo "Loial needs Rust: https://rustup.rs"; exit 2; }
    cargo install --locked --git https://github.com/Sharom-Labs/Loial --rev {{loial_rev}} loial

build *FILES:
    loial build {{FILES}}
```

## Building

`loial build` works in every folder of a Lake project, and needs no configuration of its own. It asks Lake about the project,
and writes compiled files where Lake expects them, so `lake build` goes on from there. Downloaded packages have to be there
already: `lake exe cache get` gets Mathlib.

- `loial build FILE...` or `loial build --since COMMIT` builds only these files and what they import.
- A file with an error stops only what depends on it. The next run goes on with what isn't finished.
- Exit code 0 means finished, 1 rejected by Lean or resting on `sorry` or an additional axiom, and 2 not checked.
- `--fresh` replays no recorded proofs.

## For agents

A line for a project's `AGENTS.md`:

> Check Lean files with `loial check FILE...`, or with `loial check` for everything that differs from the last commit.
> Exit code 0 means checked, 1 rejected by Lean, and 2 not checked. "Not checked" is never a pass.
> Use `loial check --fresh` before landing.

An answer covers the file and everything that it imports. Files that import it are counted if they see a change, and
`--importers` checks them. If the answer says that proofs were taken from an earlier version, the kernel has checked them
for today's statements, but their text wasn't run. `--fresh` runs it.

`sorry` is always rejected, and so are additional axioms, wherever they are among the imports. A project can allow axioms in
its `loial.json`: `{"axioms": ["Project.trusted", "Project.native.*"]}`.

## Recordings

By default, Loial records finished proofs, which replay fastest and take much room. `--recordings searches`, or
`"recordings": "searches"` in the configuration, records only what searches found, such as `simp only [a, b]`.

## Number of cores

`-j N` (or `--jobs N`) limits every command that checks or builds: files that are checked side by side and proofs within
a file share N threads. Without it, `LOIAL_JOBS` counts, then `"jobs"` in the configuration, and otherwise all cores
are used. Anything but a number from 1 up is an error.

A test counts the threads of a worker that are running, many times during a run, and compares them with N
(`crates/loial/tests/busy_threads.rs`). A few samples are above N: if a proof waits for another one, Lean starts a further
thread, and both can run for a moment.

The design, with its open questions, is in [docs/design.md](docs/design.md).

## License

Apache 2.0. See [LICENSE](LICENSE).
