# Design

This is a plan, not a description of finished software. Numbers get added once they have been measured.

## Two parts

**The driver (Rust)** decides what to do: it reads the files' imports, finds what has changed, plans the order, starts
the workers, shares out processor and memory, and keeps the cache and the recordings. It provides the `loial` command.

**The worker (Lean)** does what is only possible inside Lean: it loads imports, checks a file, writes the compiled
files, records proof searches, and returns to a clean state. It is compiled with the Lean version of the project that
is being built. It stays as small as possible, because it depends on Lean's internals.

## Loading imports once

A worker loads a set of modules, keeps that state, and starts every file from it. Lean's environment is immutable, so
going back to it is cheap. Global mutable state is the exception and needs care.

A file may only use what it imports. If a worker has loaded more than that, a proof could pass by accident, or fail
because an additional `simp` lemma leads it elsewhere. Two ways to deal with this:

1. **Same imports only.** Group files whose imports load the same modules. Always right, but it helps only where files
   share their imports.
2. **Shared superset.** Load what many files need, check a file against it, and then verify that everything it used,
   including instances, `simp` lemmas, notation, and tactics, comes from its own imports. If not, check the file again
   the standard way.

Lean has an experimental option to save the state after loading imports and to reuse it in later processes
(`--incr-header-save` and `--incr-load`). It is a third way and the first one to measure.

Files that import each other can't be checked against one fixed state. The driver plans rounds: check what doesn't
depend on unfinished files, then load the results for the next round.

## Recorded proof searches

A recording says which facts a search used, or which steps it found. Recordings are kept beside the sources, not in
them, so that proofs stay short and readable. A recording is only a hint: if replaying it fails, the original search
runs, and its result replaces the recording. A wrong recording can cost time, but it can't make a false proof pass.

## Imports

From the names, instances, and tactics that a file used, Loial finds the modules that it needs, and adds or removes
import lines. A use that doesn't show in the source text is known only after the file has been checked once.

## Trust

- The kernel checks every proof, also with recordings.
- A standard build must accept the compiled files. A comparison mode builds a project both ways and reports every
  difference.
- When Loial isn't sure, it falls back to the standard way for that file.

## Order of work

1. **Measure** on about 50 files of a real library: the standard build, saved import states, and a long-running
   worker, each with and without recorded searches.
2. **Check files** in long-running workers, for quick feedback while editing.
3. **Full builds** that write compiled files equal to those of a standard build.
4. **Recordings**, on by default.
5. **Imports**, found and written automatically.

## Open questions

- Can a file that was checked against a superset be written with only its own imports, and equal the standard result?
- Which global state do tactics and attributes keep between files, and how is it reset?
- How are recordings matched to their place in a proof after the file has been edited?
- How much memory does each worker need, and how much of it is shared between workers?
