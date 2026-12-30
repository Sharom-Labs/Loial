# Loial

Loial is a command line build tool for Lean 4 projects that use Lake. It keeps Mathlib and other imports loaded between files, and it
replays proofs that it has already found, so that checking an edited file doesn't start from nothing each time.

Lean's kernel checks every proof, as in a standard build. Loial decides what is checked, when, and where, but never whether a proof is
right. It works on the same project as Lake, in any order, and needs no configuration.

## Install

You need [elan](https://github.com/leanprover/elan), which installs Lean. Then, with [uv](https://docs.astral.sh/uv/):

```sh
uv tool install loial
```

`pipx install loial` works, too. This installs a finished program on:

- macOS 11 or newer on Apple silicon
- Linux on x86-64 or ARM64 with glibc 2.17 or newer

On other systems, such as macOS on Intel or Alpine Linux, the same command compiles Loial. That needs
[Rust](https://rustup.rs) 1.90 or newer and a C linker. If there is no Rust, the installation downloads it for this one time. We haven't
tested Loial on these systems.

To install from the repository, which needs Rust, too:

```sh
cargo install --locked --git https://github.com/Sharom-Labs/Loial loial
```

`--rev COMMIT` installs a fixed version. [docs/usage.md][fixed version] has lines for a `justfile` with which a whole team gets the same
one.

**What it runs on:**

- Lean 4.35.0, 4.36.0, 4.37.1, and 4.38.0-rc2, and no others: Loial uses Lean's internal functions, so each version is tested on its
  own. For 4.37.1 and 4.38.0-rc2, that includes a comparison with Lean on 39 files that use Mathlib. With 4.36.0, Loial builds
  [OSR-Lean](https://github.com/Sharom-Labs/OSR-Lean), a large project that uses Mathlib. The project's `lean-toolchain` says which
  version a project uses.
- macOS on Apple silicon, where it is developed and tested.
- Linux on ARM64: tested on Ubuntu, in a virtual machine with 3 cores and 4 GB of memory, with Lean 4.36.0. All tests of version 0.1.0
  passed there except for one that needs 4 cores. An installation from nothing and a small project were also tried with 4.35.0. Building the
  worker for a new version of Lean can need more than 4 GB if other things run at the same time.
- Linux on x86-64: tested on Ubuntu, on GitHub's machines with 4 cores, with Lean 4.36.0. Four builds that share a limit of 2 cores used
  up to 2.4 there for some seconds.
- Windows isn't supported.

## First steps

Go to the folder of a Lake project. If it uses Mathlib, get its compiled files first, as for Lake:

```sh
lake exe cache get
```

In the examples, `P/Young.lean` is this file:

```lean
import Mathlib.Tactic

theorem young (a b : ℚ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]
```

**Check a file while you edit it.** This checks `P/Young.lean` and everything that it imports. (Here and below, `...` stands for
the times, which depend on the machine.)

```console
$ loial check P/Young.lean
loial: started a server for all worktrees. It ends by itself, or with `loial stop --all`
loial: asking Lake about the project
loial: starting a worker for up to 7 cores
checked P/Young.lean: 1 declaration; 0 reused, 1 anew; ...
```

The first check in the first project takes longer, because Loial compiles its worker with the project's version of Lean. After that, a server
stays in the background with Mathlib loaded, so the next check only has to look at the change. Here, the hint says `a + b` by mistake:

```console
$ loial check P/Young.lean
rejected P/Young.lean: 1 error; ...
P/Young.lean:4:2: error in young: linarith failed to find a contradiction
a b : ℚ
a✝ : a ^ 2 + b ^ 2 < 2 * a * b
⊢ False
failed
```

`loial check` without a file checks everything that differs from the last commit.

**Build the project.** `loial build` writes the same compiled files as `lake build`, in the same place:

```console
$ loial build
loial: starting a worker for up to 8 cores
finished: 3 files, 3 built, 0 up to date; ...
$ loial build
finished: 3 files, 0 built, 3 up to date; ...
```

`loial build FILE...` builds only these files and what they import. If the project has a program, `lake build` links it afterwards.

`loial --help` lists all options, `loial settings` prints the settings, and `loial stop --all` ends the server, which also ends by
itself after four hours without a command.

## What it is good at, and what not

Loial is good at:

- **Editing.** It checks an edited file again without loading its imports again, and goes on from the change.
- **Projects with many files.** It loads imports once for many files, not once for each. If only proofs in a file change, nothing that
  imports it is built again.
- **Expensive proof searches.** It records what `simp`, `grind`, `linarith`, and similar tactics have found. The kernel checks
  a recorded proof again, but the search doesn't run again.
- **Several worktrees at once.** One server keeps to one number of cores and one amount of memory for all of them, and a file that one
  worktree has built isn't checked again in another.

It isn't the right tool for:

- **A single build from nothing.** In our measurements below, that was only a little faster than with Lake, and took more memory with 4 cores.
- **Editors.** There is only the command line. Your editor goes on working with Lake as before.
- **Other versions of Lean** than those above.
- **A last, independent check.** Lake takes over the files that Loial has built, without checking them. If you want Lake to check
  everything itself, see [below](#lake-and-loial-in-one-folder).

**Measurements.** An M2 with 8 cores, Lean 4.36.0, files of a project that uses Mathlib, December 2026, commit 3640189. These are
medians, in brackets the shortest and the longest time; memory is the peak.

| | Runs of each | Lake | Loial |
|:--|--:|--:|--:|
| `build` after one changed proof | 12 | 4.34 s (4.25 to 4.39), 0.6 GB | 0.70 s (0.68 to 0.73), 1.1 GB |
| The same, with no server running | 5 | | 2.66 s (2.63 to 2.70), 0.6 GB |
| `check` after one changed proof | 12 | | 1.26 s (1.21 to 1.30), 1.3 GB |
| The first `check` after a build that replayed proofs, with a new server | 5 | | 3.14 s (3.11 to 3.60), 1.2 GB |
| 98 files from nothing, 4 cores | 4 | 55 s (53 to 60), 1.7 GB | 46 s (44 to 47), 2.6 GB |
| 98 files from nothing, 8 cores | 2 | 53 s (51 to 55), 2.8 GB | 47 s (both), 2.7 GB |

- **`check` and `build`.** For this change, `loial check` took longer than `loial build`, because it never replays a recorded proof. It runs
  the text of each proof for which the change could matter.
- **Pauses.** Here, Loial kept files ready for an hour. By default, that is 3 minutes after a worker's last command, and the next edit after
  that costs more. The setting is `keep_for`.
- **From nothing.** With 4 cores, Loial was 1.2 times as fast, with about half the processor time (118 s, and 234 s with Lake), but it took
  more memory. With 8 cores, there were only two runs of each, and the additional cores made hardly any difference for either tool.

## `sorry`, exit codes, and `--strict`

As with Lake, `sorry` doesn't fail a command, and neither does an additional axiom. But each answer names them, also if they are only
in an import, and `loial check` never calls such a file "checked":

```console
$ loial check P/Sum.lean
accepted P/Sum.lean: no errors, but P.Sum has `sorry` in sum (--strict rejects that); ...
$ loial build
P/Sum.lean: has `sorry` in sum
built, but 1 file has `sorry` or an axiom that isn't allowed (--strict rejects that): 3 files, 2 built, 1 up to date, 1 warnings; ...
$ loial build --strict
P/Sum.lean: has `sorry` in sum
built, but 1 not proved: 3 files, 0 built, 3 up to date; ...
```

**So exit code 0 alone doesn't mean that everything is proved.** With `--strict` it does: then `sorry` is an error, and so is every axiom
that the project doesn't allow. [docs/usage.md][not noticed] lists the few things that no answer can tell.
`strict = true` in a file `loial.toml` in the project's folder makes that the rule for everyone. We
recommend it for CI and for agents.

| Exit code | Meaning |
|--:|:--|
| 0 | No errors. With `--strict`, everything is proved, too. |
| 1 | Rejected by Lean. With `--strict`, also if something isn't proved. |
| 2 | Not checked: the output says why. This is never a pass. |

## For agents

A line for a project's `AGENTS.md`:

> Check Lean files with `loial check --strict FILE...`, or with `loial check --strict` for everything that differs from the last commit.
> Exit code 0 means checked and proved, 1 rejected by Lean or not proved, and 2 not checked. "Not checked" is never a pass. Without
> `--strict`, exit code 0 doesn't mean proved, because `sorry` is allowed. Use `loial check --strict --fresh` before landing.

The output is short, and `--json` prints it for programs.

## Reused proofs, and `--fresh`

`loial build` replays recorded proofs, also after something that they build on has changed. **A replayed proof is a proof of today's
statement, and the kernel has checked it. But its text wasn't run, and may no longer work in `lake build`,** for example because a `simp`
lemma that it needs is gone. The output says how many proofs were replayed. `--fresh` runs every text and finds such proofs. Use it for
the last check before a release or a merge. [docs/usage.md][recordings] says more.

`loial check` says yes only to what Lean has accepted for this text. It reuses a proof of an earlier version only if nothing has changed that
its text could notice, and it never uses recordings. If proofs of a file were replayed in the last build, the first check runs the whole
file. Its imports are different: for them, the proofs that the kernel has checked are enough, also if they were replayed.

## Lake and Loial in one folder

Neither builds again what the other one has built, because Lake's records don't say who has built a file. **So `lake build` doesn't
check what Loial has built.** That can hold in other folders, too, through Lake's artifact cache. To have Lake check everything
itself, use a new worktree, and run `LAKE_ARTIFACT_CACHE=false lake build`.
[docs/usage.md][together] has the details.

## More

- [docs/usage.md][usage]: all details on checks, builds, recordings, worktrees, settings, and limits on cores and memory
- [docs/design.md][design]: how it works and why, with measurements and open questions
- [CHANGELOG.md][changelog]: what has changed

If Loial ever says "checked" for something that Lean rejects, that is the worst kind of mistake it can make. Please open an issue.

## License

Apache 2.0. See [LICENSE][license].

<!-- Complete addresses, because PyPI shows this file, too. -->

[fixed version]: https://github.com/Sharom-Labs/Loial/blob/main/docs/usage.md#a-fixed-version-for-a-project
[not noticed]: https://github.com/Sharom-Labs/Loial/blob/main/docs/usage.md#what-loial-doesnt-notice
[recordings]: https://github.com/Sharom-Labs/Loial/blob/main/docs/usage.md#recordings
[together]: https://github.com/Sharom-Labs/Loial/blob/main/docs/usage.md#using-lake-and-loial-together
[usage]: https://github.com/Sharom-Labs/Loial/blob/main/docs/usage.md
[design]: https://github.com/Sharom-Labs/Loial/blob/main/docs/design.md
[changelog]: https://github.com/Sharom-Labs/Loial/blob/main/CHANGELOG.md
[license]: https://github.com/Sharom-Labs/Loial/blob/main/LICENSE
