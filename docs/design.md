# Design

This is a plan, not a description of finished software. What exists, with tests, is the Rust side of the experiment
below: the commands `plan`, `limits`, `experiment`, `report`, and `show`, the format of the recordings, and the crate
`loial-decide`. The Lean worker in `worker/` is written but **has never been compiled or run**.

Statements about Lean and Lake come from the sources of v4.36.0; paths are relative to `src/lean` of the toolchain,
with Lake below `lake/`. Numbers about "our library" are from a library of about 3,600 files that builds on Mathlib
and uses the module system.

## Parts

**The driver (Rust, `crates/loial`)** decides what to do: it reads the imports, finds what has changed, plans the
order, starts the workers, shares out processor and memory, and keeps the cache and the recordings. It provides the
`loial` command.

**The decisions (Rust, `crates/loial-decide`)** are pure functions in a crate of their own: what has to be rechecked,
what may start, and in which order. The crate has no dependencies, and no access to files, processes, clocks, or
threads (`no_std`, no unsafe code).

**The worker (Lean, `worker/`)** does what is only possible inside Lean: it makes the state after a file's imports,
checks the file, writes the compiled files, and records and replays proofs. It is compiled with the Lean version of
the project. It stays as small as possible, because it depends on private parts of Lean (`import all
Lean.Environment`, as Lean's own `LeanIR.lean` does).

They exchange one JSON object per line. Everything that a check needs is in the request, so a worker can be stopped
and replaced at any time.

## What loading costs

Lean loads a file's imports in three steps (`Lean/Environment.lean`): it reads the modules and decides what is visible
of each (`importModulesCore`, line 2472), builds tables of all constants (`finalizeImport`, line 2672), and lets every
extension compute its state from all entries (`finalizePersistentExtensions`, line 2338), which also runs the
modules' initializers.

In the profiles of 2,270 files of our library, `import` takes 17.7% of the time that is counted, at the median 1.46 s
per file. "Interpretation" takes 22.9%. It isn't our own tactics: the library has almost none. Files with next to
nothing in them also show about 0.5 s of it, which points to initializers and extensions of Mathlib that run while
loading, because Mathlib's code isn't compiled to machine code. So loading costs about 2 s per file, and compiled
Mathlib tactics are worth an experiment of their own.

## The state for a file

### Is it necessary to go back?

Environments are immutable. Nothing has to be undone: a worker keeps a state and starts any number of files from it.
The question is which state a file may start from. It must contain what the file imports, and nothing else that could
matter.

**Continuing where another file has ended is not the same as importing it.** After checking A, the environment differs
from one that has imported A:

| | After checking A | After importing A |
|---|---|---|
| Constants | in the second stage of the table (`Data/SMap.lean:20`) | in the first stage, with a module number |
| Proofs, unexposed definitions, private names | visible | not visible (`AddDecl.lean:121`) |
| Attributes on A's declarations | can still be set | error (`Attributes.lean:211`) |
| Extension entries | in the state of the current module | in `importedEntries`, by module number |
| `initialize` and new attributes | not active | active |
| Output | B's compiled file would contain A's constants (`mkModuleData`, `Environment.lean:2201`) | only B's own |

The view would be wider than after an import, so B could pass by accident. That is ruled out, also for quick checks.

**But a state can be extended by a compiled file.** After A is checked and written, the worker reads A's compiled file
and adds it to a kept state, exactly as an import would: its public constants go into the first stage under a new
module number, and its entries into `importedEntries`. An extension's state has to be computed again only if A has
entries for it, and scoped extensions (`simp` lemmas, instances, notation) can continue from where they were
(`ScopedEnvExtension.lean`, `addImportedFn`). Modules with initializers take the usual way. Nothing of A is visible that
an import wouldn't show, and files are written as always.

So the worker keeps a tree of states: base imports; base and A; base, A, and B. After an edit of A it goes on from the
state before A. A file that needs results of two workers isn't a special case: the results are files, and any worker
can add them.

### Module order

Lean numbers modules in the order in which it first meets them, and extensions process entries in that order. For
`simp` lemmas and instances of equal priority, the order can decide which one is tried first. A state that was
extended has the added modules last. If that isn't their place in Lean's order, the result can differ from a standard
build, although every proof is right. The worker reports for each file whether the order is Lean's.

For our 3,617 files, with modules added to the best state that has nothing the file doesn't import:

| | Modules to add, median | 90th percentile |
|---|--:|--:|
| from nothing | 4,959 | |
| all states kept | 4 | 22 |
| the last 256 states kept | 5 | 55 |
| the last 64 states kept | 7 | 76 |
| the last 16 states kept | 34 | 834 |
| all states kept, and Lean's order | 601 | 902 |

Lean's order costs so much because import lines are sorted by name, which often puts a project's own modules before
the library's. Loial will manage import lines, and can write the shared base first. That would bring the two rows
closer together. How close hasn't been counted.

Each extended state copies three hash tables, because they aren't persistent (`Environment.lean:243`), and one array
per extension. This, and the memory of 64 states, is what the experiment has to measure. If it is too much, building
the tables from modules that are already in memory (`exact-imports` below) still saves the reading.

### Other ways

- **Same import lines only.** Always exact, but of 3,617 files 2,471 share their import lines with no other file in
  the same round.
- **Shared superset.** Load what many files need. With at most 50 additional modules per file, 314 loads are enough
  for our library instead of 2,613; with 200, 106. But the result can't be shown to equal a standard one (see "What a
  file used"). It remains for quick feedback, if extending states turns out to be slow.
- **Lean's saved states** (`--incr-header-save`, `--incr-load`). Lean writes the state after the imports to a file and
  maps it, with all compiled imports, in later processes (`IncrSnapshot` in `Lean/Elab/Frontend.lean`). It is used only
  if the header is identical, with positions and spaces (`Language/Lean.lean`, `parseHeader`); otherwise Lean silently
  imports as usual. It still needs a process per file, maps every module, and runs all initializers again. Options and
  libraries of the new file are ignored in favor of the saved ones.

### What stays behind in a process

- Initializers run once per module and process (`Compiler/InitAttr.lean:48`). What they register (extensions,
  attributes, options, linters, parser aliases) stays registered. A process that has loaded more modules writes
  extensions in another order (`computeExtEntries`, `Environment.lean:2180`), so compiled files can differ in bytes
  with equal content.
- Facts that Lean derives on demand, such as `foo.eq_1`, are kept in a reference inside the environment
  (`realizeMapRef`, `Environment.lean:542`) that all files from one state would share. The worker gives every file a
  new one.
- Caches for `exact?`, `rw?`, and similar searches in Lean and Mathlib depend on the first environment that filled
  them. Files that use these need a fresh process. They don't belong into a finished library anyway.
- Modules that were read can't be unloaded. After recompiling A many times, a worker has to be replaced.

## What a file used

Lean already computes this for `lake shake`: the constants in finished declarations, and the modules that elaboration
has recorded in addition (`Lean/ExtraModUses.lean`), such as those of `simp` lemmas, `simprocs`, notation, macros,
coercions, and attributes. The worker adds options, which Lean doesn't record, from the info trees.

| | Visible afterward | Needs tracking | Can't be seen |
|---|---|---|---|
| Constants, instances in terms | in the terms | | |
| `simp` lemmas, `simprocs` | in the terms, or recorded by Lean | | tried without success |
| Notation, macros, tactics, attributes | recorded by Lean | | |
| Options | in the info tree | | |
| Definitions unfolded on the way | | counted by Lean with `diagnostics` (`Meta/Basic.lean:896`) | |
| Instances tried | | successful ones counted (`Meta/Basic.lean:917`) | failed searches |
| Unification hints | | not recorded | |
| Name lookup | the name that was found | | names that were not there |
| Branches of `first` and `try` | | | recorded uses are undone with the branch |

"The file refers only to what it imports" can therefore be decided. "A standard build would give the same" can't. An
additional lemma that ends up in the proof is found. One that made `simp` fail, so that `first` took its other branch,
is not. This is the reason for states with exact imports.

## Rechecking only what uses a change

Lake rebuilds a module if the hash of any module that it can see has changed (`lake/Lake/Build/Module.lean:342`). Proofs
aren't in that hash, but every public statement is, so a new lemma rebuilds all importers. Loial compares
declarations.

**After checking a file, the driver compares its facts with those of the last build** and reports the changed ones.
A fact is anything that another file can depend on:

| Change in a file | Who is rechecked |
|---|---|
| A proof, a comment, a doc string, a moved line | nobody else |
| A theorem's statement or its axioms | files that use the theorem |
| The body of a visible definition | files that use it, directly or through other definitions and statements |
| Reducibility or another attribute that belongs to one declaration | files that use the declaration |
| A new or removed name | files in whose text its last part occurs, since the name could mean something else there |
| A new namespace | files that open or write a namespace of this name |
| Instance, `simp` or `grind` lemma, class, coercion, default instance, unification hint | all importers |
| Notation, macro, syntax, tactic, option, initializer | all importers |
| A changed extension that Loial doesn't know | all importers |
| An import line | all files that see other modules because of it |

Local and private commands affect only their own file. **In case of doubt, the file is rechecked.** Files that search
the whole environment (`exact?` and similar) are rechecked after every change.

Definitions need the closure, because a proof can unfold `f` and then `g` without naming `g`. Theorems don't: their
proofs aren't visible to importers.

Known gaps are tactics that build names while running and test whether they exist. A clean build finds what was
missed: Loial has a mode that rebuilds everything, compares the declarations, and reports every file that should have
been rechecked. Releases always use it.

**An unchanged importer's compiled file stays valid.** It has the names of its imports but no hashes or module numbers
of them (`ModuleData`, `Environment.lean:109`). Lake would still rebuild it, because the hash of the inputs is in the
`.trace` file beside it (`lake/Lake/Build/Common.lean:57` and `213`). Loial could write that hash itself, but this
would tell Lake something that wasn't checked in Lake's sense. So Loial keeps its own records, and a standard build
comes only before a release.

### An estimate from history

For the last 100 different commits of our library, from the text of the declarations at each commit and from the names
in `.ilean` files. "Modules" are summed over the commits.

| | Main branch | Rebuild branch |
|---|--:|--:|
| Files changed in the commit | 2,042 | 1,250 |
| Rebuilt by Lake | 7,640 | 10,880 |
| Loial, all importers after a changed import line | 5,424 | 10,157 |
| Loial, import lines judged by use, too | 4,486 | 8,508 |
| Only files that name a changed declaration | 2,297 | 4,180 |

The third and fourth rows follow the table above, and take any file as a user that contains the last part of a name.
The last row ignores uses that don't show in the text, so it is a lower limit and not a promise. Of the rebuilds that
aren't the changed files themselves, the rules save 40% to 56% on the main branch, but only 8% to 25% on the rebuild
branch, where a few changes to basic definitions reach nearly everything. The gain depends on how the library is
organized, and on small files.

## Within a file

Lean keeps the results of all commands before an edit, but none after it: a command whose position has moved counts as
changed (`Language/Lean.lean:604`). The simplest way to avoid most of the work after the edit is the recording of
finished proofs (next section). The file is checked from the kept state again; statements and definitions are
elaborated; each proof whose goal and text are unchanged is replayed. This needs no rules about `open`, `variable`,
`notation`, or options: if one of them changes the meaning of a statement, the goal's fingerprint changes, and the
search runs again. If the statement of a used declaration has changed, the replayed proof doesn't pass the kernel, and
the search has to run again. In its first version, the worker learns this only at the end, and the whole file is
checked again without recordings. Checking each replayed proof by itself would avoid that, but costs a second check by
the kernel. The experiment has to show whether it is worth it.

Keeping the results themselves would save the statements, too. `replayConsts` (`Environment.lean:2907`) can add
finished constants to another environment. It would be allowed for a declaration only if

- its text is the same, and it is a plain theorem or definition,
- the scope is the same (namespace, open namespaces, variables, universes, options: `Elab/Command/Scope.lean`),
- no command between the edit and the declaration that affects others has changed, been added, or been removed,
- it uses nothing that has changed, by the rules above, and
- line numbers in declaration ranges, `.ilean` data, and messages are corrected.

Otherwise everything after the edit is checked again. This comes only if measurements show that statements are the
larger part.

## Recorded proofs

### What is recorded

| | A replacement tactic | The finished proof |
|---|---|---|
| Source | `simp?`, `grind?`, `linarith?`, `aesop?` | every tactic, also `ring`, `norm_num`, `nlinarith`, `field_simp`, `omega` |
| Works if goals remain | yes | no |
| Replay | runs a smaller search | no search, only the kernel's check |
| After other lemmas or definitions changed | often still works | fails if a used statement changed |
| Depends on open namespaces and local names | yes, it is text that is parsed again | no |
| Size | small: for explicit `simp only` lists in our library 51 bytes at the median, 1,422 at most | not measured, much larger |

**Finished proofs are the default for blocks that prove a proposition completely.** They need one mechanism for all
tactics. Replacement tactics are the second kind, for calls that leave goals open. The worker so far has only the first
kind.

The worker takes the place of Lean's elaborator for tactic blocks (an additional built-in entry for `tacticSeq`, which
Lean asks first and which isn't written to compiled files). For the outermost block of a proof, it computes the
fingerprints, replays a matching recording, or lets Lean run the block and records the result. It doesn't record goals
with metavariables or `let` variables, goals that aren't propositions, and blocks that add definitions.

Lean has parts of this. `bv_decide` can keep a certificate in a file (`Elab/Tactic/BVDecide.lean`), and Mathlib's `says`
writes a replacement into the source. A theorem's finished proof is also in the previous `.olean.private`, but only as
a whole, and only for that Lean version.

A replayed block has no info trees and gives no warnings from inside, so `.ilean` data and linter messages are
incomplete. Builds that need them, such as releases, run without replay.

### Matching

A recording matches by the goal and by the tactic's text, never by line. If several match, they are tried in their
order in the file.

- **The goal** is closed first: `∀` over everything in the context, then the target. Free variables become bound ones,
  so their internal numbers and names don't matter. The fingerprint covers the structure, the constants' names, and
  the literals. It ignores names of bound variables and notes in the term. Constants whose names Lean has made up
  (`match_1`, `_proof_3`) count by their content, because their numbers change.
- **The tactic** counts by its words and symbols, without spaces and comments.
- Replacement tactics will also need the names of hypotheses in the fingerprint, because their text refers to them.

Both are 128 bits, from two hashes with different seeds. Lean's own hash of a term has 32 bits and contains the
numbers of free variables, so it can't be used.

### The rule for failures

If a recording doesn't replay, for whatever reason, Loial searches again and records the new result. That is the whole
rule. Loial doesn't try to repair recordings after a fact was renamed. Updating the source to a new library version is
a separate matter, for which Mathlib has deprecated aliases and scripts.

A recording can't make a false proof pass, because the kernel checks it. It can hide that a search no longer succeeds,
for example after a `simp` lemma was removed. The theorem is still proved, but its text no longer proves it. A build
without recordings finds this, and is part of every release.

### Files

- One file per Lean file, in the hidden folder `.loial/`, which mirrors the source tree. It isn't in version control.
  It is a build product that can ship with a release, and is made again by searching if it is missing.
- CBOR, not compressed. A release packs all files together and compresses the archive with zstd.
- The first value says how to read the rest: format version, Lean version, and compression, so that finished proofs can
  be compressed (lz4, for example) if their size requires it.
- An entry has the declaration's name, the fingerprints of the goal, of the tactic, and of the goals that remained, the
  kind, the recording, and the time that the search took. The remaining goals are needed for replacements: `simp only`
  can succeed and leave another goal than `simp` did, since it doesn't use the default `simprocs`
  (`Elab/Tactic/Simp.lean`), and the proof would break later.
- A replay should happen only where it saves time. The recorded time alone doesn't say that, and elapsed time depends
  on the machine's load, so the experiment measures replays, too.
- Only the driver reads and writes these files. The worker gets and returns text. `loial show FILE` prints a file.

## Order of work in a build

**Cost of a file.** The driver remembers processor time, elapsed time, cores used, and memory of the last check. For a
new file it scales the cost of similar files (same folder) by size, using the middle one. That is a weak guess: tested
on 2,152 files with a known cost, half of the guesses were within a factor of two, and 10% were more than six times too
high. It is good enough to start, and the real cost replaces it after the first check.

**Two levels at once.** Lake starts jobs without knowing how many cores each Lean process will use. Loial gives every
file a number of cores and an amount of memory, starts it only if both are free, and tells Lean its number of threads.
Among the files that could start, the one with the longest chain of work behind it goes first; smaller ones fill the
gaps.

**What limits a build.** No order can beat the longest chain, or all work divided by all cores. `loial limits` prints
both, the planned time, and the files of the longest chain with the time that splitting each of them in two would save.
On the graph of our library, with one core per file, costs from profiles, and 1,447 of 3,617 costs guessed, the plan
for 8 cores takes 6,779 s and the lower limit is 6,751 s. The longest chain has 1,253 s, so with 8 cores the amount of
work is the limit, not the order. These are calculated times, not measured ones.

For a clean build, a worker simply goes on along the order and adds each result to its state. The kept states are for
edits.

## Trust

- The kernel checks every proof, also with recordings.
- A standard build must accept the project. A comparison mode builds it both ways and reports every difference.
- When Loial isn't sure, it falls back to the standard way for that file.

Two sentences about `loial-decide` are meant to be proved later, by translating the crate to Lean (with Aeneas, for
example):

1. If anything that a file used has changed, the file is rechecked.
2. Nothing starts before what it needs is done.

Today, tests check both on thousands of random projects. The code avoids what such a tool translates badly: trait
objects, closures, iterator chains in the core functions, and interior mutability. Whether Aeneas accepts it hasn't
been tried.

**Such a proof assumes that the list of what a file used is complete.** That list comes from Lean, and the section above
names gaps in it. It also assumes that the driver reports changes correctly and does what the crate decides. No proof
about the crate replaces the comparison with a clean build.

## Compiled files

The worker writes a file with Lean's own `writeModule`, from a state that names the file's own imports. With exact
imports in Lean's order, equal content is expected. Equal bytes are not certain: extensions are written in the order in
which the process has registered them, and Lean avoids names that exist already when it makes up new ones. A file from
a shared superset has a further problem: facts such as `foo.eq_1` may exist in a module that the file doesn't import,
and then aren't made again. The experiment compares bytes first, and looks for the cause of every difference.

## The experiment

54 files of our library, chosen by a fixed rule: in each chapter, files at even steps of the sorted costs, two files of
statements and three to five of proofs; four shared files; and two of the most expensive below 90 s. Their profiles add
up to 475 s.

`loial experiment CONFIGURATION RUN METHOD [record | replay]` checks them in one way, one after the other:

| Method | What it shows |
|---|---|
| `standard` | one `lean` process per file, as Lake starts it |
| `saved-header` | Lean's saved states |
| `worker-per-file` | what the worker itself costs, and what recordings save without sharing |
| `same-imports` | a worker for files with the same import lines |
| `shared-superset` | one state for many files, with a check of what each file used |
| `exact-imports` | a new state for each file, from modules in memory |
| `kept-states` | kept states that are extended |

The last four also run with `record` and `replay`. The standard way runs twice, to see how much results differ by
themselves, and once more with Mathlib's tactics compiled.

Processor time counts first, because elapsed time depends on what else the machine does. Then come elapsed time and
the largest memory. Everything counts: starting a worker, loading, failed checks, and the standard check after them.
`loial report` compares all compiled files, the `.ilean` data, the C code, and the messages byte by byte with the
standard run.

What decides:

- `kept-states` against `exact-imports`: if extending a state isn't clearly cheaper, it isn't worth its code.
- Files with Lean's module order against files with another one: do results differ in practice?
- Replay against search per file, and the size of recordings.

## Next steps

1. Compile the worker, run the experiment, and choose.
2. Quick checks while editing, with kept states and recordings.
3. Rechecks by declaration.
4. Full builds with the planned order, and the comparison mode.
5. Imports, found and written automatically.

## Open questions

- What do a kept state and its extension cost in time and memory?
- How large are finished proofs as text, and how long does reading them take?
- How often does a module order other than Lean's change a result?
- Do all of Mathlib's extensions compute the same state when they are extended?
