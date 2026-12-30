# Design

Loial is a command line tool, made for AI agents first. It doesn't support editors or language servers; Lake does.

What exists: `loial check` for files that are being edited, `loial build` for files and whole projects, recorded proofs, a store of
built files, and one server for all worktrees. [usage.md](usage.md) says how to use them. This page says why they are made as they
are. Sections that begin with "Idea", and those at the end, are plans.

Statements about Lean and Lake come from the sources of v4.36.0, unless another version is named; paths are relative to `src/lean` of the toolchain,
with Lake below `lake/`. Numbers about "our library" are from a library of about 3,600 files that builds on Mathlib
and uses the module system.

## What has to be the same

The question is "Did we prove what we wanted to prove?" So a result counts as equal to one of Lean's standard build if

- every declaration has the same statement, and every definition the same value, after elaboration,
- every declaration rests on the same axioms, and
- the kernel accepts it.

Steps of a proof search, the finished proofs, the order of modules, and the bytes of compiled files may differ.

**Loial never calls something checked that Lean would reject.** There is one kind of exception, and Loial says when it applies:
a recorded proof that `loial build` replays is checked by the kernel for today's statement, but whether its text would still
work today isn't tested. The answer counts these proofs. `--fresh` runs without that. If the goal or something that the text names has
changed for a tactic, the text runs. What a search looks up by itself, such as the list of `simp` lemmas, can change
without that, and so can another attribute of a declaration that the text names, apart from `reducible` and the like and
`elab_as_elim`, or something that the text names only through a macro. `loial check` replays
nothing, and reuses proofs of the last version by a stricter rule (see "Recorded proofs").
`crates/loial/tests/cases` has all ways we know in which Loial once accepted what Lean rejects, or understood it in
another way. A test compares both on each of them.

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

**But a state can be extended by a compiled file.** The worker reads A's compiled file and adds it to a kept state, as an
import would: its public constants go into the first stage under a new module number, and its entries into
`importedEntries`. An extension's state is computed again only if A has entries for it, and scoped extensions (`simp`
lemmas, instances, notation) continue from where they were (`ScopedEnvExtension.lean`, `addImportedFn`). Nothing of A is
visible that an import wouldn't show. The exported data of a file that was just checked can be used in the same way
from memory, so checked files can pile up without showing what they hide.

**Modules that are already there can become more visible.** Files see the same module differently: publicly or not, with
its data or only its code, while elaborating or only at run time. A state can gain visibility in place. It can't lose
any, so a file starts only from a state that shows at most what it imports.

**Initializers** are the subject of a section below.

**A state never shows more than the file imports.** We tried states that show a little more, with a check afterward of
what the file had used. For two of 23 files, a search found something in a module that the file doesn't import. Its
result would have been a right proof, but not one that Lean finds with these imports, and the file had to be checked
twice. Exact states cost about 0.1 s at the median, and rule this out.

**Where to start.** For many files, the worker first looks at what all of them import, and at what at least half of them
import, and builds these two states. For one file that is being edited, its own state is enough.

### Module order

Lean numbers modules in the order in which it first meets them, and extensions process entries in that order. The order
matters, and not only for searches: the last macro, elaborator, or instance of the same priority wins, so a statement can
mean something else. A state that was extended has the added modules last, which can be the wrong place.

So the worker knows the place that each module has in the file's own order. An extension's state is computed again in that
order if both an added module and a kept one after it have entries, or if the kept ones with entries come in another
order. Otherwise the state continues from where it was. The numbers of the modules stay as they are. Four extensions
use the place of entries as the module's number (initializers, `indirectModUseExt`, up to 4.37 `exportedAxiomsExt`, and
`namespacesExt`), and get their entries by number.

**What depends on how a module is imported.** A kept state can be used for a file that sees more of a module, for example
because its import is public there. We went through all 341 extensions that Lean and the packages of our library register,
and looked for functions that use the list of modules or their visibility:

- *Import functions:* only the one for namespaces does. It notes for each namespace whether a public import has it. All
  others only go through entries, by their order or by the module's number. Which entries there are depends on whether a
  file sees a module's data, and then the state gets them.
- *Export functions:* those of tag, parametric, and enumeration attributes, of `exportedAxiomsExt`, and of the four tables for
  equations and `casesOn` leave out what isn't in the public set of constants, or has no public body. That set is extended
  when an import becomes public. Scoped extensions, such as `simp`, leave out private names, whatever the imports are.
- *Everything else* that asks for a module's visibility does so by its number in the list of modules, and that list has the
  file's own view: the compiler's checks, `import all`, and `extraModUses`.

Another package could have an extension of its own that does more.

**A mistake that this list had.** Up to commit d6ed52d, the namespaces were missing in it. Their import function pairs
modules with entries by position, but it got the entries in the file's order and the modules in the state's. And when only
an import had become public, it wasn't called at all. So some compiled files had a namespace too few or too many. The
kernel had checked all proofs, but an `open` in a later file could have missed a namespace. Lake said that everything is up
to date, because it only compares keys. We found it when we compared the compiled files of 1,665 modules with Lake's: 163
had another public part. Two tests now compare every byte with Lake's files:
`namespaces_of_private_imports_are_registered_again`, and `each_way_to_import_gives_the_files_of_lake`, which imports the
same module in every way and in both orders. Files of these versions don't count as finished, see `crates/loial/src/notes.rs`.

**Checkpoints.** Files agree on the order of modules for a long way, and most differ only near the end. Scoped extensions
(`simp`, instances, parsers, and most others with many entries) go through their entries one by one, and their states are
persistent data. So the worker keeps the state after every 64 modules with entries, and at the end, under a fingerprint
of exactly these modules in this order. A computation continues from the last checkpoint that has seen the same. The
fingerprint also includes `import all`, which shows other entries, and what has been initialized. Per extension, the
worker keeps at most 200 checkpoints and drops the older half when there are more. With 32, the savings were gone.

For our 3,617 files, with modules added to the best state that has nothing the file doesn't import:

| | Modules to add, median | 90th percentile |
|---|--:|--:|
| from nothing | 4,959 | |
| all states kept | 4 | 22 |
| the last 64 states kept | 7 | 76 |
| the last 16 states kept | 34 | 834 |

### Other ways

- **A shared superset** of what many files need is ruled out, see above.
- **Lean's saved states** (`--incr-header-save`, `--incr-load`) still need a process per file, map every module, and run
  all initializers again. They are used only if the header is identical (`Language/Lean.lean`, `parseHeader`).

### What stays behind in a process

- **Initializers** run once per module and process (`Compiler/InitAttr.lean:48`). What they register (extensions,
  attributes, options, linters, elaborators, parser aliases) stays, and other files would notice it. So a worker takes a
  file only if everything that was initialized is among the file's imports. The driver sorts the files into groups that
  one process can take one after the other, and into several processes if that isn't enough. In our library, 3,618
  files have three different sets of modules with initializers, each within the next, so one process is enough.
  Sometimes Lean skips initializers of a module but marks it as done. The worker keeps its own list for this.
- **What an initializer's value can reach** is never freed again: Lean stops counting references to it, and an extension
  can reach the environment that it was made in. If other threads count references to the same objects at that time, one
  can be freed too early, and the worker crashes. So the worker itself does that to what environments share, the parts of
  compiled files and the options, before other threads can know them.
- **State that initializers create** can be changed by any code later, and the next file would see that. The worker
  doesn't try to notice each change. It judges what an initializer declares: if the type of the value can hold a
  reference, seen through definitions, structures, and the state of extensions, or if the initializer or a function
  that it calls creates one, that is unknown state. A type or a function that isn't visible counts, too.
  Whether Lean knows a name's module depends on the other imports of a file, so such names are looked up in what the
  initializer's own module imports. Otherwise harmless initializers look dangerous for some orders of files. A file that
  sees unknown state gets a process that no other file uses, before or after it. In a build, plain `lean` checks it.
- **What was reviewed** doesn't count as unknown. The list (`reviewed` in `worker/LoialWorker/Initializers.lean`) has tables
  that only initializers write, and state of linters and interactive commands, which decides about messages but not about
  statements or proofs. Each entry has a fingerprint of the declaration, of the functions that its initializer runs, and of
  everything in its module that uses it. So after an update of a package, only entries whose code is different count as
  unknown, and Loial names them. A new use in another module of the package isn't part of the fingerprint, because finding
  it would mean reading every term of the package. The fingerprint is taken from the compiled modules themselves, with their
  private parts. It once used what the checked file sees, and then files without `module`, which see private helpers of all
  modules, had other fingerprints than the list. It is about elaborated terms, so the same text can have another one with
  another version of Lean: 4.36 finds the comparison of strings through another instance than 4.35, and `getState` has
  one more argument there. So an entry can be in the list several times. For plain references there is a second check: the
  worker compares them with their first values, and stops sharing the process if one has changed. Two caches of linters
  are excepted, because nearly every file fills them.
- Facts that Lean derives on demand, such as `foo.eq_1`, are kept in a reference inside the environment
  (`realizeMapRef`, `Environment.lean:542`) that all files from one state would share. The worker gives every file a
  new one.
- **Six caches of Lean** hold facts about all imports for the whole process, for `exact?`, `rw?`, and library suggestions. Lean
  never empties them, because it checks one file per process. The worker empties them when the imports change. If one was
  filled while several files were checked, none of these results counts, since it isn't known whose imports it is about.
- Lean marks a state as permanent after an import (`Runtime.markPersistent`), so that threads don't have to count
  references to it with atomic operations. Permanent also means that the memory is never freed. So only the two shared
  states are permanent. Of the others, the worker keeps the last four. With all of them permanent, 54 files left 3.7 GB.
  This includes states that are made from the start because no kept one fits. Those were permanent at first, and that was
  a leak in proportion to the number of files: 640 small files with different imports, 1,096 MB. Now it is 533 MB, and
  415 MB for 80 files. A test compares the two, because a test with 40 files hadn't shown the leak.

## What a file used

Lean computes this for `lake shake`: the constants in finished declarations, and the modules that elaboration has
recorded in addition (`Lean/ExtraModUses.lean`), such as those of `simp` lemmas, `simprocs`, notation, macros,
coercions, and attributes. Options are missing there, but they are in the info trees. What can't be seen at all: lemmas
and instances that were tried without success, names that were not there, and what a discarded branch of `first` or
`try` used.

This is good enough to propose imports, and to decide what has to be rechecked after a change. It isn't a proof that a
standard build would give the same.

## When a result still counts

**One key decides, and Loial never judges whether a change matters.** A result for a file, whether from Lake, from Loial, or
in the memory of a worker, counts only for exactly one key. The key is Lake's own hash (`depHash`), computed again from the
sources each time. It covers

- the text of the file, its options and arguments, its package, and the version of Lean, and
- for each import, one hash of everything that the import shows. That is the hash of the bytes of its compiled files, without
  the part for private data, combined with the same for everything that it imports in turn.

Why no change can be missed:

1. Lean gives a file nothing from its imports but these compiled files. Everything that can matter in them, such as binder
   names, attributes, priorities, macros, instances, options, and axioms, is in their bytes. The key takes all bytes, not a
   list of things that matter, so what we haven't thought of counts as a change.
2. A key contains the keys of the imports. A change anywhere below reaches every file that can see it, however far away.
   Before a file is checked, everything below it either has a result for its own current key, or is checked first. No import is
   ever assumed to be the same.
3. If a file is checked again and shows the same bytes as before, the files above keep their keys, and nothing happens to
   them. That is what makes a changed proof cheap: proofs are in the private part. So the fast case needs no exception.

What a file imports privately isn't visible to its own importers. Lean doesn't load it for them, so Lake leaves it out of
their keys. Modules without the module system show everything, also their proofs.

What this rests on, and what we do about it:

- *The key belongs to the file that is read.* Compiled files are found by their hash in Lake's record. Loial compares the hash
  that Lake keeps beside a file, not the bytes each time, so a file that was changed by hand isn't noticed.
- *A worker has loaded what the key says.* A state that a worker keeps is used again only for the same files, by their hashes.
  A changed downloaded package, option of the worker, or version of Lean starts a new worker.
- *A worker has the limits that Lean would have.* Lake can call Lean with `--tstack`, the size of each thread's stack. That is
  not only a way to allow more: Lean 4.36 takes about 1 GB by itself, so `--tstack=400000` allows less, and a worker that
  ignored it could accept what Lean rejects. The size is fixed when a process starts, so such files get a worker of their
  own, with the same size in `LEAN_STACK_SIZE_KB`. In a test with a deep recursion, both failed at the same depth for each
  size. Besides `-D` and `--tstack`, no argument is known to the worker. `loial check` refuses files with others, and
  `loial build` leaves them to `lean`.
- *The worker is compiled with the project's version of Lean.* Its sources are the same for all versions. What differs in
  Lean's functions is in `LoialWorker/Versions.lean`, where `from_lean 36 then a else b` chooses when the worker is compiled.
  [Versions of Lean](#versions-of-lean) lists what that is. Whether another version really gives the same files as `lean` has to be
  shown by the tests, with a worker for that version: they use the one in `worker/lean-toolchain`. A new version of Mathlib
  can also have other state, which somebody has to review (`all_state_of_mathlib_was_reviewed` finds it).
- *Elaboration reads nothing else.* `include_str` does, and Lake doesn't notice it. Loial does: such files are part of a
  result, and are read again. Files that other elaborators open are invisible to both.
  If `lean` has checked a file in place of the worker, nobody knows what it has read. Such a file is built again each time if
  its text, or that of an import in the project, has `include_str`.
- *Something may be hidden by the text itself.* If a text has `include_str`, or could have switched off the warning for
  `sorry`, a compiled file from Lake isn't used for `loial check`.

Two results don't follow from the key, and are looked up in each answer: whether anything among all imports rests on `sorry`,
and whether it declares an axiom that `allowed_axioms` in `loial.toml` doesn't allow. A new axiom changes the key, but Lake accepts
it. `sorry` is never allowed, also not in an `example`. For compiled files, a worker reads this from the private part, and the
driver remembers it by the hash of that part.

**Folders that count as the user's.** Packages given by a path are edited like the project, so Loial checks them like the
project's own files. Downloaded packages have to match their records. Otherwise the answer is "not checked", with the command
that gets them.

## Idea: rechecking only what uses a change

**Not built, and not used for any answer.** An attack on an early version with such a table found that most wrong answers came
from it. It may return as an estimate of the order in which files are worth checking.

Lake rebuilds a module if the hash of any module that it can see has changed (`lake/Lake/Build/Module.lean:342`). Proofs
aren't in that hash, but every public statement is, so a new lemma rebuilds all importers. Comparing
declarations could avoid that.

**After checking a file, the driver would compare its facts with those of the last build.**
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

Local and private commands affect only their own file. **In case of doubt, the file would be rechecked.** Files that search
the whole environment (`exact?` and similar) are rechecked after every change.

Definitions need the closure, because a proof can unfold `f` and then `g` without naming `g`. Theorems don't: their
proofs aren't visible to importers.

Known gaps are tactics that build names while running and test whether they exist. A clean build finds what was
missed, so releases would always need one.

**An unchanged importer's compiled file stays valid.** It has the names of its imports but no hashes or module numbers
of them (`ModuleData`, `Environment.lean:109`). Lake would still rebuild it, because the hash of the inputs is in the
`.trace` file beside it (`lake/Lake/Build/Common.lean:57` and `213`). Loial could write that hash itself, but this
would tell Lake something that wasn't checked in Lake's sense.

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
the search has to run again. The worker learns this only at the end, and the whole file is checked again without
recordings. In the experiment below, that never happened.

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
| Source | `simp?` | every tactic, also `ring`, `norm_num`, `nlinarith`, `field_simp`, `omega` |
| Works if goals remain | yes | no |
| Replay | runs a smaller search | no search, only the kernel's check |
| After other lemmas or definitions changed | often still works | fails if a used statement changed |
| Depends on open namespaces and local names | yes, it is text that is parsed again | no |
| Size | small: for explicit `simp only` lists in our library 51 bytes at the median, 1,422 at most | not measured, much larger |

**Finished proofs are the default**, because they replay fastest. `--recordings searches`, or `"recordings": "searches"` in
the configuration, records replacement tactics instead. Where a finished proof isn't possible, such as for a block
that leaves goals, a replacement is recorded. On our 54 files, four cores, one run each, on a busy machine:

| | Finished proofs | Replacements |
|---|--:|--:|
| Size | 45.6 MB | 1.5 MB |
| Size with zstd | 11.1 MB | 0.3 MB |
| First run, processor time | 257 s | 268 s |
| Replay, processor time | 78 s | 247 s |

Replacements save little time here. They make a single `simp` cheaper, but everything else in the block runs again. A
search is replaced only from 20 ms on. A tactic without a replacement (`field_simp`, `norm_num`, `grind`) gets a finished proof if
it took at least 100 ms and leaves no goals. A replacement counts only if it leaves the same goals as the search, and no `sorry`.

**What counts is what the tactic itself did.** The replacement is searched for afterwards, from the state before the tactic, and
nothing of that run is kept. Until ce88282, `grind?` ran in place of `grind`. Where `grind` fails, `grind?` ends with `sorry` and only
a warning, so a build lost the error. `grind` has no replacement anymore: finding one takes as long as the proof, and of 30 costly
ones, none ran faster than `grind` itself.

The worker takes the place of Lean's elaborator for tactic blocks (an additional built-in entry for `tacticSeq`, which
Lean asks first and which isn't written to compiled files). For the outermost block of a proof, it computes the
fingerprints, replays a matching recording, or lets Lean run the block and records the result. Theorems and definitions
that the block has added on the way, such as `match_1`, become part of the recorded proof. It doesn't record goals with
metavariables, or goals that aren't propositions. A `let` variable in the context keeps its value in the closed statement,
so the value is part of the fingerprint.

Only blocks in plain theorems are recorded: in a definition, the proof could also change what is defined. Also not
recorded are blocks that use `sorry` or an additional axiom, that print messages, or that change an environment
extension, since a later command could notice it. Options such as `debug.skipKernelTC` turn recordings off. After every
file, the worker reports the axioms beyond Lean's three on which its declarations rest.

**Recordings are used in proofs only.** Lean decides some things about a theorem while it elaborates the statement, or after it
has looked at the proof, for example which `variable`s are included. So a block is replayed only if it stands after the `:=`
of a `theorem` or `lemma` command, and only the finished proof is taken. A block in a statement, a definition, an instance, or
a command that a macro makes runs normally.

**The last version of a file is a recording, too.** Its compiled file, if nothing in it was replayed, or the last check in memory,
has all finished proofs. `loial check` takes the proof of a theorem from there if the theorem's text and its elaborated statement are the
same, and if nothing has changed that the text could notice (see below). Names and kinds of variables count here,
too, which `==` on Lean's terms ignores: after a change from `foo (n : Nat)` to `foo {n : Nat}`, the text `foo 1` is
wrong, although the old proof still fits. The text of the proof isn't run then. The kernel checks the proof in today's
surroundings, unless it has done exactly that before (see below), and the answer names the theorems whose proofs were
taken over in this way, in the file and in what it imports. `--fresh` runs all texts. If the kernel refuses a proof,
that says nothing about the text, so Loial runs it. Helpers that the text would have made, such as `f.congr_simp`, can
be missing then. Lean makes them in the file that names them, and `loial build` always makes them again. This needs no
files of its own, and works for the first check.

**When nothing has changed that the text could notice.** Until ce88282, Loial looked for changed declarations that the text names.
That missed a changed macro, an argument that had become implicit in an import that was built since, and `include_str`. So now the
rule is about everything that can differ, and not about the kinds of changes that somebody has thought of:

- A version in memory counts only for the same imports and options.
- For the last build, Lake's record has one hash of the text, the options, the version of Lean, and everything that the imports show, also
  those further below. The driver computes it again from the old text and the imports as they are on the disk. If it is the same,
  these are what Lean saw. If not, nothing of that build is used: an old import is gone, and nobody can say what was different in it.
- If the check sees a newer version of an import than the one on the disk, the worker compares both. All declarations have to
  say the same, and so do the entries of all extensions, except for a short list: the places of declarations, messages of linters, the
  lists for `#print axioms`, and the modules that were used. So only proofs can be different, and helpers in them. A new theorem is
  a difference, because searches could find it. An extension that isn't in the list counts, also one that Loial doesn't know.
- In the file itself, the text above has to be the same, except for what follows the names of theorems. So after a new or renamed
  theorem or a comment, the text further down runs. All of a theorem's text counts if it can add something else to the file: another
  declaration, as after `where` or in `let rec`, or if it has a word such as `run_tac`. A theorem there that says something else doesn't
  matter if it has no attribute, and if the last part of its name is neither in the text of the proof nor in the rest of the text above.
  The last part, because `bar`, `h.bar`, and `.bar` can all mean `Foo.bar`. Tactics that go through all theorems, such as `exact?`,
  always run.
- A macro can add something without such a word. Lean usually elaborates the body of a theorem in the background, and then rejects
  everything in it whose name doesn't begin with the theorem's. So the text below can find it only by that name: if it, or the rest of the
  text above, names a theorem with another body, Loial waits for this body and looks at what it has added. If there is anything, or an
  error, the text further down runs. Lean's list of these also has everything above the theorem, which doesn't count. Words such as `where`
  count, except in comments. Only comments that can't be anything else are recognized: the one with which the theorem begins, and the rest
  of a line after `--`, if no string can have begun before it. If Lean doesn't elaborate a changed body in the background, as in `mutual`,
  the text further down always runs.
- Lean and the kernel can compute with a proof, for example in a definition by recursion on `Acc`. So a proof isn't reused if it uses a
  definition that contains a theorem with another proof, directly or through the proofs of other theorems. A theorem that the proof itself
  names is only used for what it says, and the kernel is asked again after such a change.
- `include_str`, also through a macro of the project, always runs.
- A theorem whose text can add something else always runs, because that would be missing after a reused proof.
- If anything can't be read or compared, nothing is reused. The driver compares the files with their hashes after the worker has read them,
  so a build at the same time doesn't get through.

The price is that after a new or changed statement in an import, the files that import it run completely. What still gets past: a macro of a
package that includes a file, and a macro in an import that makes a name without hygiene which a theorem further down now has.

The rule isn't used for recordings in `loial build`. They are there for the case that something below has changed, and it would drop nearly
all of them just then.

**Limits are those of the proof.** What Loial does besides the text has heartbeats of its own, and if it reaches a limit, everything is as if
it had never run. Lean's `try` lets such errors through, so they would become errors of the file. A tactic that Lean runs again after Loial
starts with the same count. In `loial check`, a proof that could be reused but isn't stands two steps deeper than in Lean, so it can reach
`maxRecDepth` a little earlier. Then the theorem runs once more in Lean's own way, as described below.

Lean itself counts one step less if it keeps the results of single commands, as it does for an editor. `set_option ... in` and `open ... in`
are macros that give a list of commands, and only `lean` on the command line goes through that list in a step of its own. Loial keeps these
results, too, so it adds the steps. Up to 0.1.0, it didn't, and accepted a command with one step more than `maxRecDepth` allows for each
such list. The tests compare the exact limits with Lean's. They agree for a macro whose list has another such macro in it, too, up to three
deep. One case is left: if `set_option ... in` stands before a command that a package has defined, and this command makes a theorem or
definition, the step is still missing there. The limits for heartbeats and for instances were compared at the exact border, too: in four of
five files, all ways agreed. In one, Lean accepted a limit of 2,425, and Loial needed 2,426, as `lean` does if it keeps these results.

To see the statement and the proof's text together, Loial wraps the text in a term of its own. The text runs if the
earlier proof doesn't fit, and then it has to start as in plain Lean. Lean decides some things by the kind of the term,
before it elaborates it: it introduces implicit variables, except for `by` and a few others, and it marks a theorem for
`dsimp` if its proof is only `rfl`. So the wrapping keeps Lean from introducing anything until it has the text itself,
and proofs that are only `rfl` aren't wrapped. Versions up to 6b85ece got both wrong. After a change above, they
rejected correct proofs of statements that start with `∀ {n : Nat}`, and could also call a text checked that works only
with `n` introduced. The kernel had accepted those proofs, but Lean rejects the text. As a safety net, a wrapped theorem
with errors runs once more without the wrapping before the errors count.

**In `loial check`, the kernel isn't asked twice about the same proof.** Someone who edits a file checks it again and
again. The commands before the edit don't run again, but all below do, and for reused proofs most of that time was the
kernel's. A worker remembers which reused proofs the kernel has accepted, and leaves a check out if the kernel would see
nothing new. That holds only if all of these are the same as at the time when it accepted the proof:

- the name, the universe parameters, the statement, and the proof itself,
- every constant of the file that these name, with its kind, statement, and value, and in turn everything that those
  name. This includes constructors, recursors, axioms, safety, and hints for unfolding. Proofs of other theorems count,
  too: the kernel can unfold a theorem, and there are proofs that it accepts only because of how another theorem is
  proved,
- the constants from imports. They have to be the same table in memory, so after any change in an import, in the options
  of the project, or in the header, the kernel checks everything again,
- the kernel's limits, `maxHeartbeats` and `maxRecDepth`.

Everything is compared in full, constant by constant, and not by hashes. The names and kinds of bound variables are the
only thing that is left out, because the kernel doesn't look at them. Files that don't import `Init` always go to the
kernel, which knows constants such as `Nat.add` by their names. In the versions of Lean that Loial supports, the kernel
runs no compiled code. If a version had `Lean.reduceBool`, Loial would leave out nothing.

What the record is trusted for: that this process has given exactly this theorem to Lean's kernel, with these constants,
and that the kernel has returned without an error. The entry is made after that, and it counts for later checks only
once the whole check has ended. A stopped check leaves nothing. A theorem that was added while `debug.skipKernelTC` was
on is never in the record. Nothing else can make an entry: neither a build, a compiled file, a recording, nor a file on
the disk. The record is only in the memory of the worker, together with the last version of each open file. So there is
no file that could be damaged, edited, copied from another project, or written by half, and another worker, version of
Lean, or set of packages, which all mean a new process, starts with nothing. The price is that the first check of a file
after a start asks the kernel about everything. A record on the disk would have to replace the comparison by hashes of
everything below a proof, and would make the disk a part of what has to be trusted.

`loial build` and `--fresh` ask the kernel about everything, and use nothing that a check has left out: results of
checks are in a folder of their own, which no build reads, and `--fresh` takes none of them that has a reused proof. The
answer counts these proofs separately (`skipped` and `skipped_names` in `--json`), also those in imports.

Lean's own way of adding a theorem can't leave the kernel out for a single one. The option for it would hold for
everything in the command, and the text could see it. So while the command runs, the reused proof is in a theorem
`foo._loialProof`, which Loial adds itself, and `foo` only names it. This `foo` always goes to the kernel. Then `foo`
gets the proof itself, for the elaborator and for the kernel, and the other theorem is gone. A theorem with attributes
takes the usual way, because their code could look at the proof in between.

**`loial check` uses no recordings.** It did at first, for files without a last version, such as one part of a file that was split. But a
replay only shows that the statement is still true, and a check is asked whether the text works. Lake deletes the compiled file when it
rejects a text, and then the check took the recordings of that file and accepted the text that Lean had just rejected. The same goes for a
compiled file in which `loial build` has replayed proofs: neither it nor its proofs are an answer for the text. So these are all the
places from which a check takes a proof:

- the last checked version of the file in the worker's memory, if it had no errors, and if the header, the options, and the imports are the
  same,
- before that, the last version without errors that led to it, under the same conditions,
- the compiled file, if Lake has made it, or Loial without a replay, and if everything that it was made from is known.

Every proof from there has to pass the rule above. A check that was stopped leaves nothing. Loial's note about a build says how many proofs
were replayed. If it is missing, or belongs to other inputs, that counts as replayed, unless Lake's record names the command that it has
run. A record of a file from Lake's artifact cache names none, because Loial can have built what is there. For imports, compiled files with
replayed proofs are enough, because the file sees only what they state, and the kernel has checked that. Then the first check of a file
after a change below it and a build is as slow as Lean, and those after it are fast as long as a worker keeps the file ready.

A replayed block gives no linter warnings from inside, and Lean's editor has nothing to show about its steps. Builds that need
that, such as releases, run without replay. What the text names and which modules it uses is recorded, as "What a proof needs
besides its proof term" says.

### Matching

A recording matches by the goal and by the tactic's text, never by line. If several match, they are tried in their
order in the file.

- **The goal** is closed first: `∀` over everything in the context, then the target. Free variables become bound ones,
  so their internal numbers and names don't matter. The fingerprint covers the structure, the constants' names, and
  the literals. Everything else in the term that a tactic can see counts, too: names of bound variables (`intro` without
  a name can take them over), their kinds (`{n : Nat}` or `(n : Nat)`), names of universes, `have` or `let`, and notes such as
  `no_index`. At first, the last two were left out, so `simp -zetaHave only` counted as checked for a goal with `have`, where
  Lean says that it makes no progress. Constants whose names Lean has made up (`match_1`, `_proof_3`) count by their
  content, because their numbers change. The names and the order of hypotheses count, because tactics can refer to them. One
  that can't be named, such as `x✝`, counts as hidden.
  Of the constants in the goal, constructors with the names of their arguments count, and `reducible` and the like, because
  `cases … with` and `with_reducible rfl` can fail after a change there. The value of a definition that is only in the goal
  doesn't count: otherwise, one change in a basic definition would make nearly all recordings of a project useless. So a
  replay can hide that `simp` or `decide` no longer gets through such a definition. That belongs to the exception for searches.
  A proof inside the goal counts only by what it proves. A block beside this one can have left it there, for example in
  `⟨3, by simp⟩`, and it isn't the same after a replay as after a search. In one file with such places, 7 of 39 blocks were
  searched each time. All proofs of a proposition are equal for Lean, and the kernel checks the result. What it proves is taken
  from the type that its place asks for, and only if that type is known to be a proposition. Data in the goal counts in
  full, also instances of `Decidable`.
- **The tactic** counts by its words and symbols, without spaces and comments, by the options, and by what the names in it
  stand for today: their types, the values of definitions, the constructors, `reducible` and the like, and `elab_as_elim`. If
  it has explicit universes (`f.{0, 1}`), the order of the universe parameters counts as well. `h.foo`, `.foo`, and
  `open A in foo` say only after elaboration what they stand for. So a recording notes what Lean has found there and how it
  can be used, and a replay compares that. Lean's info trees have it, also if the finished proof doesn't.
- **The surroundings**: what can make the same words mean something else. At first, all imports with syntax and all text above
  except for theorems counted. Then one more import or an unrelated definition made every recording of a file useless, and so
  did a new name for the file. Now these count:
  - The scopes that are open, from `namespace`, `open`, and `open scoped`.
  - The macros and elaborators for the kinds of syntax in the block. For a module of the project, that is what its entries are
    for, their code, and the code of all functions of the project that they call, together with the same for all modules
    of the project that it sees, since a macro's result can use their syntax. For a module of a dependency, it is everything that
    the module was made from, because these rarely change.
  - Macros and elaborators of the project for syntax of another module. They count for every block that imports them, because
    the macros of still other modules can lead to them.
  - From the text above in the same file, `attribute` commands, declarations with a `local` or `scoped` attribute or, except for
    theorems, with an attribute that isn't known to be harmless, and every command that Loial doesn't know. `notation`, `macro`,
    `syntax`, `elab`, and their rules count if the block has one of their symbols, or if the text of another one that
    counts has it. A declaration counts if such a text names it.

  Import lines, comments, `section`, `end`, `variable`, and `universe` don't count, and neither do other declarations. If they
  change the statement, then the goal is another one, since the statement is always elaborated anew. New notation that reads the
  block differently makes another tree of it. The name of local syntax contains the file and the command, so that part is left
  out. Lean says where declarations are, and the text between them is split into commands by their form alone. A command
  that Loial doesn't recognize counts, so a mistake there costs a search.
  Two changes are no longer noticed. A new import can bring `simp` lemmas, instances, or rules of a dependency for syntax inside
  a macro. And the value of a definition or instance in the same file can change if it is only in the goal, as was already the
  case for one from another file.
  At first, modules of the project counted as a whole, too. Then one changed definition at the bottom of our library made
  nearly all recordings useless: every file above was searched again. The finer fingerprint doesn't see what an elaborator
  reads from tables, such as lists of theorems with an attribute, or how a name in a macro's result is understood.
  That is a question of speed and of honest reporting, not of correctness. The statement is always elaborated anew, and
  the kernel checks the recorded proof against exactly this goal in the current environment. Only then does it count. So
  what the fingerprint misses can only leave a text that no longer proves its theorem by itself, and `--fresh` finds that.
- The names of private declarations contain the file, also those that Lean makes there for itself, such as equation theorems
  of functions from other files. In one file with 32 blocks, 20 used such a theorem. So a recording says "this file" instead,
  and a replay puts in the current one, or the public declaration of that name if there is no private one. The
  fingerprints of recordings leave the current file out as well. Private names of other files count in full, and so do all
  names where Loial decides what to build again: there, no kernel looks at the result, and two files can have different
  private definitions of one name.
- Recordings of another checkout can be used, too (`--recordings-from`), because nothing in them or in the fingerprints depends
  on the folder. They are only read, and what fits is written to the project's own recordings. Its own ones come first.
- A file that was never built and has no recordings gets those of theorems with the same last part of their names, from all
  recordings of the project, also those of files that are gone. So proofs that move to a new file are replayed. The driver
  doesn't know the goals, so it goes by names, and the worker compares goals and texts as always. It looks before it builds
  anything, because the old file loses the recordings of what it no longer has, and writes what it finds at once, because the
  new file may have errors at first. It doesn't find a theorem with another name, or one that moves to a file with recordings.
  In a project with 742 files of recordings, this took 1.0 s for three new files. A build without new files doesn't do it.
- A recording of the same declaration is tried first. One from another declaration can be used, too: its goal and text
  are the same, and the proof is checked in its new place.

Both are 128 bits, from two hashes with different seeds. Lean's own hash of a term has 32 bits and contains the
numbers of free variables, so it can't be used.

### The rule for failures

If a recording doesn't replay, for whatever reason, Loial searches again and records the new result. That is the whole
rule. Loial doesn't try to repair recordings after a fact was renamed. Updating the source to a new library version is
a separate matter, for which Mathlib has deprecated aliases and scripts.

A recording can't make a false proof pass, because the kernel checks it. It can hide that a search no longer succeeds,
for example after a `simp` lemma was removed. The theorem is still proved, but its text no longer proves it. A build
without recordings finds this, and is part of every release.

Two things that no tactic does in a replay have to be made up for:

- Theorems such as `f.eq_1` exist only after a tactic has asked for them. A replay asks Lean for those that the proof uses.
  Without that, 2,999 of about 41,000 blocks of our library were searched again although nothing had changed.
- Linters that watch tactics say of a replayed proof that its tactics never ran. Loial drops these messages. At
  first, they were still in the compiled files, where `lake lint` finds them. Loial also has no
  true ones about replayed proofs, such as "unused tactic" or "`tac1; tac2` would suffice". `--fresh` shows them.

Two kinds of blocks weren't recorded at first, although they were among the most expensive ones:

- Blocks with warnings. Messages that the tactics themselves print are now recorded, with their places relative to the
  block, and printed again.
- Blocks with a `match`. Lean makes a definition for it, and the recorded proof has its content. That is only right if
  nothing later can mean this definition. So a block may add nothing except for names that Lean has made up. If a block
  adds a definition `t.base` to a theorem `t`, a later theorem `t.u` can use it as `base`; such a block is never recorded.

### What a proof needs besides its proof term

Tools that write import lists, such as `lake shake`, read from the compiled files which modules a file uses. Not all of that is
in the proof terms. In a file of a library, `simp [two_ne_zero_of_laws]` does nothing with its argument, but without the import
of the module with this lemma, the text fails. After a replay, the compiled files didn't say that the module is used, so a check
of the imports called 7 needed ones superfluous in 90 files. No verdict was wrong: without the import, the build fails with a
replay, too. A small project showed three different losses:

- **Names in the text.** The `.ilean` file lists the constants that the text names, and Lean gets them from the info trees, which a
  replay doesn't have. A recording now has them, with the numbers of the words that name them, so that other spaces and
  comments make no difference. A replay adds them to the info tree.
- **Uses that had been noted before.** Lean notes the modules of macros and of `simp` lemmas that hold by `rfl` in
  `extraModUses`, each only once in a branch of the file. A recording had what the block had added. If a command above had noted the module
  first, it was missing, and if the block then moved to a file without that command, so was the entry. Now the branch
  forgets its entries while a block runs, and afterwards gets back exactly what plain Lean would have.
- **Helpers that only the search made.** For an argument of `simp`, Lean makes a theorem such as `foo._simp_1_1`, even if nothing uses it. A
  replay makes none. Modules that only such helpers use are recorded and noted like the others. So a replayed file can have more
  entries in `extraModUses` than one built from its text, but they stand for modules that the other file uses, too.

- **Equation theorems with two names.** A replay derives the theorems again that the search had derived, such as `f.eq_1`. Lean
  makes them private where the file imports `f` without passing it on. If another import already had the public `f.eq_1`, a
  replay took that one, and the private ones were missing, also in the public part of the compiled file. So two worktrees
  could have different public parts from the same sources, in 176 of 5,551 files that both had built, and then everything
  above was built again. Now a replay derives what this file would have. 30 of 157 such files, those that take the least time, then gave
  the same public part, byte for byte, after a replay as after a search. A second cause was rarer, 2 of 200 files: when the
  proof was recorded, an import had the theorems, so they weren't noted, and later the file didn't have that import anymore.
  Now they are noted, too. Recordings from before that can still leave them out.

Recorded short forms have the same line. A test compares the three lists of a replayed file with those after `--fresh`. We also
compared 20 files of a library with 293 recorded blocks, in all extensions. The names and their places were the same, and no use
was missing. What else differed is about the helpers, which a replay doesn't make, and linter warnings from inside of the blocks. The
recordings were 0.7 % larger than before.

**Recordings from before that are still replayed**, because their proofs are as good as ever. What they lack can't be computed
without a search. So Loial notes for each file whether such a recording is in it, and `loial build` says so
(`incompleteUses` with `--json`): for files that it has just built, and for files named in the command, also if they are finished.
`loial build --fresh FILE...` makes them complete. The alternative was to count all old recordings as invalid, which costs
one search of the whole library in each worktree, also where nobody reads import lists.

### Blocks inside a block

After a change in a long proof, the whole block is searched again. Recording the `by` blocks inside it, too, would help less
than expected. In 94 files of a project with long proofs, 112 blocks took 5 s or more, together 1,909 s. After a change outside
of their inner blocks, replaying these would have saved 41 to 44 % at best, and after a change in the largest inner block 12 to
13 %. A third of the long blocks would have saved less than 5 %. For blocks under 1 s it was 10 to 12 %. The times are
elapsed ones on a busy machine, they assume that no inner goal changes, and in `loial check`, Lean already keeps the steps before
the change. Many inner blocks can't be recorded, mostly because they leave goals.

So this waits. If it is built, the work for it must not count as Lean's heartbeats. In that measurement, three files failed
that pass otherwise. Their failing blocks try something hundreds of times, so the extra work probably used up the limit.

### Files

- One file per Lean file, in the hidden folder `.loial/`, which mirrors the source tree. It isn't in version control.
  It is a build product that can ship with a release, and is made again by searching if it is missing.
- CBOR, not compressed. A release packs all files together and compresses the archive with zstd.
- The first value says how to read the rest: format version, Lean version, how fingerprints are computed, and compression, so
  that finished proofs can be compressed (lz4, for example) if their size requires it.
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

**One limit for everything.** `-j N` is the number of cores for all that a command does: files side by side, and proofs
within a file. One worker checks up to N files at once. Each check is a task in Lean's pool of N threads, in which the
proofs run, too, so files and proofs share the threads without a plan for each file. The driver waits meanwhile.

That alone doesn't keep the limit. When a thread of the pool waits for a task, Lean lets a further thread run, and when the
wait ends, both go on until one of them has finished its task. In a build of 100 files of our library with `-j 4`, 5.2 cores
were busy over 5 seconds, and up to 6 over one second. Checking a file starts no threads outside the pool, except for
`bv_decide` and other tactics that start programs.

So the driver counts the busy threads of the worker every 10 ms. If two counts in a row are above N, it tells the worker how
many threads are too many. That many wait at the next place where a piece of work begins: a theorem, a tactic block, or a
search. They go on as soon as fewer than N are busy. Only busy threads count, so when the others wait for one that has been
held back, it may go on. We don't pause processes, because that would also stop a thread that the
others need, and we don't check fewer files at once, because that would leave cores idle most of the time.

**Files take turns in the pool.** Lean makes a task of each proof as soon as it has read the statement, and the pool takes
the oldest first. In a build of our library with `-j 3`, a file with 119 proofs and 350 s of search filled the queue. Two files
beside it, which hundreds of others import, had 0.7 s and 3.5 s of search and took 126 s and 128 s, and nothing else could
start. Tasks have priorities, but Lean's own elaborator starts the proofs, and it gives none.

So the thread that reads a file's statements waits before the next declaration while the file has as many tasks as it may:
one for each thread that the other files being checked leave, and at least one. Proofs that aren't finished count, and so does
one check by the kernel, since the kernel takes the proofs of a file in their order. If no other file could run beside it, a file
has no limit. That includes every build of one file, and a change that only its own importers wait for. `loial check` has none,
either. The limit holds from the request on, and 20 ms longer than the check, because the next file would otherwise find
the threads taken. A proof that has begun isn't interrupted, so a short file can still wait for the end of one.

We once wrote here that nothing can wait forever. That was wrong, and a build of about 4,000 files hung at its end, with
every thread waiting. There were two ways to get there:

- The thread of the worker that reads the driver's lines also waited for each file to be prepared, which is a task in the
  pool. If all threads of the pool were held back, the preparation never began, and the line that lets them go on was never
  read. Now this thread waits for nothing: each request is a task that follows the one before it.
- The driver told the worker of free places only while it thought that somebody waited, and it could count one place twice
  if a thread was slow to take it. Then a thread was held back that the driver didn't know of. Now it repeats every 0.2 s
  how many places are free.

There are two more nets in case we are wrong again. A thread that was held back for 20 s goes on, and lets all the others go
on, too. And if a worker uses no processor time for two minutes during a build (`end_stuck_worker_after`), it is ended, Loial says so,
and `lean` checks its files.

With the limit, the same build had at most 4.2 cores over 5 seconds. About 3.9 cores were busy whenever there was
enough work. That was one run each, with other work on the machine, so their times don't show what the limit costs. The average of a whole build is lower, because starting the worker is mostly serial.

What the limit doesn't cover exactly:

- A long piece without a new beginning, such as one `decide`, isn't interrupted. The excess lasts until it ends.
- Files that plain `lean` has to check run in processes of their own, with one thread in each pool. Such a process still uses
  more than one core at times. The driver measures them, and starts the next one only if a core is free.
- `loial check` and `loial build` in one folder have a worker each, and each of them has its own limit. So do two worktrees.

Every build prints the average number of cores that it has used.

**Comparing with Lake.** Lake has no option for the number of cores. `LEAN_NUM_THREADS` sets the size of the pool in Lake and
in each `lean`. With 1 or 2, two `lean` processes ran at once, and used up to 4.7 cores together over 5 seconds. So a
comparison can't hold Lake to N cores, and has to give those that it really used. `scripts/measure_builds.py` does, for the
commands that people run.

### Measured on a whole library

Our library has 3,618 files on top of Mathlib. Each line is one run with four files at a time, on a laptop with other work,
so elapsed times are provisional.

| What changed | Files checked | Blocks replayed | Elapsed | Processor | Memory |
|---|---|---|---|---|---|
| everything, without recordings | 3,617 | 0 | 7,760 s | 25,015 s | 7.8 GB |
| a definition at the bottom | 3,589 | 41,156 | 1,521 s | 4,988 s | 6.8 GB |
| a proof at the bottom | 1 | 18 | 10.9 s | 3.5 s | 0.6 GB |
| a proof in a leaf | 2 | 13 | 24.9 s | 12.1 s | 0.9 GB |
| nothing | 0 | 0 | 4 s | 0 s | 0 GB |

For one changed proof, `loial build` had no advantage over Lake here. Lake took 13.0 s after a proof at the bottom (2.4 s
of it for that file) and 13.1 s after a proof in a leaf (8.1 s for that file), when asked for the whole library, on the
same busy laptop. In both cases it built no importers. Loial built a second file in the leaf's case, the one that imports
everything, because a replay had left out equation lemmas such as `f.eq_1` that the first run had added. Replays derive
them now, so that importers see the same file as before.

In the second line, no block with a recording was searched. About 16,000 blocks can't be recorded, and ran as always. The
first line isn't a comparison with Lake: that needs processor times of plain `lean` for the same files.

In samples from the second line's run, the kernel took about 38% of the time, linters 11%, making states 9%, writing files
8%, and Loial's own part of the replays 12%.

Another project has 794 files without the module system on Lean 4.35, and all of them see all of Mathlib. Loial built it with
four files at a time, on a laptop without other work, in 4,167 s, with 15,909 s of processor time and 6.3 GB. All files
shared one worker. There is no measurement of Lake for the whole project. Of the 16,463 s that the files took together,
1,366 s went to making their states, half of that to the entries of extensions.

A worker first plans only for the files that are ready, if they are few. Often no others follow, because a changed proof
changes nothing for importers. Planning for the whole library took 12 s of the 17 s that the third line needed before.

## Files that worktrees share

Several worktrees of a project differ in a few files, and after a merge, each of them had to check the same ones. So
`loial build` puts every file that it has built into a store, below `~/.cache/loial/store` for all projects of a user, and
looks there before it checks one. `loial check` doesn't use the store yet.

**The key** is Lake's own: the text, everything that the imports show, the options, the name, and the version of Lean. It
doesn't contain the folder. An entry also depends on what Lake leaves out: weak options and arguments, the arguments in
`loial.toml`, what is recorded, the system, the version of the worker, and the version of Loial's compiled files (`FORMAT`).
A worker that the settings name counts by its path, size, and time. The description in an entry has Lake's whole list of
inputs, and all of it has to be the same, not only the hash of it.

**An entry** has all compiled files, what Lean has said about the file, what Loial's notes say (how many proofs were
replayed, and whether the uses are complete), and the recordings, so that the next change of the file is as fast as in the
worktree where it was built.

**What an entry is trusted for**: that Loial has built this file from exactly these inputs, somewhere in this account. That
is the same trust as in the project's own `.lake/build`, which other programs of the user can change just as well. Against
damage, every file is cloned first, then the clone is hashed and compared, and only then does it get its place. The record
that makes a file count as finished comes last, as after a check. An entry is complete or not there at all, because it is
filled in another folder and then renamed. If something is wrong with an entry, `loial build` says so, removes it, and checks
the file. Each worktree decides about axioms and `sorry` with its own
settings. What was found in a compiled file is shared, by the hash of its content, in one file with a checksum for each version
of the worker. Builds that don't take entries don't read it.

**Several threads take entries**, as many as the build may use: after a large merge, there are thousands. A level of the import
graph is done at a time. Of the time for one file on one thread, hashing is a tenth. Reading the clone is half, and
the rest is the work of the file system for sixteen new files.

**Entries of earlier workers.** The version of the worker is a hash of its sources, so any change of it would begin with an
empty store. Most changes have nothing to do with what is accepted. So the driver has a list of earlier versions whose
entries also count, together with the one version of the worker for which that was decided (`EarlierWorkers::decided`). With
any other worker, the list has no effect, so nobody has to remember to clear it. The versions of Lean and of the compiled files are
in the key separately, and have to be the same always.

An entry of the current version is taken first. Each entry says which version has checked it, and so do the notes of the
worktree that takes it and the build's log (`checkedBy`). It never becomes an entry of the current version, and neither do files that a
folder had finished before.

What was decided so far, after reading the changes of the worker:

- `45990d5c0255f9a3` accepts `88f43031f728c62b` (commit 09a8be6). The changes are: a worker can forget states and give memory back,
  checks that aren't kept empty their caches, and files are closed after the search for axioms. Elaboration, replays, the kernel's
  checks, recordings, fingerprints, and the writing of compiled files are the same.

**What isn't shared:**

- Files that read others with `include_str`, also through a macro of another module, and files whose text could hide a
  `sorry`. Lake's key says nothing about those other files.
- Files that `lean` has checked in place of the worker, because then nobody knows what they have read.
- Files with errors.
- Code that finds out in other ways where it runs, such as an elaborator that reads files by itself, isn't noticed. Lake's
  own artifact cache has the same limit.

**What takes nothing from the store**: `--fresh`, files that are built without replays because of the name of a helper, and
builds with `mode = "write_only"` or in a folder listed in `write_only_worktrees`. That is for landings. Everything is checked
there, and the others get it. The first entry for a key stays, since a second one would be the result of the same check.

**Two worktrees have to make the same.** The key of a file contains what its imports show. If a replay leaves something out
there, everything above has another key. That happened with private equation theorems (see "What a proof needs besides its
proof term").

**Disk space.** Entries are clones, so they share their blocks with the worktree that built the file, and with all that took
it. Where the file system can't clone (it can on APFS, and on Btrfs and XFS under Linux), they are copies. At first, there was no
store then, because copies take room. But on ext4, that left most Linux users without it, and the limit and the free space bound the
room. Hard links would take none, but a program that writes into a file of one worktree would change all others. A copy isn't
made in one step, so it can be torn, but its hash shows that. When the entries together pass the limit, 40 GB if nothing else is set, those that weren't used for longest go
first. This counts whole files, so what is really taken is less. Nothing is added with less than 10 GB free. The search for
surplus entries runs at most once an hour, except after builds that wrote a tenth of the limit.

**Measured:** In a copy of a worktree that had merged main, 200 files were built, with two threads on a busy laptop. Without the
store, that took 493 s, with 592 s of processor time, although most proofs were replayed. With the store, it took 14.6 s, and
no file was checked: 11 s for reading the project's sources for the first time, and 3 s for the 200 files. Another worktree had built
them before.

In a copy without any compiled files, a build with two threads took all 7,512 files of the library from the store, on a laptop with
more to do than it has cores. One thread for the entries, and a search for axioms in every file: 97 to 108 s. Two threads, and
axioms that are known from another worktree: 64 to 68 s, of which 11 to 17 s are for reading the project. The first such
worktree still looks for axioms, and took 76 s. The processor time stayed the same, 51 to 55 s, and most of it is the system's.

**Not done yet:** Files that a folder had finished before the store existed get no entry, because
only a build that has checked a file adds one. So another worktree checks them again.
Two worktrees that check the same file at the same time both do it, and the first one's entry stays.
A landing could take the recordings of an entry, and nothing else. Then every statement still comes from today's source, and the
kernel checks every proof, so the store wouldn't have to be trusted. That is what `--recordings-from` does with another
folder.

## Trust

- The kernel checks every proof, also with recordings. Only `loial check` leaves out a check that the same process has
  seen it do before, on the same content.
- A standard build must accept the project. A comparison mode builds it both ways and reports every difference.
- If a worker fails, `lean` checks the files that it had.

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

**`sorry` and axioms in compiled files.** `loial check` knows what each declaration rests on, because Lean has just made it. A build
has to find out for all files of the project, whoever has built them. Its answer has to be the one of `#print axioms`.

- For each declaration that others can see, Lean writes the axioms on which it rests into the compiled file, also those that come
  through imports, private declarations, and proofs that aren't exported. So for a package's file, reading this list is enough. It is
  done once for each content, and nearly all lists are empty: in Lean and in Mathlib, only marks of Lean's compiler are in them (`lcProof`
  and seven others). These are `unsafe`, so the kernel lets no proof rest on them.
- That the list is there isn't assumed: the worker compares its length with the number of visible declarations. In Lean's library,
  Batteries, and `Mathlib.Algebra` (2,838 files), no entry was missing. For a file without a complete list, and for one whose private
  declarations the project can use through `import all`, the worker finds the axioms from the terms.
- Declarations of a file with `module` that others can't see aren't in the list. In the project's own files, the worker looks at all
  terms for `sorryAx` and for names of package declarations that rest on an additional axiom. That is slow, so the driver first
  searches the bytes for these names. Without any, there is certainly nothing. If one is there, only the terms count.
- A build names the declarations of the project through which it comes in: those that contain `sorry`, declare an axiom, or use
  something of a package that rests on one. What only rests on these isn't named, as they are in files of the project, too. If Lean has
  written down an axiom that no file of the project explains in this way, the declaration that rests on it is named.
- Nothing is left of an `example`. Lean's warning tells of `sorry` there, so the worker keeps the warning on for examples, and a file
  that Lake has built is checked again if its text or its options mention `warn.sorry`.
- `lean` follows the file, so where it checks for a build, that warning can be off. If a worker has sent it the file because of a `sorry`
  that isn't in the text, and nothing was replayed, then a `sorry` is there once `lean` finds no error, and the build names it. For
  other files, a build can't tell. If one has `sorry`, `admit`, `stop`, or `warn.sorry`, or its options have the last, and no message or
  axiom explains that, it doesn't count as proved. Loial writes both into the log of Lake's record, so later builds know it, too.

Until ce88282, builds didn't look at packages, and searched only the last of the three parts of a file with `module`. But a later part
refers to names in an earlier one. The warning in Lean's log still showed that there was a `sorry`, but not if `warn.sorry` was off.

**The last check knows nothing of recordings.** For each error, Lean puts a `sorry` into the term that is marked as its own. If a file
without errors has such a mark in a declaration, or a warning about `sorry` in a command whose text has neither `sorry` nor `admit`, an
error may have been lost on the way, and `lean` checks the file. This comes before anything is written. A macro that contains `sorry`
looks the same and only costs time.

**What counts as changed for `--since`.** Files that aren't Lean files can change what a build says, too. The lakefile and the like change
the inputs of every file, so all of the project's own modules are targets then. A manifest without packages
says nothing, and Lake writes one by itself, so it doesn't count. For `include_str`, the notes of a build say which
files were read. But in CI there are no notes, and they can be about another text. So every module that can read a file by its text, or
through a macro of the project, is a target if any such file has changed. If it is up to date, that costs nothing. Until ce88282, only
Lean files counted, and a build after a change of the lakefile alone said "finished: 0 files".

**Each input is read once.** A record says that Lean has seen a text, so it must be about the bytes that Lean got. Until ce88282, the
driver read a file, and then the worker did, and in the end the driver compared the text with the first one. A file that changed and
changed back in between, as with `git stash` and `git stash pop`, got a record for a text that Lean had never seen, and so did the store.
Now:

- The worker gets the text from the driver and doesn't read the file.
- A `lean` process reads the file itself. Its result counts only if the system says that nobody has written to the file since the driver
  read it: the inode, the size, and the time of the last change of status are the same.
- For `include_str`, the worker hashes the text that Lean has put into the term.
- Compiled imports are read by the worker, while their hashes are in the records. If the record of an import was written again since the
  build has seen it, the file fails. Loial's own builds of a project wait for each other, so that takes a `lake build` at the same time.
- The lakefiles are read by Lake. If one is written meanwhile, the answer doesn't count.

**Declarations that use each other.** An inductive type and its constructors do, and so do those of a `mutual` block. A search that comes back
to a name that it hasn't finished doesn't know yet what that one rests on. Loial's searches keep nothing for a name until its whole
circle is finished, and all of it gets the same axioms. Lean's own `collectAxioms` keeps what it has by then: with
`inductive T | c1 : P → T | c2 : T`, where `P` contains `sorry`, `#print axioms T.c2` names nothing in 4.36.0, and depending on the order of a
hash table, `#print axioms T` doesn't either. In 4.38.0-rc2, Lean follows circles, too. Lean writes these lists into compiled files. For the visible declarations of a package, Loial
says what they say. The constructor that contains the axiom, and the recursor, have complete lists, and a proof can't get at the axiom without
one of these.

**Private declarations of packages.** A file without `module` has the private declarations of all files below it. Its text can't name them,
but an elaborator can. What Lean writes into the project's compiled file covers that, because Lean has the terms there. A file with `module`
gets them only through `import all`, and Loial looks at all terms of such a package file.

**Files with the same module name.** A module's name has to lead back to the file that a command names. Two libraries of a
project can have different source folders and a module of the same name, and until ce88282, `loial check` and `loial build` read the
file that the name found, which could be the other one. So a false theorem was called checked. Now, a check reads the file that was
named, and a build refuses both, because there is only one place for the compiled file. `lake build` isn't strict here: with two
such libraries as default targets it builds only the first of the two files.

A project and a package that it requires, or two packages, can have the same module, too. Lake builds the module of each, and
refuses an import unless they are the same. Loial took the first. Now it refuses such an import always.

**Names like those of Lean's own modules.** Lean looks for a module in the first folder that has anything with the first part of its
name. If a project has a module `Std.More`, then Lean doesn't find its own modules of `Std` once that one is built, and Lake's build fails.
Loial's worker finds both, so `loial check` accepted such files. Now names that begin with `Init`, `Std`, `Lean`, or `Lake` are refused.

**What Lake's answer about a project depends on.** Loial asks Lake once and keeps the answer. The key has the texts of the project's own
configuration files, `package-overrides.json`, Lake's variables, and the version of Lean in effect. A name of a release in
`lean-toolchain` is enough for the latter if `lean` is that of `elan` and no override is set for the folder. In all other cases, `lean`
is asked each time. Where the packages are, only Lake knows: a package can be in a subfolder of its repository, and its lakefile can
have any name. So the answer itself names these files, and Loial keeps it only as long as their hashes are the same.

**`lean_arguments`.** Lake's key for a file doesn't contain them, because Lake doesn't know them. So Loial's note about each file says
with which ones it was built. A file with others isn't finished. If the project has any, a file without a note isn't either.

**A text that Lean has rejected.** Before Loial rejects a file in which proofs were replayed, it runs all texts. So a rejection always says that
the text doesn't work. The note about the file keeps that, for exactly these inputs, and the record that an earlier replay has left is
deleted, so that Lake builds the file, too. As long as the inputs are the same, no build and no check replays or reuses a proof for it, and
the store isn't asked. Deleting only the recording wouldn't be enough: another worktree can have the same one, and the store the compiled
file.

## Checking while editing

An agent or a person edits one file, asks, reads the answer, and edits again. `loial check FILE` is made for that.

- **A resident process**, started by the first request, keeps what it has read and its workers. The next section says how one process
  serves all project folders. Without that server, each folder has a process of its own, which ends after ten idle minutes.
- **Initializers.** Lean runs those of a module once in a process. So a worker that has imported a module with initializers
  isn't used for another version of it.
- **The edited declaration comes first.** Commands before the edit are kept with their results, as in an editor. Its
  answer comes as soon as it has one, with the time that it took itself and the time that Loial added.
- **The rest of the file** is elaborated again, with the proofs of unchanged theorems from the last version.
- **Imports that aren't up to date are checked first**, at any depth. See "When a result still counts".
- **A file outside of all libraries**, such as a draft in a hidden folder, is checked as if it belonged to the library of the
  project's default target, with the same options. Its module is named after its path. Nothing can import it.
- **The files that import it** are only counted, if they see a change. `--importers` checks them.
- **Never an old answer.** Every request looks at all sources and records again, at the start and at the end. A file is
  read again if its inode, its size, or the time of its last change of status differs, and then its content decides. No
  program can set that time back, unlike the time of the last modification, so an edit that keeps the size and restores
  the time is still seen. What isn't seen is a change below the file system, or a clock that was turned back to the same
  nanosecond. `loial stop` forgets everything that was read. `--fresh` only runs all proofs again.
- **What was read outlasts the process.** Lake's records and hashes are thousands of small files. The process writes down what
  they say, with the same data that tells whether a file has changed (`.lake/build/loial/stamps.json`), and the next one
  starts with it. An entry counts only if the file still has the same data, so an old list does no harm.
- **The count of importers is a hint.** For it, Lake's records are enough, and the compiled files aren't looked for. No
  verdict rests on it.
- **One version per folder.** A process of a new version asks those of other versions to end after their current
  requests. The server also asks the processes that serve only one folder, when a command for that folder first comes in.
- **A check that nobody waits for is stopped**, because the command was ended or the same file was asked for again. While the
  worker loads imports, it can't stop. It is left to finish them, because the next request needs them as well.
- **Three results:** passed, failed, or not checked. A check that was stopped, ran out of time, or lost its worker is "not
  checked". Lean gives no message for a command that is stopped, so nothing of a stopped check is used.
- **`sorry` and additional axioms are always named**, wherever they are among the imports, and such a file is never called
  "checked". Whether they are errors is a choice: they are with `--strict`, or with `strict = true` in the project's `loial.toml`.
  Lake accepts them, and a project with open ends has to be built somehow, so that isn't the default. At first, they were
  always errors.
- **Strictness is a part of the question, not of the results.** What a worker, the store, or the notes say about a file is only
  which axioms it rests on. Each answer decides anew what follows from that. The project's file is read for each request, and a
  command can add strictness, but not remove it. So no earlier request and no other worktree can change an answer.

For agents:

- One command does everything. It starts or finds the process, and notices what has changed. Without a file name, it
  checks what differs from the last commit.
- The output is short, and its form doesn't change. Success is one line with the number of declarations, the proofs that
  were replayed and searched, and the time. A failure has the place, the declaration, Lean's message, and the
  remaining goals. Long ones are cut, with a note on how to see all. `--json` is for programs.
- The exit code is 0 for "checked" and "accepted", 1 for "rejected", and 2 for "not checked", and the output begins with these
  words. "Accepted" means that Lean has no errors, but that something isn't proved.
- Still to come: a message says what to do next: similar names for an unknown one, the missing import, the declaration with `sorry`.

Leaf edits in our library, with a new line at the start of one proof, ten times for each place. The worker had four
threads, on a busy machine, and was asked directly, without the `loial` command. Median and worst in seconds:

| File | Edited theorem | Answer for it | The proof itself | Everything else | Whole file |
|---|---|--:|--:|--:|--:|
| 159 lines | first | 1.50 / 1.96 | 1.45 / 1.92 | 0.05 / 0.06 | 1.68 / 2.11 |
| | last | 1.88 / 2.57 | 1.82 / 2.48 | 0.06 / 0.09 | 1.95 / 2.65 |
| 1,518 lines | first | 1.16 / 2.29 | 1.10 / 2.24 | 0.05 / 0.06 | 6.70 / 9.58 |
| | middle | 2.18 / 3.71 | 1.92 / 3.55 | 0.12 / 1.96 | 6.64 / 8.83 |
| | last | 0.66 / 3.36 | 0.49 / 0.56 | 0.15 / 3.26 | 0.94 / 3.66 |

With a whole library of 4,000 files in the folder, Loial's own part was 0.8 to 2.3 s at first. Most of it went to opening
five small files for each module, only to count importers, and to making the plan again. The process now keeps the plan
and compares only the files' metadata. On a file with 4 declarations, one run each, on a busy laptop:

| Request | Whole command | Lean |
|---|--:|--:|
| unchanged | 0.14 to 0.17 s | 0.0 s |
| another valid proof | 1.18 s | 0.9 s |
| a wrong proof | 0.72 s | 0.6 s |
| the old text again | 0.36 s | 0.0 s |

After these requests, the worker had 0.46 GB of its own. A further 1.4 GB were Mathlib's compiled files, mapped into
memory, which all processes share that use the same folder of packages.

The first request after the start took 8 to 13 s with this library. About 2 s of it are Loial reading records, and the
worker needs the rest to load Mathlib. For the two files of the first table, it took 4.7 s
and 10.6 s, and one run of Lean over the whole file took 3.6 s and 17.1 s.

**The first check of a new process** reads the compiled files of about 5,000 modules, in up to five parts each. One after the
other, that was most of its time. Now the worker reads them side by side: first those of the packages, whose places the
driver knows, and then what these import. While Lean runs the initializers, another thread reviews what state they create.
In 12 pairs of runs that alternated between both versions, on a machine that was busy with other work, the first check of a
file with 135 lines took 12.9 s before and 7.0 s after this change and the list of records above (medians). Both used the
same processor time, 7.8 and 7.7 s. `.lake/build/loial/checks.jsonl` has the parts of every check.

## First contact

Someone who tries Loial has a project that `lake new` or a Mathlib template has made, and knows nothing of this page.

- **Programs.** The default target of a project from `lake new` can be a program. For Lake, its main file is a library with
  one module that nothing can import. Loial builds that file and what it imports, and says that `lake build` links the
  program. If some other file imports the main file, it is refused, as Lake would do in a clean folder.
- **An unsupported version of Lean** is refused before Lean or Lake is asked anything. `elan` would first download that version,
  and the worker would fail with pages of errors.
- **No files is an error.** A build of default targets without any file would otherwise end with "finished".
- **Without a commit**, `loial check` takes all Lean files that Git doesn't ignore. Outside of a Git repository, it asks for names.
- **Places for sockets.** The system refuses long paths of sockets. If the folder for temporary files has one, the sockets
  are in `/tmp`, in a folder whose name has a hash of the other path. At first, they were in the same place as those of commands
  that have their temporary files in `/tmp`, so `loial stop --all` in a test ended the server of the user's own work.

## Versions of Lean

Loial supports a list of versions, and refuses all others, also a new patch release, a nightly, and another release candidate, with
a message that names the list. It calls internal functions of Lean, and that the worker can be compiled doesn't show that they
still mean the same. A version gets into the list when all tests have passed with a worker for it. What differs for the worker is in
`Versions.lean`, and for the driver in `interface.rs`.

**4.37** no longer makes one table of all constants for an import. Each compiled file has a table of its own, and a tree of modules
finds a name's module when somebody asks for it. So a state that grows gets a new tree over all of its modules: that takes a step for
each module, and not for each constant. If two modules declare the same name, the first one in the file's order of imports counts, so
the tree gets the modules in that order, whatever their numbers are, and conflicts are looked for in the same order. Two other changes
matter for a state that grows:

- Extensions for instances and `simp` keep a summary of each module in its compiled file, and look at the entries only when a search gets
  there. The summaries have numbers of modules in them, and their order decides which lemma comes first. Such an extension is therefore
  made anew for each state, from a list of the modules in the file's order. That is cheap, because it only collects summaries.
- The syntax of imports is parsed into tables on demand, by functions that keep the environment that they were made for. So the parser's
  extension is also made anew.

**4.38** changes what can be known about imports.

- *Axioms* are no longer written into compiled files. `#print axioms` in a file with `module` starts another process that imports the same
  with all proofs, and remembers its answers by the names of the imports. In a worker, a later version of an import would get the
  answer for an earlier one. The worker has the files itself, so it looks there, and says the same with the same words.
  For what isn't proved, Loial reads those files of packages as a whole that declare an axiom, or have the name of `sorry` or of
  something that rests on an axiom in their bytes. Otherwise nothing in a file can rest on one. That is done once for each file. What
  Lake's own modules declare isn't looked at: they have axioms about types in lakefiles, and only files that import `Lake` see them.
- *Bytes* are a third kind of literal. Fingerprints and recorded proofs have a form of their own for them. The worker is written so that it
  can't be compiled when Lean adds a fourth.
- *`native_decide`* is an error unless the option `trustEvalAsAxioms` is set. The proof names an axiom that is made for it, and such a proof
  is never recorded, so there is none that could be replayed without the option.
- *`meta.restrict`* keeps the files of a library from running their own code. Lean sets it for the rest of a process, so a process that has
  had such a file refuses others.
- *Code of imports* is loaded for each file, also if it isn't imported for macros. Lake's records name it as `imports (leanir)`, and Loial
  computes the same.

Since 4.36, Lake can leave the generation of code to a second program (`compiler.postponeCompile`). The compiled files are then made in
another way, and Loial leaves such libraries to Lake.

## Settings

A machine has `settings.toml`, and a project can have `loial.toml`. They were JSON files at first. TOML has comments, and its tables say
what a name belongs to. A unit is a part of the value, so that no name has to end in `_megabytes`, and nobody has to know which one counts.

- **Nothing is ignored.** An unknown table or name is an error with the file, the line, and the nearest name, and so are a wrong type and
  a missing or unknown unit. The JSON files were read name by name, so a wrong name had no effect, and nobody heard of it.
- **One table in the code** (`machine_settings.rs`) has each name with its kind, its default, and its meaning. Reading, messages, and
  `loial settings` all use it, and a test compares it with the example in usage.md. Another one reads back what is printed.
- **One limit on memory**, `memory`, with and without a server. Before, there were two names of which only one counted.
- The old JSON files aren't read, but if there is one and no new file, the error has its content in the new form.
- Two settings are gone. `busy_workers` limited how many projects checked at once, and `run_with` named a command that starts the worker,
  for machines that limit how much runs. The server's limit on cores does both, and nothing used them.
- `max_per_worker` isn't called `max_count`, because there can be more than one worker, and each has as many.

## One process for all worktrees

One process, the server, answers for all worktrees of a user. Two things are the reason: what the worktrees have in common is in memory
once, and there is one limit on cores for everything. `enabled = false` in the table `[server]` of the settings of the machine, or
`LOIAL_SERVER=off`, leads to one process for each folder.

**Nobody depends on the server.** If it can't be used, the command does the same work itself, with the same code and a worker of its own,
and says so in one line with the reason. A verdict or a mistake in the settings that the server reports isn't such a reason.

- **It can't start:** the folder for sockets can't be written or isn't private, or the system doesn't allow sockets. The command looks
  whether the process that it has started is still there, so it doesn't wait for one that has ended.
- **It doesn't answer:** the server says at once that it has heard a request. After 10 s without that, the command goes on alone. Without
  this first answer, a server that stands still would look the same as one that works for a long time.
- **It ends in the middle.** Nothing of an incomplete answer counts, and the command begins anew.
- **It can write less than the command**, for example because it was started in a sandbox. It tries that before it begins.
- A path that is too long for a socket (about 100 bytes) isn't an error: then the sockets are in `/tmp`, with the same check that the folder
  belongs to the user and that nobody else can open it.

A full build that can't reach the server keeps to its own `-j`. Such commands don't know of each other, so together they can use more
than the limit on cores. `crates/loial/tests/alone.rs` has these cases.

**Workers for checks.** At most two workers do the checks of all worktrees. Each serves one worktree at a time, because the
working directory belongs to a process, and because Lean knows modules by their names. A second one starts only if the first is
busy. A check of one file comes before checks of several, which let it pass between two files. Among equal ones, the worktree whose
last turn was the earliest comes first. If both workers are free, a worktree gets the one that served it last.

**How two worktrees are kept apart.** In both, the same name can stand for another module.

- What a worker knows by content stays: compiled files by the hashes of their parts, versions that a worker has made by a number
  that no other version of the process has, and the states made from these. A state fits only if each of its modules has the same
  name and the same content as the file's import.
- What it knows by the name of a module of the project is replaced as a whole when the worktree changes, together with the working
  directory. The new tables have places of their own, so that nothing from before can still write into them.
- **Nothing of an earlier check runs anymore when a worker turns to another worktree.** A check that is stopped, by its time limit or
  because nobody waits for it, only answers when all of its tasks have ended. If that takes more than 3 s, the worker is ended. At
  first, the answer came at once, and an elaborator that was still running then wrote a file into the other worktree. The price is a new
  worker, 5 to 11 s with our library, after a stopped check whose tactic doesn't notice in time that it is to stop.
- An open file belongs to its worktree. For it to count, the header, the options, the content of all imports, and the files read by
  `include_str` have to be the same, as before.
- Modules of packages count by name. So worktrees share a worker only if they use the same folders of packages, and if every module
  that the worker has read has the same record in both.
- Lean runs an initializer once for each name of a module. If another version was initialized, the worker refuses the file. The
  worktree then gets another worker, and the pool remembers that these two don't fit.

What the kernel checks doesn't change. `crates/loial/tests/worktrees.rs` has two worktrees with the same names that differ in a
lemma, a wrong proof, the `simp` set, a notation, an attribute, an instance, a function that a macro uses, an option, an included
file, the working directory, an initializer, and a removed file. They take turns on one worker, and each verdict has to be that of a
clean build by Lake. With the separation taken out, 10 of
the first 14 tests fail. Two more leave a check in the middle, and fail without the wait.

**`loial check --fresh` has a process of its own**, which no other worktree uses. It ends after `keep_for`. `loial build` without
files runs by itself, as before, and `loial build FILE` runs in the server with a worker for each worktree.

Measured with two real versions of our library, in which 1,033 of 12,107 compiled files differ. Each edit was checked in both ways,
one after the other, with three edits in a row for each worktree. Medians:

| Files edited in each worktree | Workers | First edit after a change of worktree | Further edits | Most private memory |
|---|---|--:|--:|--:|
| 1 | one for both | 0.37 s | 0.56 s | 0.68 GB |
| 1 | one for each | 0.37 s | 0.56 s | 1.04 GB |
| 2 | one for both | 1.39 s | 1.44 s | 1.16 GB |
| 2 | one for each | 1.71 s | 1.40 s | 1.59 GB |
| 3 | one for both | 1.77 s | 0.99 s | 1.42 GB |
| 3 | one for each | 1.01 s | 0.99 s | 1.74 GB |

With three files in each, that worker had to open a file again, because it kept only four. Since then, the number of open files and
of kept states follows the memory (see below). The same comparison with three files in each, later and on a busy machine, where all times
are longer: 1.85 s for the first edit after a change of worktree and 1.31 GB with one worker, 1.94 s and 1.71 GB with two. With more open
files but still only four states, it had been 2.49 s against 1.89 s. At first, each change of worktree cost 0.3 s
more: the worker computed the same facts about thousands of modules of packages again. Now it knows these by content.

**One limit on cores.** `cores` in the table `[limits]` of the settings of the machine is the number for everything that Loial runs for the user: checks and
builds of all worktrees. By default, it is one less than the machine has. `-j` is still the limit of one command.

- One server keeps the account, whichever version it has. Each check and each build connects to it, and says how many cores it
  could use at most and which processes work for it. The answer is how many threads it may have, again whenever that changes. If the
  connection ends, its cores are free, also after a crash. If the server ends, a build goes on with its own `-j`, and looks for
  another one five times a second.
- **Threads are counted, not files.** Lean checks the proofs of a file side by side, so one file can use every core, and a whole
  build uses only one at times. Every 10 ms, the server asks the system how many threads of each process are running or ready to
  run. The processes of a build are its worker, `lean` processes that it starts, and `loial build` itself. The server counts its own
  threads, too. Lake, which is asked once when a project's configuration has changed, isn't counted, and neither is the building of
  the worker.
- **Shares follow the use.** Everybody has at least one core. Of the rest, checks get what they can use, then builds of chosen
  files, and then builds of everything, those of the same kind in equal parts. Who has used fewer threads than it may in the last
  0.2 s keeps one more than it used, and lends the rest.
- **A share grows only as far as cores are really free**, because a thread can stop only where the next proof or the next piece of
  one begins. A check doesn't wait for that. So after the start of a check, the total can be too high, until each surplus thread
  has reached such a place.
- **With more commands than cores, full builds take turns** of 3 s. The one that has waited longest is the next, so with four builds
  and two cores, each waits for one turn of the others. A thread stops only at the end of its step, so the next build waits for a free
  core, but at most 5 s. A paused build says so. It keeps its worker and its states. Checks never pause.
- If checks and builds of chosen files fill the limit, a full build has a turn after 30 s. One of the builds of chosen files pauses for
  it. **If checks alone fill the limit, the total is one core above it for this turn**, because otherwise the build could wait forever.
- **Files that a separate `lean` process checks can't pause.** Such a process ends its file, and only the next one waits. So during turns, the
  total can be above the limit, by one process for each paused build and for as long as its file takes. Three builds with nothing
  but such files, at a limit of 1, used 1.35 cores on average and at most 1.7 over any 5 seconds, on a busy machine (later, with 4.35.0, 1.9). Their files took
  a few seconds each; longer ones would overlap for longer. Stopping these processes with signals was rejected: whatever they hold would stay held.
- A share counts as told only after the whole line was written. Otherwise, the connection ends, and the build connects again and hears its
  share anew. Until it knows that there is no server anymore, it goes on with the last one.
- A change of the settings file counts within a second or a few, for the server and for builds that run. If the file has a mistake, the
  earlier settings go on to count.
- A paused build keeps the lock of its folder. Only another build of the same folder waits for that, and it would wait for the end of
  the first one anyway. Checks don't use this lock.

`crates/loial/tests/cores.rs` counts from outside, every 5 ms, and samples the processor time of all processes. Measured on a quiet
machine, in threads and cores over any 5 seconds, except for the last two rows, which had other work beside them:

| Commands | Limit | Most cores | Most threads that ran or were ready to run | Longest time above the limit, in threads |
|---|--:|--:|--:|--:|
| 2 builds | 3 | 3.0 | 3.5 | 0.10 s |
| 2 builds and a check | 3 | 2.9 | 3.5 | 0.08 s |
| 3 builds and a check | 4 | 4.0 | 4.7 | 0.14 s |
| 4 builds and a check | 4 | 3.9 | 5.8 | 0.22 s |
| 4 builds | 2 | 2.0 | 3.7 | 0.18 s |

So there can be more threads than cores for a moment: when one wakes another and then waits itself, both count. The median of these
moments is 7 ms, and the processor time shows that they don't add up to more cores. The tests fail if the processor time is more than
0.3 cores above the limit, or if less than 70% of the limit is used. Counting threads for the second question was a mistake: it hid
that each build left one core alone, because the thread that counted took itself for work.

The second bound needs a quiet machine. With other work beside them (load 18 to 25), the same tests failed because the commands got too
little: at most 2.6 cores of 4, 2.1 of 3, and 1.6 of 2. They had at most 5.0, 3.6, and 3.1 threads that ran or were ready to run, so
about as many as in the table or fewer. But single moments above the limit were longer, up to 0.64 s.

Considered instead: files with locks, as for the memory of builds. They would need no server, but everybody would have to count
everybody's threads, and nobody could make sure that one has stopped before another one starts.

**One limit on memory.** `memory` in the table `[limits]` of the settings of the machine is the number for builds, workers for checks, idle workers, and
the server together. By default, it is half of the machine's memory. Speed comes first: what
saves time is kept as long as there is room. With a low limit, everything still finishes, only later.

- The server takes part in the account that builds keep in locked files (see "One limit for all builds" below), with its own memory and
  that of its workers. A build that could check another file if it had more memory says so there. Each second, the server compares.
- If it is too much, the server gives back, one step at a time, until it fits: the states and open files of idle workers, and then
  the idle workers. A build, also a paused one, drops the states that no running file needs. Then it checks fewer files at once.
- **How many files a worker for checks keeps open** follows from what is left, at 250 MB for each file, between 1 and `max_per_worker` (16 by default). It keeps as
  many states. One worker has at most a third of the limit, so that the other one and builds have room.
- **Nothing is refused or waits** because of an estimate. One file always runs, whatever it needs. If it needs more than the limit, the
  output says so. So the limit isn't a guarantee: it is exceeded by what single files need.
- **If the system is short of memory**, Loial gives back even below its limit. macOS says so in `kern.memorystatus_vm_pressure_level`, and
  Linux in `/proc/pressure/memory`. At the first level, idle workers forget their states after 30 s, and builds have three quarters of their
  limit. At the second, idle workers end after 30 s, and builds go on with one file at a time in most cases.

It costs time when something that was given back is needed again: 2 to 3 s for the states of a worker, and up to 11 s for a new worker.
`crates/loial/tests/memory.rs` runs builds and checks with a limit of 50 MB, less than any worker needs, and with each of the two levels, which a
variable stands in for. Real pressure wasn't tested. It isn't measured yet how much slower builds of a large library are with a low limit.

**The server stays for four hours** without any request (`stop_after_idle`). After six open files in two worktrees of our library and a
rest, the server had 0.11 GB and its worker 0.69 GB. So the worker is what costs, and it ends after 30 minutes. In 33 hours of checks in
seven worktrees, there were 5 pauses of more than 10 minutes, and 2 of more than 30. The server also ends when its program is replaced, which
it looks for each second, and with `loial stop --all`.

## Building chosen files

`loial build FILE` and `loial build --since COMMIT` go through the same resident process, which has a second worker for them.
That worker keeps Mathlib and the states of the last files, so a changed proof costs little more than running that file
again with its other proofs replayed. A build of everything, or one with `--importers`, runs on its own: it can need all the
memory that a build may have.

**What is kept** is only a matter of speed. Each request compares the metadata of all sources and records with those from
the last time, reads what has changed, and computes Lake's hashes from that. The worker names each module of the project
together with its version: a hash of what it was made from, and one of its files. If either changes, whoever has built it,
the module is read again, and states that contain another version aren't used.

**The worker is replaced** if anything changes that is fixed when it starts: its own program, the version of Lean, the
lakefile, the manifest, the options, the number of cores, or a compiled file of a package that it has read. It is also
replaced for a file that it refuses, for example because a module with an initializer has another version now, and after a
request that nobody waits for anymore.

**Memory.** While nothing runs, the two workers of a folder together have no more than `memory_per_worktree` (2 GB by default), not
counting mapped files. Otherwise, one of them is ended.
Three processes for three folders with the same packages, each after two small builds, had 0.50, 0.58, and 0.57 GB of
their own, and shared 1.4 GB of mapped files.

**Workers without work rest.** After three minutes without a request (`keep_for`), a worker forgets what only saves time: the
states of the last files, their commands, and the checkpoints of extensions. It stays, with Mathlib, so the next check doesn't start
a new process. In 21 minutes with several lanes at work, idle workers had 2.9 GB of the 4.8 GB of private memory on
average. Of a worker's memory, 0.44 GB are the same always: 0.2 GB of page tables for about 27,000 mapped files, and Mathlib's
state. Ending idle workers earlier would save a little more, but the next check would wait about 11 s.

With the samples of these 21 minutes, all workers together would have had 3.5 GB on average if they rested after one minute,
3.9 GB after two, and 4.2 GB after three. In 24 hours of checks in four worktrees, there were 727 pauses of more than one minute, and
372 of more than three. Each costs 2 to 3 s, so three minutes are the default.

Freeing alone wasn't enough. After a rest, a worker still had 1.03 GB, and the next check brought it down to 0.65 GB. Lean's
allocator gives memory back through the thread that has asked for it, and only when that thread asks for some again. So after
a rest, all threads of the pool allocate a little, and once more a second later, because some of the memory isn't free before.

**Files that are read twice.** A compiled file has a fixed place in memory, so that it can be mapped without changes. If a process
opens it again while it is mapped, the place is taken, and Lean reads it into memory of the process. The search for axioms
opens every new file of the project once, also in a worker that has mapped it already, and never closed any. After a large
merge, that came to all data of the project, about 12 GB in our library, and it stayed until the worker ended. Now these files are
closed at once: the same command needs 1.2 GB instead. Where a worker reads another version of a module that it has, the new
one is still read into its own memory, but these are few.

What stays in addition: the versions of modules that the worker has made or read, and the shared states of a build, which are
permanent.

Measured with eight small files of our library, one after the other, with one thread on a busy laptop:

| | before the rest | after it | the last file again, without a rest | after a rest |
|---|--:|--:|--:|--:|
| worker for checks | 1.06 to 1.11 GB | 0.49 to 0.50 GB | 0.3 s | 2.4 to 3.1 s |
| worker for builds | 0.72 to 0.74 GB | 0.49 to 0.51 GB | 0.4 s | 2.2 s |

**One limit for all builds.** Each build may have `memory_per_build` (6 GB by default), and all builds of a user together
`memory` (half of the machine's memory by default). Each build has a file that it keeps locked, with what it uses.
It may have an equal part of the whole, or more if the others leave more. So a large build gets smaller when others begin, and
grows again when they end. The system unlocks the file when a process ends, however that happens. So a killed build has no
part anymore, and nobody has to find out whether a claim is still good.

A small part never means that a build waits or refuses anything. It checks fewer files at once, and one file can always be
checked. A worker with too much memory rests when it has no file, and is replaced only if that doesn't help and it has
more than 1.2 GB. So with too many builds, the limit is exceeded: each has one worker, and that needs what it needs. A file
that is being checked isn't stopped either, however much it takes. The limit doesn't count `loial check` and idle workers, which
have `memory_per_worktree`.

Measured with two builds side by side, each with one thread and the same 60 changed files of our library, one run for each limit
on a busy laptop. The second run had less competition, so the times don't show that a limit makes a build faster:

| | most memory of both | on average | time |
|---|--:|--:|--:|
| a limit that is never reached | 3.4 GB | 2.6 GB | 465 s |
| 2 GB for both | 2.5 GB | 2.0 GB | 394 s |

Each build with the limit let its worker rest six times, and none was replaced. The limit is exceeded because it is only
looked at between files.

**Many files.** A kept worker is used only if few files are left. For more, a new one with a plan for all of them is better.

One changed proof in our library, with the same single file asked from both tools, on a busy laptop. Loial had 3 threads.
Lake's times are one run each, without the time that it waited for a free slot, and one of them shows how much they vary:

| File | Lake, whole command | Loial, first change | Loial, later changes | Loial's own part |
|---|--:|--:|--:|--:|
| small leaf, 4 declarations | not measured | 4.5 s | 1.1 to 1.2 s | 0.2 s |
| large leaf, 6 recorded blocks | 15.2 s | 22.7 s | 4.8 to 5.2 s | 0.2 to 0.3 s |
| near the bottom, 19 blocks | 6.5 s and 21.0 s | 4.3 s | 1.2 to 1.3 s | 0.2 s |

The first change includes loading Mathlib and searching all proofs of the file, because there were no recordings yet. In the
large leaf, the changed proof alone took 3.4 to 3.7 s.

A test sends 20 requests to one process, with changed proofs, changed definitions below, and errors, and compares the files
with Lake's each time. After `--fresh`, all parts are equal. After a replay, the public part is, so importers aren't built
again. The private part isn't: it has the recorded proofs, and Lean makes no helpers for them. Lean refuses to declare the name of a
helper again, and Loial wouldn't notice that. So if a file declares a name of this form, such as `foo._simp_1_1` or
`foo.match_1`, Loial looks whether something in it or below it was replayed or reused. If so, it builds or checks these files
again without that, and then Lean's verdict holds. The same happens if a file with errors, or one that goes to `lean`, has such
a name anywhere in its text.

**Commands before the first change don't run again.** A process that stays keeps the results of the last two files that it
has built. If the header, the options, the versions of all imports, and the files read by `include_str` are the same, Lean's
own incremental mode takes over all commands before the first changed one. Everything after it runs, with recordings, so
nothing has to decide whether a later command could notice the change. The compiled files have the same bytes as Lake's in a
test that also has a wrong proof in between, another version of an import, and another included file. Two things needed care:
Lean's command line forgets the syntax of finished commands, so it stores no positions for linter warnings, and Loial leaves
them out, too. And the option for this isn't part of a recording's fingerprint, because it changes no proof.

**One process belongs to one environment.** The paths of `lean`, `lake`, and `git`, and the variables of elan, Lake, Lean, and
Loial, are part of its name. Otherwise a process that was started with a wrong `PATH` would go on failing after a correction.

**Files that `lean` checks.** A file that sees initializers with unknown state gets a `lean` process of its own. A
worker finds out only after it has made the state after the imports, so after one refusal, Loial gives all files with
the same state to `lean` without asking. The last lines of a build say how many files that were, and why, because it is
slow and otherwise easy to miss. To judge an initializer, the worker reads its code in the private part of the compiled
file. Lake's setup files don't name that part for packages, and `loial experiment` had passed these lists on, so 96 of
100 files went to `lean`. `loial build` finds the parts itself. A file in which a warning can decide whether it is
accepted, because of `warningAsError` or `#guard_msgs`, goes to `lean`, too, if it sees Mathlib's linters: these keep
what they have found out about classes and instances, and another file can have changed that. For all other files, such
a cache decides only about warnings.

## The experiment

54 files of our library, chosen by a fixed rule: in each chapter, files at even steps of the sorted costs, two files of
statements and three to five of proofs; four shared files; and two of the most expensive below 90 s.
`loial experiment CONFIGURATION RUN standard` checks them with one `lean` process per file, and `... loial` with one
worker. The first run with Loial records, and the next one replays. `loial facts` and `loial report` compare all
declarations, and the content of all entries of extensions. Any difference gives exit code 1.

Four cores, one run each, on a machine with other builds, so the times are provisional:

| | Processor time | Elapsed |
|---|--:|--:|
| `lean`, four files at once | 362 s | 97 s |
| Loial, recording | 235 s | 85 s |
| Loial, replaying | 60 s | 29 s |

- **Without replays, the files are the same as those of Lake, byte for byte**, except for the project's folder, which is in
  files whose text needs it, and for warnings. Lean writes some warnings into the file more than once, and how often can
  change from run to run: in nine runs of plain `lean` on one file, it was 18 once and 16 eight times, with the same 8
  distinct warnings.
- **The order of `extraModUses` was wrong at first.** In 214 of 3,259 files, this list in the private part had another order.
  If several modules give attributes to a theorem, Lean notes them in the order of the file's imports, but a state that was
  made for another file had them in its own order. We checked 48 of these files again after the correction, and all have
  Lake's order. A test has the smallest case.
- **Names with numbers have to be the same, too.** A comparison that numbers such names anew had hidden a mistake: an
  elaborator that stands before Lean's and declines makes Lean go back to the state before it tried macros. Then the next
  names in the same command get other numbers. That changed one file at the bottom of the library, and with it the keys of
  nearly all files above. So Loial's elaborator now calls Lean's in a build, and a test compares every byte.
- With replays, all 796 declarations that have a place in the source say the same, and so does every extension. Lean itself has
  added 1,995 more, such as `match_1` or `foo.eq_1`. With replays there are only 36 of these, because nothing asks for the
  others. They and what extensions say about them, such as `Match.Extension` and `defeqAttr`, are left out of the comparison.
  `extraModUses` can have more entries, as said above. Also left out are messages of linters, the order of
  `extraModUses`, and the numbers of local variables in compiled code. Everything else is compared by content.
- So a replayed file can have another key than one built from its text, and what imports it is built again once.
- All 311 recorded blocks were replayed. Not recorded: 227 blocks outside of plain theorems, and 2 that change an extension.
- Every file but the first ones extended a kept state. With checkpoints, finding the state and extending it took 5.5 s in
  total in one replay and 7.5 s in another on a busier machine, after 14.3 s before. The goal is below 2 s. What is left:
  computing extensions again after the last common checkpoint (3.3 to 4.5 s, `simp` most of all), copying the tables of
  constants (0.9 to 1.2 s), and finding a file's modules (0.7 to 1.0 s).
- The worker had 2.7 to 2.9 GB of private memory at its peak.
- The recordings are large: 45.6 MB for 0.79 MB of source, 11.1 MB with zstd, and 10.7 MB in a Git pack.
  In an earlier run, they lost 4% of their size without the 180 searches below 100 ms, and 40% without those below 1 s,
  but then 22% of the search time came back. So leaving out cheap proofs isn't enough.

## Next steps

1. A way to try a version of Lean that Loial wasn't tested with, for those who ask for it.
2. Installation without a Rust compiler.
3. `loial check`: faster first answers, and messages that say what to do next.
4. What a first search spends its time on, for example Mathlib's tactics that aren't compiled to machine code.
5. Imports, found and written automatically.

## Later ideas

**A smaller build folder.** With the store, worktrees share the blocks of equal files. Before that, one build folder of our library
had 16.6 GB: 8.7 GB for Lake's `setup.json` files (about 1.9 MB per module, the full list of what it sees), 5.6 GB for
`.olean.private`, 1.1 GB for `.olean`, 0.6 GB of C code, and 0.5 GB of the rest. Loial doesn't write setup files. What else we
know about it:

- Lake takes modules from its artifact cache by default. For these it writes no `setup.json` and no `.olean` into the build
  folder, and a trace without inputs.
- `lake build --no-build` compiles nothing, but it can replace files. If a module's key is in Lake's artifact cache with
  another result, Lake takes that one, and then goes on with the keys of the older build. In our library that replaced 332
  modules, and Lake called them up to date. So a test of whether Lake accepts Loial's files needs an empty cache folder
  (`LAKE_CACHE_DIR`), as the tests here have it.
- Open: whether `.olean.private` can be left out. Checking proofs again, `import all`, and `#print axioms` need it.

## Open questions

- **Lean's own tables** can be changed by running code in a file, for example with `run_cmd` and `termElabAttribute.addBuiltin`.
  Loial doesn't notice that. It takes deliberate use of internal functions, and the same is true for the environment of the
  process, such as its current folder.
- Do all of Mathlib's extensions compute the same state when they are extended?
