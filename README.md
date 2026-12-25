# Loial

A build tool for large Lean 4 projects.

**Status: design and first experiments. There is nothing to install yet.**

Lean's standard build starts a new process for every file, and each process loads the file's imports again. In a
project with thousands of files, that adds up to hours of processor time. Proof searches such as `simp` are also
repeated whenever a file is rechecked, although their result is known from the last time.

Loial's goals:

- **Load imports once.** A few long-running Lean processes check many files each. Every file starts from a state that
  has exactly its imports.
- **Recheck only what uses a change.** A new lemma in a file shouldn't rebuild everything that imports the file.
- **Don't repeat a proof search.** Record what `simp`, `grind`, `linarith`, `aesop`, and similar tactics found, and
  replay it. If a recording no longer works, search again and record the new result. On by default.
- **Manage imports.** Find the imports that a file needs, write them into the file, and take the build order from them.
- **Stay compatible.** Write the same compiled files as Lean's standard build, so that both can be used on one project.

Lean's kernel checks every proof, as in a standard build. Loial decides what is checked, when, and where, but never
whether a proof is right.

The design, with its open questions, is in [docs/design.md](docs/design.md).

## License

Apache 2.0. See [LICENSE](LICENSE).
