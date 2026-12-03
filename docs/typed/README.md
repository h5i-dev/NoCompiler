# Typed assembly: implementation documents

| File | What |
| --- | --- |
| [cli.md](cli.md) | verification commands, exit codes, result formats; `safe skeleton`/`annotate`/`verify-text` |
| [syntax.md](syntax.md) | the annotation syntax both checkers read (`#:` comments in ordinary assembly) |
| [checkers.md](checkers.md) | the Rust and Lean type checkers, what Rust exports for Lean, what is trusted |
| [relational.md](relational.md) | the equivalence checker, its soundness theorem, certificates, `verify` |
| [frontend.md](frontend.md) | `nocompiler compile` for C, C++ and Rust |
| [decisions.md](decisions.md) | readings taken where the spec is silent (I…, A64-…), and proposals (P…) |
| [trials.md](trials.md) | musl (RISC-V, AArch64) and the note's functions, compiled and checked |
| [value-tracker.md](value-tracker.md) | functional proofs of copies and fills on top of the type check |

The machine model and trust base are in [../isa/](../isa/README.md). The shared test corpus is
[`tests/typed/corpus/`](../../tests/typed/corpus/README.md).
