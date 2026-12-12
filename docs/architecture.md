# Architecture

NoCompiler has two halves. The Lean library states and proves the theorems; its checkers are proved sound, so their acceptance is a theorem. The Rust crates parse, infer and search fast and export what they found to Lean as untrusted hints ([trust.md](trust.md)). This page gives the layers of each half and the direction of their dependencies: a module may depend only on modules in its own layer or below.

## Repository

| Directory | What |
| --- | --- |
| `lean/isa/` | the machine models (decoders, semantics, step relations): trusted |
| `lean/NoCompiler/` | the library: everything proved |
| `lean/{RelTests,TypedTests,L4Gen,Examples}` | Lean tests, `nocompiler-rel l4` output, examples built with the library |
| `crates/` | the Rust crates (below) and the `nocompiler` CLI |
| `examples/` | small user-facing examples: `typed/`, `equivalence/`, `deployment/`, `lean/` |
| `benchmarks/` | evaluations on real programs: `memory-safety/`, `equivalence/`, `optimization/`, `reverse-engineering/` |
| `tests/` | `corpus/` (expected verdicts), `fixtures/` (inputs of crate and Lean tests), `regression/` (checker corner cases and negatives) |
| `docs/`, `scripts/` | documentation; build, CI and benchmark scripts |

## Lean layers

```mermaid
flowchart BT
  isa["lean/isa: ISA models (trusted)"]
  machine["Machine: Word64, memory, permissions, micro-operations, IsaLowering"]
  logic["Logic: integer expressions, Presburger, certificates, bit vectors"]
  core["Core: Reach, Refine, Equiv, composition (any state type)"]
  typed["Typed: Language, Semantics, Interface, Point, PointFacts"]
  rel["Rel: relational spec, symbolic execution, certificates, checker, summaries, reorder, replacement (abstract)"]
  isaAd["ISA/<ISA>/{Lowering, Typed, Rel}: per-ISA instances"]
  dep["Deployment: ELF, binding, patching, Linux, bare metal"]
  users["Person, RelTests, TypedTests, L4Gen, examples"]
  isa --> machine
  machine --> core
  logic --> typed
  core --> typed
  machine --> typed
  typed --> rel
  logic --> rel
  rel --> isaAd
  isa --> isaAd
  isaAd --> dep
  dep --> users
```

Rules the layout keeps:

- `Machine.Word64` and `Machine.Memory.{Basic,Access}` are trusted definitions in `lean/isa/shared/`; the rest of `Machine` is proved.
- Only `ISA/<ISA>/` and `Deployment/` import an ISA model. `Logic`, `Machine`, `Core`, `Typed` and `Rel` are ISA-independent: they reach an ISA only through `IsaLowering` ([soundness.md](implementation/soundness.md)).
- `Core` knows a state type and a transition relation, nothing about machines or checkers.
- A checker's soundness is proved once in `Typed` or `Rel`; an ISA instance proves its lowering and instantiates the theorems ([isa.md](implementation/isa.md)).
- Concrete binaries (ELF parsing, binding, relocation, patching, process start-up) are `Deployment`; the abstract replacement theorem (function equivalence gives program equivalence) is `Rel`.
- Namespaces follow module paths: `NoCompiler.Rel.Symbolic.MicroOp` is in `NoCompiler/Rel/Symbolic/MicroOp/`.

Lake libraries: `NoCompiler` (default) and the ISA model libraries; tests (`RelTests`, `TypedTests`), `L4Gen` and the benchmark libraries (e.g. `Person`, built per target: `lake build Person.Targets.Function`) are not default targets.

## Rust crates

Each crate depends only on crates below it.

```mermaid
flowchart BT
  core["nocompiler-core"]
  types["nocompiler-types"]
  sleigh["nocompiler-sleigh"]
  format["nocompiler-format: ELF, PE, Mach-O"]
  arch["nocompiler-arch: decoders"]
  rv["nocompiler-rv: RV64 assembler/decoder"]
  ir["nocompiler-ir"]
  asm["nocompiler-asm"]
  analysis["nocompiler-analysis: CFG, addresses, liveness"]
  db["nocompiler-db"]
  decomp["nocompiler-decomp"]
  diff["nocompiler-diff"]
  proof["nocompiler-proof: run Lean, audit"]
  typed["nocompiler-typed: typed checker, export"]
  rel["nocompiler-rel: relational checker, certificates, l4"]
  frontend["nocompiler-frontend: C/C++/Rust to typed assembly"]
  api["nocompiler-api"]
  cli["nocompiler-cli: the nocompiler command"]
  core --> types
  core --> format
  types --> format
  sleigh --> arch
  core --> arch
  arch --> ir
  sleigh --> ir
  arch --> asm
  arch --> analysis
  format --> analysis
  arch --> db
  ir --> decomp
  analysis --> diff
  db --> diff
  rv --> typed
  proof --> typed
  typed --> rel
  ir --> rel
  rv --> rel
  typed --> frontend
  format --> frontend
  analysis --> api
  decomp --> api
  db --> api
  ir --> api
  api --> cli
  rel --> cli
  frontend --> cli
  diff --> cli
  asm --> cli
```

Not in the graph: `nocompiler-audit` (statement audit), `nocompiler-negatives` (negative-case runner), `nocompiler-sla`, and the benchmark tools.

## Rust and Lean

The Rust checkers produce what the Lean checkers re-check; neither trusts the other's search.

| Concept | Rust | Lean |
| --- | --- | --- |
| type language, typed checker | `nocompiler-typed` | `NoCompiler.Typed`, `NoCompiler.ISA.<ISA>.Typed` |
| integer arithmetic, Presburger, certificates | `nocompiler-typed` (Presburger), `nocompiler-rel` (cutting planes) | `NoCompiler.Logic` |
| relational checker, certificates, summaries, reorder | `nocompiler-rel` | `NoCompiler.Rel` |
| ELF, binding, replacement on binaries | `nocompiler-rel` (`l4`, deploy), `nocompiler-format` | `NoCompiler.Deployment` |
| running Lean, axiom audit | `nocompiler-proof`, `nocompiler-audit` | `#print axioms`, `NativeGuard` |

Generated Lean (records, certificates, replay data, l4 instances) is written by the Rust side and checked by the Lean side; regenerating it from the recorded commands must give the committed files (`scripts/ci/regen-check.sh`).
