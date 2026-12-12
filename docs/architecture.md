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

Lake libraries: `NoCompiler` (default) and the ISA model libraries; tests (`RelTests`, `TypedTests`), `L4Gen` and the benchmark libraries (e.g. `Person`, built per target: `lake build Person.Targets.Function`) are not default targets. Person's whole-program conv theorems were removed: their per-pc dead stack window (`DeadStackJumpHyp`) is context-insensitive, so the hypothesis is false on the current scan data (benchmarks/optimization/person/README.md, "Building").

## Rust crates

Each crate depends only on crates below it (`cargo metadata`, normal dependencies; 21 crates + the
benchmark tools). Two halves share the bottom layers: the analysis/decompiler side (left) and the
verification side (right).

```mermaid
flowchart BT
  core["nocompiler-core: addresses, memory map, byte reader, Arch"]
  types["nocompiler-types: C types, demangling"]
  sleigh["nocompiler-sleigh: SLEIGH specs, decoder"]
  rv["nocompiler-rv: RV64 profile (mirrors lean/isa/rv64), minimal ELF64 reader"]
  logic["nocompiler-logic: integer expressions, Presburger, cutting-plane certificates"]
  proof["nocompiler-proof: run Lean, axiom policy, artifact audit, proof report"]
  format["nocompiler-format: ELF, PE, Mach-O loader"]
  arch["nocompiler-arch: x86, AArch64, A32/T32 decoders"]
  ir["nocompiler-ir: p-code IR, lifting"]
  asm["nocompiler-asm: assembler"]
  analysis["nocompiler-analysis: functions, CFG, xrefs, strings"]
  db["nocompiler-db: signatures"]
  decomp["nocompiler-decomp: decompiler"]
  diff["nocompiler-diff: binary diff"]
  api["nocompiler-api: analysis/decompiler library surface"]
  typed["nocompiler-typed: type language, checker, rv64/a64/thumb, export"]
  rel["nocompiler-rel: relational checker, certificate, symbolic, reorder, deployment, l4 generators"]
  frontend["nocompiler-frontend: C/C++/Rust to typed assembly"]
  cli["nocompiler-cli: the nocompiler command"]
  core --> format
  types --> format
  core --> arch
  sleigh --> arch
  arch --> ir
  sleigh --> ir
  types --> ir
  arch --> asm
  arch --> analysis
  format --> analysis
  arch --> db
  types --> db
  ir --> decomp
  analysis --> diff
  db --> diff
  analysis --> api
  decomp --> api
  db --> api
  ir --> api
  format --> api
  core --> typed
  rv --> typed
  logic --> typed
  proof --> typed
  typed --> rel
  logic --> rel
  proof --> rel
  rv --> rel
  arch --> rel
  ir --> rel
  typed --> frontend
  format --> frontend
  logic --> frontend
  proof --> frontend
  api --> cli
  rel --> cli
  frontend --> cli
  diff --> cli
  asm --> cli
```

(Edges to `nocompiler-core`/`-types` are drawn only where they are a crate's only link to them; `nocompiler-cli`
depends on most crates directly, only its main ones are drawn.) Not in the graph, no workspace dependencies: `nocompiler-audit` (CI lint of the public
theorems' hypotheses, docs/audit/statements.toml), `nocompiler-negatives` (negative-case runner),
`nocompiler-sla` (.sla codec; only its tests use nocompiler-sleigh), the benchmark tools.

Rules the crates keep:

- **Rel above Typed**, as in Lean (Rel/Checker/TypedPointView, Rel/Replacement import Typed): a
  relational proof uses typed regions and typed point facts; the typed checker never needs rel.
- Lean running and the axiom policy are `nocompiler-proof`; integer arithmetic is `nocompiler-logic`.
  Nothing reaches them through `nocompiler-typed` (no re-exports).
- `nocompiler-logic::integer` has two sides on purpose: the exact side (`expression`, `constraint`,
  `presburger`, `certificate`) mirrors Lean `NoCompiler.Logic` definition for definition (its output is
  compared with Lean's, byte for byte); `checked` is the typed checker's own `i128` decision procedure
  (Omega test with budgets; an overflow can only reject).
- One enum for the verified ISAs: `nocompiler_typed::target::Target` (rel's certificate parser uses it).
  `nocompiler_core::Arch` is the analysis side's (every decodable architecture, SLEIGH included).
- One minimal ELF64 reader on the verification side: `nocompiler_rv::elf` (sections, symbols, program
  headers). `nocompiler-format` is the full loader of the analysis side.
- Upward edges only as dev-dependencies (tests): `nocompiler-ir`, `-db`, `-decomp` tests load
  fixtures through `nocompiler-analysis` / `nocompiler-api`; `nocompiler-sla` tests compile specs with
  `nocompiler-sleigh`.

## Rust and Lean

The Rust checkers produce what the Lean checkers re-check; neither trusts the other's search.

| Concept | Rust | Lean |
| --- | --- | --- |
| type language | `nocompiler_typed::language` (syntax, sig) | `NoCompiler.Typed` (Language) |
| typed checker (shared parts) | `nocompiler_typed::checker` (cfg, point, transfer, program, diagnostic) | `NoCompiler.Typed.Checker.State`, `NoCompiler.Typed.Checker.Call` (RV64: `NoCompiler.ISA.RV64.Typed.Checker`) |
| per-ISA typed checkers | `nocompiler_typed::{rv64, a64, thumb}` | `NoCompiler.ISA.<ISA>.Typed` |
| integer arithmetic, Presburger, certificates | `nocompiler_logic::integer::{expression, constraint, presburger, certificate}`; typed's solver `integer::checked` | `NoCompiler.Logic.Integer.*`, `NoCompiler.Logic.Certificate` |
| relational certificates | `nocompiler_rel::certificate` | `NoCompiler.Rel.Certificate` |
| symbolic terms, normaliser, table queries | `nocompiler_rel::symbolic::{term, arithmetic, decision}` | `NoCompiler.Rel.Symbolic.{Term, Arithmetic, Decision}` |
| reorder explorer, loop summaries | `nocompiler_rel::reorder`, `reorder::summary::{sum, map}` | `NoCompiler.Rel.Reorder`, `NoCompiler.Rel.Summary` |
| ELF, binding of code images, placement-independent scans | `nocompiler_rel::deployment::{elf, image, analysis}` | `NoCompiler.Deployment` |
| replacement theorem generators | `nocompiler_rel::l4gen`, `l4multi` (= `replacement::{generate, multi}`) | `NoCompiler.Rel.Replacement`, `NoCompiler.Deployment` |
| running Lean, axiom policy, artifact audit | `nocompiler-proof` | `#print axioms`, `NativeGuard` |
| statement audit (CI) | `nocompiler-audit` | docs/audit/statements.toml |

Generated Lean (records, certificates, replay data, l4 instances) is written by the Rust side and checked by the Lean side; regenerating it from the recorded commands must give the committed files (`scripts/ci/regen-check.sh`).
