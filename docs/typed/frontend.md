# `nocompiler compile`

`nocompiler compile` builds C, C++ or Rust source for RV64, generates the annotations, and
type-checks the linked machine code with the checker of `nocompiler safe check`. `--prove`
adds the Lean kernel proof. The short Rust guide is
[examples/rust-typed/README.md](../../examples/rust-typed/README.md); decisions cited here are
in [decisions.md](decisions.md).

## Usage

```sh
nocompiler compile foo.c --function foo [--function bar ...] [-o out/] [--prove]
nocompiler compile foo.cpp --function foo -o out/
nocompiler compile --bin my_app --function my_app::foo [--manifest-path Cargo.toml] -o out/
```

The input kind comes from the arguments: a `.c` file is C; a `.cpp`, `.cc` or `.cxx` file is
C++; `--bin` or `--manifest-path` selects a Cargo project. Several C or C++ files are linked
into one LLVM module. Anything else, files together with a Cargo project, or a flag of the
other input kind (`--profile` for a C file, `-I` for Rust) is a usage error. The target is
`riscv64`, the only value `--target` accepts. `safe check`, `equiv` and `verify` take machine
code (assembly or ELF), not source.

Flags common to all inputs:

| Flag | Effect |
| --- | --- |
| `--function F` | function to check: a C name, a Rust path or a compiled instance; repeatable |
| `-o DIR`, `--artifacts DIR` | artifact directory |
| `--prove` | also prove the checked functions in the Lean kernel |
| `--allow-assumptions` | accept `proved_assuming` as success |
| `--entry-contracts FILE` | require each requested function's contract to match a reviewed one |
| `--deployment-elf FILE` | require an existing ELF to match the checked one by SHA-256 |
| `--extern-contracts FILE` | assumed contracts for linked functions outside the checked code |
| `--infer-type-invariants`, `--invariants FILE` | inferred or declared struct length invariants |
| `--no-infer-loops` | generate no loop invariants (signature-only baseline) |
| `--chc-solver Z3` | refine raw-pointer requirements with Horn queries |
| `--noreturn-stack N` | assumed stack of a `noreturn` callee (default 4096) |
| `--no-source-trace`, `--symbolizer` | DWARF source trace in the report |
| `--checker`, `--lean-dir` | checker binary and Lean project |

The checker is `--checker`, else `$NOCOMPILER_TYPED`, else `nocompiler-typed` next to
`nocompiler`, else `nocompiler safe`. Outside a repository checkout, give the built Lean
library with `--lean-dir` or `NOCOMPILER_LEAN_DIR`.

## Output and exit codes

`-o DIR` defaults to `nocompiler-out/` next to the first source file or the `Cargo.toml`.

| File | Content |
| --- | --- |
| `verified.elf` | the linked RV64 ELF the checker read |
| `annotated.s` | the annotated assembly; `nocompiler safe check DIR/annotated.s --image DIR/verified.elf` rechecks it |
| `report.json` | per-function results, assumptions, failure classes, the build record and the ELF's SHA-256 |
| `contracts.s`, `contracts.json`, `entry-contracts.json` | generated contracts and the provenance of each condition |
| `ledger.json` | the checker's ledger |
| `Proof.lean`, `Proof.lean.certs.lean` | with `--prove`: the Lean record and the proof module |

The directory also holds intermediate files (`clang.ll`, `clang.s`, `rustc.s`, `abi.tsv`,
`cargo-build.json`, Cargo's `target/`, ...). An existing directory must be empty or an earlier
output of `compile` (marked by `.nocompiler-compile`); its contents are replaced. Any other
directory is refused.

Stdout has the per-function lines of `safe check` (`f: checked (...)`,
`f: REJECTED FILE:LINE: [rule] ...`), with Rust functions named by their `--function` path,
then `f: not checked [STATUS] (REASON)` for each function that did not reach the checker
(`unsupported`, `entry_contract_mismatch`, ...). With `--prove` a `prove:` line follows.
The artifact directory is printed on stderr.

Exit codes: 0 every requested function checked (with `--prove`: `proved`, or
`proved_assuming` with `--allow-assumptions`); 1 a function was rejected, not checked or not
proved; 2 bad usage; 3 bad input (unreadable source, failed build, checker run without a
verdict).

## What a proof covers

A proof covers the selected functions of `verified.elf`, identified by SHA-256, under:

- **Entry contracts.** Generated contracts state what the caller supplies: buffer
  permissions, alignment, ranges, type invariants and the stack budget. The generator only
  proposes; the checker validates every annotation against the machine code, including that
  each caller can supply its callees' requirements. Whether a generated contract describes
  the public API is for a person to review (see `--entry-contracts`). The frontend rejects a
  provable contradiction among the arithmetic entry conditions; a satisfiable result says
  nothing about whether the caller holds the memory capabilities.
- **External assumptions.** Contracts from `--extern-contracts`, allocator contracts and
  `noreturn` callee contracts are assumed, not checked. A proof that uses any of them is
  `proved_assuming`; `report.json` lists them.
- **Type invariants.** An invariant is required on entry and, for mutable borrows, proved on
  exit. Constructors outside the selection are not checked, so callers are assumed to
  establish it.

Compiler-derived facts (MIR, LLVM IR, Machine IR, DWARF) are never trusted: they only select
candidates that both checkers then verify against the ELF. `--deployment-elf` ties the proof
to a deployed binary; a mismatch stops before Lean runs.

## Toolchain

The frontend is `crates/nocompiler-frontend`, a library linked into `nocompiler`
(`nocompiler compile` calls `nocompiler_frontend::compile`). Building `nocompiler` needs
only stable Rust: the frontend embeds its rustc driver source and builds it at run time with
the pinned nightly (`build.rs`), and loads the toolchain's LLVM at run time (`llvm_ir.rs`).

- Rust input needs nightly-2026-09-17 with `rustc-dev`, `llvm-tools` and the
  `riscv64imac-unknown-none-elf` target.
- C and C++ input needs clang with the RISC-V target.
- The static musl release cannot load LLVM; there `compile` asks you to build from source.

## How annotations are generated

**Register dataflow.** The generator runs a worklist over the reachable RV64 CFG. The state
holds exact affine register and word-memory facts, unsigned intervals, bounds on register
differences, power-of-two congruences and intervals for offsets from an input address. Branches
refine the state on each edge (signed branches when operand signs are known); joins keep
bounds implied on every edge; widening at retreating edges (also in irreducible CFGs) is
followed by two narrowing sweeps. A possibly wrapping add drops the interval bound and keeps
the congruence modulo 2^64. Memory, frame and loop annotations use the stabilized facts.

**Integer arguments.** Integers narrower than 64 bits, including `bool`, get the LP64
register range: extended by their own signedness to 32 bits, then sign-extended. A `u8` is
`0 <= x < 256`. Integer elements may be `MaybeUninit`.

**Loops.** Natural loops come from dominance. The continuing branch predicate is projected
through entry and latch states, including predicates in temporaries and guards before an
unconditional back edge. Fixed affine progress yields a measure; with several back edges,
each latch must preserve the equations and decrease the measure by a positive constant.
Registers changed by inner loops are forgotten for the outer recurrence. A common nonzero
slice length on incoming edges becomes a `join` annotation. When the recurrence proposes
nothing, templates are tried:

- a register that moves by a constant on every back edge and bases every access, kept as
  `base + rem` (descending) or `base + len - rem` (ascending), with its alignment and
  registers at a fixed distance;
- at a join, an address one edge holds as an offset into a slice, kept as `base + offset`,
  `0 <= offset <= len`;
- for a loop that continues while `lo < hi`, `lo = l` and `hi = l + rem` inside the slice,
  with `rem` as the measure.

**Joins over slices.** Where paths consume different prefixes of a slice, the join keeps a
common symbolic prefix, the cursor's stride alignment and the relation to the slice end.
Backward dataflow finds incoming registers used in addresses; a varying address is kept with
a relation to another register when all incoming value pairs lie on one integer line.

**Stack.** `sp` is tracked relative to entry. One fixed nonzero allocation depth is
supported. Aligned direct word accesses use slots; aliased accesses and ranges lent to direct
callees use byte ranges. The stack budget includes selected direct callees and is a
requirement on the caller.

**Raw pointers.** Direct loads, stores and inferred direct callees yield fixed-size or affine
`ro`/`rw` requirements per input register, with actual arguments substituted through direct
calls. Branch bounds on entry values survive overwrites of their registers; unsigned
comparisons survive boolean conjunctions. Of several symbolic endpoints, the one that covers
the others for all nonnegative inputs is used. `--chc-solver` prunes a conditional edge only
when a bounded 64-bit bitvector Horn query returns `unsat`; on timeout or unreadable output
the ordinary CFG is used. Pruned edges are listed as `chc_pruned_edges`.

**Calls that never return.** A linked callee that LLVM marks `noreturn` (rustc's
`panic_bounds_check`, for example) and that has no other contract gets
`extern fn f [] out a0: int where false stack N`. A call to it ends the path (decision I40),
so bounds checks that panic can be proved; the result is `proved_assuming`. If the checked
and assumed functions lie more than 16 KiB apart, the image is relinked with
`--symbol-ordering-file`, callees first, so each final call returns to an address outside
the callee, as the Lean checker requires.

**Type invariants.** `--infer-type-invariants` proposes `0 <= field <= capacity` for every
word field of a struct referent against the struct's only fixed-capacity array (also inside
`MaybeUninit`). Candidates of a mutable borrow whose return obligation fails are dropped and
the rest rechecked until none is refuted (Houdini). Survivors become entry requirements and,
for mutable borrows, exit guarantees. `report.json` lists them under `type_invariants` with
source (`declared` or `candidate`) and the functions that require and preserve them.

## Failure classes

Each function that is not proved has a `failure.class` in `report.json`, built from
structured fields only:

- `unsupported/<code>`: the adapter's reason (`argument`, `result`, `not_found`,
  `internal_linkage`, ...);
- `rejected/<rule>`: the checker's rule;
- `rejected/call-sig/<kind>`: a callee that is `linked_without_contract`, `not_linked` or
  `declared`.

Benchmarks aggregate them as `failure_classes` in `coverage.json`.

## C and C++

Code is built freestanding RV64IMA/LP64 with `-mcmodel=medany`. `-I` and `-D` pass to clang,
`--link FILE` adds an object or archive, and `--extern-contracts FILE` assumes contracts such
as [examples/c-typed/libc.contracts](../../examples/c-typed/libc.contracts). Callees defined
in the module with a supported register ABI are checked with the selection. Selected entries
take up to eight integer or pointer parameters and return an integer or void.

Entry conditions can be written in the source (provenance `source-annotation`):

- `__attribute__((annotate("nocompiler.borrow p 8*n ro")))`, `annotate("nocompiler.align p 8")`;
- `annotate("nocompiler.inband fdt 40 be32@4 total")`: a read-only 40-byte header at `fdt` and
  a read-only body whose length `total` is the big-endian 32-bit field at offset 4. The header
  bytes are fixed at entry and the body is `bytes[16777216*b0 + 65536*b1 + 256*b2 + b3]`;
- `annotate("nocompiler.ensures result = 0 || (fdt <= result && result + len <= fdt + total)")`:
  a return condition over parameters and `result`.

An in-band length is trusted by the contract. For an end-to-end proof, wrap the function in
one with an ordinary `nocompiler.borrow fdt n ro` contract that checks the stored length
against `n` first (decision I43; `scripts/clang-typed-trial/check-inband.sh`).

A pointer to a complete struct borrows an object of that type: DWARF gives its size and
fields (provenance `c-pointee-type`), read-only when LLVM proves no write through it.
`--infer-type-invariants` then applies. The [C benchmark](../../benchmarks/c/README.md)
measures these rules.

## Rust

**Build.** A release build (`--profile`, default `release`) without compressed instructions,
linker relaxation or LTO, with `link-dead-code`. `--features`,
`--all-features`, `--no-default-features`, `--locked` and `--package` pass to Cargo;
`cargo-build.json` records package IDs, features and profiles. A selected function must have
external linkage in the optimized assembly, since LLVM may change an internal function's
calling convention. Dependencies are built without compressed instructions and with one
codegen unit.

**Supported entries.** Integers in one register, thin raw pointers, references to integers and
integer arrays, and slices of those. Slices get the no-wrap
endpoint condition. Raw-pointer requirements are emitted for `unsafe fn` entries; a safe
function taking a raw pointer gets an address without a borrowed region.

**MIR candidates.** The rustc adapter extracts argument-relative effects from optimized MIR:
byte ranges, field writes, initialized words, scalar results and returned sub-slices
(`contracts.json`). It keeps up to four states per block, including pointer–length pairs,
and keeps slice-end relations across wider joins and end-trimming subslices. Summaries of
selected direct callees are substituted at call sites and stabilized by a call-graph
worklist. Moves, drops, unknown effects and calls with an unwind successor invalidate field
facts. Finite sets of function-pointer targets (including linked AUIPC/ADDI addresses)
contribute the union of effects and the intersection of guarantees. `--no-mir-hints` reports
the candidates without using them.

**LLVM candidates.** `--llvm-hints` runs the pinned `llc` on `rustc.ll` and reads the IR and
Machine IR. It adds loop trip counts, return expressions and ranges, stack object ranges, and
affine results through `add`, `sub`, constant `mul`/`shl`, `phi` and word-sized stack slots
(acyclic functions only). `llvm_affine_locations` maps SSA values to registers and stack
slots. If a candidate return contract fails, the original is restored and both checkers rerun
on the same ELF (`llvm_result_fallbacks`).

**Reviewed entry contracts.** Review `entry-contracts.json` and pass it back as
`--entry-contracts FILE`. It must cover exactly the requested paths; requirements and
guarantees are compared, the symbol and frame are not. A difference is
`entry_contract_mismatch`.

**Dependency callees.** A linked callee from a dependency with no contract, a supported
layout and an exported body is checked with the selection, transitively, up to 64
functions (`dependency_callees`; reasons for exclusions in `dependency_callees_unsupported`).

**Collections.** `--invariants FILE.json` maps a type to length fields and backing arrays,
e.g. `{"heapless::vec::VecInner": {"len": "buffer.buffer"}}`. Only mapped fields produce
conditions. Discovery reports candidates whose increment is bounded by the array capacity.

**Allocation.** `--allocator-contracts FILE.json` assumes contracts for linked allocator
symbols, each with a `stack` budget and an optional power-of-two `alignment`:

| Operation | Registers |
| --- | --- |
| `allocate` | byte count in `a0`; nullable pointer returned in `a0` |
| `deallocate` | pointer, original byte count in `a0`, `a1` |
| `reallocate` | old pointer, old count, new count in `a0`–`a2`; null keeps the old allocation |
| `reallocate_nonnull` | as `reallocate`, returns a nonnull replacement |

Release and successful reallocation consume the old capability, so use after free and double
free are rejected. rustc's global allocator shims (and register-move forwarding from them)
are recognized automatically for allocation, zeroed allocation, sized release and
reallocation, with power-of-two alignments up to 64; their stack is `--global-allocator-stack` (default
4096). `Box<T>` of a nonzero-sized integer or integer array gets `take`/`give` ownership
clauses, and fields promised on a returned capability carry into the caller. Results are
`proved_assuming`.

**Static call scope.** `static_call_scope` in the report lists, per entry, selected bodies,
external contracts, linked symbols without either, missing symbols and indirect sites. It
may include calls on infeasible paths; the proof defines the verified scope.

**Limits.** Other allocator types, dynamically sized or zero-sized `Box` pointees,
incomparable symbolic endpoints, indirect-call effects outside a finite target set, general
LLVM SSA mapping and non-affine recurrences are outside the supported subset. Coverage is
measured by [NoCompiler Rust-100](../../benchmarks/rust/README.md)
(`scripts/rust-typed-trial/measure.py`).

**Regression scripts.** `scripts/rust-typed-trial/` has one script per analysis, each run
against a linked RV64 image: `check.sh` (the handwritten `examples/rust-typed/set.rs`
contract and its unchecked control), `check-auto.sh`, `check-mir.sh`,
`check-borrowed-fields.sh`, `check-owned-fields.sh`, `check-llvm-affine.sh`,
`check-compiler-hints.sh`, `check-flow-fixedpoint.sh`, `check-chc.sh Z3`, `check-loops.sh`,
`check-relations.sh`, `check-aggregates.sh` (unmodified `heapless`), and others in the
directory.
