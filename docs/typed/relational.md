# Functional equivalence of two functions (the relational checker)

The type checker proves one function safe (`Meets`). The relational checker proves that two
functions, an original and a rewrite of it, compute the same thing. Both work on decoded machine
code and trust neither the assembler, the compiler, nor whoever wrote the rewrite.

| | RISC-V (RV64) | AArch64 |
|---|---|---|
| Lean | `lean/NoCompiler/Rel/` | `lean/NoCompiler/A64/Rel/`, generic checker `Rel/Gen/` |
| Tests | `lean/RelTests/`, `crates/nocompiler-rel/tests/` | `tests/a64*.sh`, `lean/RelTests/A64Basic.lean` |
| Examples | `examples/rel/` | `examples/rel/a64/` |

Driver: `nocompiler equiv prove` (same CLI as `nocompiler-rel prove`, `crates/nocompiler-rel/src/prove.rs`).

## What is proved

Trusted, to read: `Rel/Spec.lean`.

```lean
-- a finished run of the code image c inside the region D, from s to the first state outside D
inductive Run (c : Code) (D : Dom) : State → State → Prop

-- what the caller of a call entered in s0 can tell apart
def Obs.Eq (o : Obs) (s0 sL sR : State) : Prop :=
  sL.pc = sR.pc ∧ sL.exit = sR.exit ∧ sL.trace = sR.trace ∧
    (∀ r ∈ o.outs, sL.reg r = sR.reg r) ∧
    (∀ x, ¬ (Spec.stackRegion s0 o.zone).mem x → sL.mem x = sR.mem x)

def PartialEquiv cL DL eL cR DR eR pre o : Prop :=
  ∀ s sL sR, s.pc = eL → RelEntry DL DR s → pre s →
    Run cL DL s sL → Run cR DR (s.setPc eR) sR → o.Eq s sL sR
```

Both functions start in the same state (only the pc differs). The observation is the return pc,
process exit and trace, the result registers `outs`, and all memory except the `zone` bytes
below the entry `sp`. Other registers, the dead stack and the instruction count may differ.
Callee-saved registers are not in `Obs`, but both `Meets` restore them.

Theorems (axioms `propext`, `Classical.choice`, `Quot.sound`):

* `Rel.check_soundU`: `check … X = true` gives `PartialEquiv` under `X.Pre s ∧ X.Uni … s`, where
  `X.Uni` are unary facts the certificate assumes at its cuts. `Rel.check_sound` is the case
  without them.
* `Rel.equiv_of_meets`: with `Meets` (or any `VerifiedImg`) of both sides, both runs exist and
  terminate, both meet their specifications, and finished runs are observably equal: total
  equivalence. The relational checker never reasons about termination or safety itself.
* `Rel.equiv_of_sig`, `Rel.equiv_of_typed` (`Rel/Point.lean`): the same from the two signatures.
  The certificate's entry facts (`sigPreOk2`) and unary facts (`uniOkWith`) are decided by the
  kernel from the signatures and types, so the only hypotheses are the type checker's entry
  conditions.
* `Rel.equiv_of_sig_left`, `Rel.equiv_of_typed_left`: if the right signature asks no more than
  the left (`sigWeaker`: its inputs among the left's, same capabilities, no larger stack, its
  constraint entailed; `sigWeaker_sound`), equivalence holds on every input of the left
  function, assuming only the left signature. A rewrite cannot be proved equivalent by
  demanding more of its caller.
* Straight-line checkers: `dag_sound`, `dagN_sound`, and with signatures `dag_equiv_of_typed`,
  `dagN_equiv_of_typed` (below). Loop-free code with branches: `bv_equiv` (below).

**Native and kernel proofs.** By default the generated theorems use `native_decide`: the checker,
proved sound in Lean, is compiled and run, so the proof also trusts the Lean compiler (axioms
`Lean.ofReduceBool` / one `…native_decide.ax_…` per use). `--kernel` proves them with
`decide +kernel` (standard axioms only) at a much higher time and memory cost. The generated
module ends with `#print axioms`; the JSON verdict lists them (`"axioms"`).

**Untrusted:** certificates, certificate inference (Lean `Rel/Infer.lean`, `Rel/InferTyped.lean`,
`Rel/Refine.lean`, and the Rust crate), the Presburger and linear-algebra searches, the SMT
solvers, rewrite-lemma matching. A wrong certificate is rejected, never accepted.

## Using it

```sh
cargo build --release -p nocompiler-typed -p nocompiler-rel
(cd lean && lake build NoCompiler)
nocompiler equiv prove examples/rel/sum.s examples/rel/sum_endptr.s            # verdict, seconds
nocompiler equiv prove examples/rel/sum.s examples/rel/sum_endptr.s --prove    # the theorems
nocompiler equiv prove examples/rel/copysum_l.s examples/rel/copysum_r.s \
    --cert examples/rel/copysum.rel --prove                                    # given certificate
nocompiler equiv prove examples/rel/sum.s examples/rel/sum_wrong.s             # why not equal
```

With `--prove` the module states `rel_ok` and `partial_equiv`; when both files carry signatures
the type checker accepts, also `chkL`/`chkR`, `pre_ok`, `uni_ok`, `total_equiv`
(`equiv_of_typed`), and `total_equiv_left` when `sigWeaker` holds.

| option | meaning |
|---|---|
| `LEFT.s[:fn] RIGHT.s[:fn]` | the two functions |
| `--outs a0,a1` | result registers (default `a0`; `''` for `void`) |
| `--sext a0,a1` | arguments that are C `int`s (LP64 sign extension) |
| `--range r:lo:hi` | signed entry range (`--bv`) |
| `--zone N` | dead stack bytes (default: the larger signature `stack`) |
| `--pre TERM` | entry facts (Lean `Tm` term; on AArch64 also text notation) |
| `--cert FILE` | certificate (text notation or Lean `Cert`) instead of inference |
| `--infer lean` | infer in Lean instead of Rust |
| `--kernel` | kernel-only proofs |
| `--paths` | no block-level split |
| `--no-sty`, `--no-cap` | no unary facts from types; no capability separation |
| `--dag`, `--no-dag` | force / skip the straight-line checker |
| `--region REG:OFF:LEN[:ro]` | straight-line regions, overriding the signature's |
| `--lemmas FILE.lem` | rewrite lemmas for the normalizing straight-line checker |
| `--bv` | loop-free code with branches, via `bv_decide` |
| `--target aarch64` | force the target (otherwise from the ELF) |
| `--keep DIR` | keep the generated Lean modules and files |
| `--mem`, `--timeout`, `--safe-secs`, `--sat-secs`, `--bv-secs`, `--lemma-secs` | limits (defaults from `REL_MEM` 4G, `REL_TIMEOUT` 3600 s, `REL_SAFE_SECS` 180, …) |

The driver assembles and links each side with clang and ld.lld, reads the image with the crate's
ELF reader, writes Lean modules as text and runs `lake` one job at a time under the memory cap.
Other subcommands: `nocompiler equiv cert to-text|to-lean|explain FILE` (`src/relcert.rs`,
which also documents the notation), and `nocompiler equiv link FILE.s[:fn] DIR` (prints
`ELF:ENTRY:SIZE`). Output contracts: [cli.md](cli.md).

Which checker runs: straight-line pairs go to the shared-graph checker (untyped pairs always,
typed ones with `--dag` or when both exceed 64 instructions), then to the normalizing one if
`--lemmas` is given; `--bv` selects the branch checker; everything else goes to the general path
checker.

## Certificates

A certificate is the relational counterpart of type annotations: which program points of the two
functions correspond, and what holds between their states there. Given one, the check is local
and takes seconds; inference is the fallback. A rewriter (compiler pass, superoptimiser, language
model, person) should emit it with the rewrite.

```
# examples/rel/copysum.rel: copysum_l ~ copysum_r
cut L .LBB0_1 R .LBB0_1         # program points by label (or label+offset, or 0x… address)
  vars k sum                    # the cut's variables
  L a0 = a0 + 8*a2 - 8*k        # left a0 at the cut; a0 alone is its entry value
  L a1 = a1 + 8*a2 - 8*k
  L a2 = k
  L a3 = sum
  L free a4                     # registers whose value does not matter here
  R a0 = a0 + 8*a2 - 8*k        # every register not given keeps its entry value (checked)
  R a1 = a1 + 8*a2 - 8*k
  R a2 = k
  R a3 = sum
  R free a4 a5
  fact k != 0                   # proved on arrival, assumed after
  fact k <=u a2
```

Other lines: `pre` (entry facts, also facts of every cut), `slot` (a stack slot's value), `uni`
(a unary fact from the type at the point), `k 2 1` (visits per side, for an unrolled loop),
`flags`. The driver adds the signatures' entry facts to `pre` and every cut. AArch64 certificates
name registers `x0` .. `x30`, `sp`.

On rejection the reasons come back in the same notation (which cut, which pair of path ends,
which registers or facts differ), and `cert.txt` holds the certificate tried, the starting point
for editing:

```
cut .LBB0_1~.LBB0_1: left end return, right end return: differing result registers [10];
  x10: left v201 + ld(M1, a1 + 8*a2 - 8*v200)
       right v201 + ld(st8(M1, a0 + 8*a2 - 8*v200, …), a1 + 8*a2 - 8*v200); path [...]
```

(Here `fact k <=u a2` was removed: the right side's reload is not seen to miss its own store.)

## The general path checker (`Rel/Check.lean`, sound by `Rel/Sound.lean`)

**Product program** (`checkSeg`). From the entry, the left side runs every path to a return or a
cut; then for each, the right side runs under the left path's conditions. Paired ends must both
return (results and memory compared) or both reach the two points of one cut (its invariant
established). The same is repeated from every cut. Loops are cut, so every segment is finite.

**Cuts** (`Cut`). A pair of points, the visit count ending a segment on each side (`kL`, `kR`),
and the invariant: each register is a term over the entry registers and the cut's variables,
facts hold, and each side's memory is one common memory with that side's stack slots stored
(`slotsL`/`slotsR`). So `-O0` code, which keeps loop variables in stack slots, can be related to
code that keeps them in registers.

**Symbolic values** (`Rel/Term.lean`, `Rel/Exec.lean`, sound by `Rel/SoundStep.lean`). Terms are
built from the machine's own operations, so a symbolic step builds exactly what the instruction
computes.

**Normal forms** (`Rel/Norm.lean`, value-preserving by `Rel/NormSound.lean`). Terms are compared
syntactically after normalisation:

* linear forms `c + Σ k·a` mod 2^64 for `add`, `sub`, `addi`, constant multiplication, constant
  shifts, `sh1add`–`sh3add`;
* congruence elsewhere: commutative operands sorted, constants folded, identities of
  `and`/`or`/`xor`/shifts, 32-bit operations as sign extensions of the 64-bit form, redundant
  extensions and masks removed;
* comparisons: `slt`/`sltu` are 0/1 of a condition, so `slt t, a, b; bnez t` is `blt a, b`;
  `min`/`max` are conditionals, so they meet the branches computing them;
* loads through stores at a constant distance: contained (shifted, extended) or missed.

**Equality** (`eqUnder`, `memEq`). Two terms are equal if their normal forms are; or after
simplifying under the path (`simpP`, including loads past stores to provably disjoint ranges,
`disjP`); or by the decision procedure; or by cases on a remaining conditional. Memories are
equal when every byte either side stored reads back the same (zone excepted), so `sd` matches two
`sw`s.

**Conditions** (`Rel/Arith.lean`). Path literals become Presburger constraints over the integers
and are refuted by the type checker's procedure (`Typed.Query.decide`). Pure equalities are first
tried by linear algebra mod 2^64 (`decLin`). Disjunctive facts are split. Undecided branches
fork.

**What the kernel runs.** A proof is `decide +kernel` (or `native_decide`) of `check … = true`;
no tactic runs per instance. Searches run beforehand and leave certificates the kernel checks:
the certificate's refutation table (`Cert.table`, each entry proved as its own theorem `tab_i`
and looked up by `checkV`, sound by `checkV_soundU`), and coefficients for `decLin`. Refutations
are shrunk to minimal cores.

**Types at program points** (`Rel/Point.lean`). Every state reached at point `k` satisfies the
type checker's invariant for `tyAt k` (`reach_inv`, reusing the soundness proof's `Fn.runStep`).
`styEntails` decides that a type entails a fact about the entry registers and the current
registers. Cut facts `Cut.uniL`/`uniR` are such facts; the checker assumes them at the start of a
segment, and `uniOkWith` discharges them. Capability separation from the signature lets a load
read through a store to another capability's bytes.

**Block-level certificates** (`Rel/Refine.lean`). Path-by-path checking costs `2^n` paths for `n`
successive branches. `refineCert` splits segments into product nodes, one basic block per edge,
with merged (conditional) invariants. The driver tries it first when the pair has six or more
conditional branches (`--paths` disables it). Houdini still explores path by path, so a loop
whose body has many branches remains expensive.

## Certificate inference

**Rust** (`nocompiler-rel infer`, default):

1. Run both functions concretely from the same random entry states (`emu.rs`; unwritten memory
   reads as a pseudo-random function of its address). Runs with different results are dropped,
   and the first is reported as a counterexample (`# differs on a0=…`) if no certificate results.
2. Cut points: loop heads and other block leaders at ratios 1:1, 2:1, 1:2, kept when every run
   visits them equally often.
3. Each register and zone stack slot at a cut is solved as an affine combination mod 2^64 of the
   entry registers and cut variables (`linalg.rs`); others become variables.
4. Candidate facts (nonzero, unsigned order with arguments and other variables), kept when true
   in every sample. For untyped pairs, facts about the buffers the runs touched become the
   stated precondition; typed pairs use the signatures' bounds instead.

**Lean** (`Rel/Infer.lean`, `--infer lean`): the same plan from symbolic samples at the loop
heads, with entry facts from the signatures (`sigBounds`, kept if `sigEntails`), e.g. power-of-two
argument bounds, `sp ≥ stack`, and that each buffer does not wrap and misses the stack.

Then one Lean run (`pickCert`) adds the signatures' entry facts, drops non-inductive facts
(Houdini), retries with the types' unary facts if needed, and takes the first certificate the
checker accepts. `Rel.explain` reports why a certificate is rejected.

## Straight-line code: the shared graph

Loop-free pairs (e.g. Fiat-Crypto field arithmetic) need no cut points: both sides run
symbolically into one graph of linear forms mod 2^64 over a shared table of operations, with
carries (`sltu`) as atoms and loads resolved through disjoint stores.

```lean
theorem dag_sound  : dagCheck … C = true → PartialEquiv … (RegionsOk C.regions) ⟨C.outs, C.zone⟩
theorem dagN_sound (hrules : ∀ r ∈ C.rules, r.Valid) (h : dagCheckN cL DL eL cR DR eR C = true) :
    PartialEquiv cL DL eL cR DR eR (PreN C) ⟨C.outs, C.zone⟩
```

`RegionsOk`: the declared regions are disjoint where one of a pair is writable. `PreN C` adds
`InputsOk`: the declared input words are within their bounds. `dagCheckN` (`Rel/DagN*.lean`)
adds normal forms for bit-split arithmetic: claimed bounds re-checked by `wfTabN`, carries as
overflow atoms over sorted multisets, the column split of `>>` and `mod 2^k` over sums, folding a
low part back, disjoint `or` as `+`, bound folds, and rewrite rules from the certificate.

**Precondition from the signature.** Regions, separation and input ranges come from the left
function's `#:` signature (`docs/typed/syntax.md`); no new syntax. An input range is a field
`{k: int(f)}` with `0 ≤ f ≤ M` among the `where` facts:

```
#: fn mul25519 [o, a, b, x0, x1, x2, x3, x4, y0, y1, y2, y3, y4]
#:   in     a0: int(o), a1: int(a), a2: int(b)
#:   borrow o ↦ bytes[40] rw
#:   borrow a ↦ bytes[40] ro {0: int(x0), 8: int(x1), 16: int(x2), 24: int(x3), 32: int(x4)}
#:   borrow b ↦ bytes[40] ro {0: int(y0), 8: int(y1), 16: int(y2), 24: int(y3), 32: int(y4)}
#:   where  8 ∣ o, 8 ∣ a, 8 ∣ b,
#:          0 ≤ x0 ≤ 0x1a666666666664, …, 0 ≤ y4 ≤ 0x1a666666666664
#:   stack  80
#:   frame  80 slots 0, 8, 16, 24, 32, 40, 48, 56, 64, 72
```

**Safe and equivalent** (`Rel/DagSig.lean`). For a typed pair, `sigRegions_ok` and
`sigInputs_ok` derive `RegionsOk` and `InputsOk` from `σ.Pre` (a region must lie in a byte
capability based at its register, or in the stack; two read-only inputs may alias), and
`dag_equiv_of_typed` / `dagN_equiv_of_typed` combine both type checks with the graph check into
`total_equiv`. The JSON then says `"proof": "total", "safe": true`; if the rewrite does not
type-check, it falls back to the partial theorem with `"safe": false` and `safe_error`. Regions
given with `--region` carry no permission and are treated as writable.

**Rewrite lemmas** (`--lemmas FILE.lem`). When a needed fact is out of reach (typically products
of shifted operands), state it as a lemma:

```
(lemma mul_pre13
  (vars x y)
  (when (< x 2^58) (< y 2^57))          ; optional side conditions on bounds
  (lhs (mul (* 64 x) (* 128 y)))
  (rhs (* 8192 (mul x y)))
  (proof lean preshift13.lean mul_pre13))
```

Expressions: variables, numbers (`2^k`, `0x…`), `+ - (* K e) shl srl sra`, and `mul mulhu mulh
and or xor`. When the checker builds an operation matching `lhs` and the bounds hold, it builds
`rhs` instead. Each rule needs a Lean proof for a theorem: the named `(proof lean FILE THEOREM)`,
else `bv_decide`, else `omega` (each capped by `REL_MEM` and `REL_LEMMA_SECS`, default 300 s;
no `sorry`, only standard axioms plus `bv_decide`'s). If a lemma stays open, the verdict is
`"accept (checker)"` (no theorem) and `NAME.slots.lean` holds `sorry` slots to fill and name.
With all lemmas proved, the verdict is `"accept"`. `"lemma_proofs"` reports which proved each.
`nocompiler-rel lemmas FILE.lem [--lean-check] [--emit-lean OUT.lean]` checks a lemma file alone.
Example: `examples/rel/lemmas/preshift13.lem`.

**Rust checker** (`nocompiler-rel check`, untrusted, millisecond verdicts while rewriting): the
same graph with the same normal forms (`REL_NO_NORMAL=1` disables them), lemmas, `--sig
FILE.s[:FN]` or `--bound HEX` for input bounds (without a signature, distinct base registers are
taken as disjoint), plus SMT sweeping: random simulation proposes equal pairs and z3 and
Bitwuzla, raced, prove them (`REL_SMT_MAX`, default 16 s; `REL_Z3_BIN`, `REL_BITWUZLA`, `REL_Z3`;
`nocompiler-rel solvers` lists them). A sample on which outputs differ gives "not shown equal" at
once. Debugging: `REL_DEBUG=1`, `REL_DEBUG_DIFF=1`, `REL_SMT_DUMP=DIR`. `nocompiler-rel sig`
prints a signature's regions and ranges as JSON.

## Loop-free code with branches (`Rel/BvEquiv.lean`, `--bv`)

```
nocompiler equiv prove LEFT.s:FN RIGHT.s:FN --outs a0 --bv --sext a0,a1,a2 --range a2:-31:31
```

Each side is explored symbolically (`exploreOut`: per path, the observed registers' terms and the
path condition); every path must return without stores, and no cycle may be closed. `bv_equiv`:
if `PairsAgree pre SL SR` (every pair of paths whose conditions can hold together agrees on the
outputs), the pair is partially equivalent. Each path pair is one theorem proved by `bv_decide`
(`REL_SAT_SECS`, default 300 s), through the evaluator `evp` (`evp_spec`) so nothing deep is
unfolded. `--sext` and `--range` are part of the stated precondition. Axioms: the standard ones,
the `native_decide` of both explorations, one `bv_decide` certificate per pair.

## Replacement proofs (`verify`)

`nocompiler verify` requests an RV64 replacement proof in kernel mode and succeeds only with a
theorem. `RelCheck.verified_replacement` takes the original's `Entry` and typed `Sig.Pre`. The
generated module proves range containment before deriving the candidate's `Entry`, and uses
`sigWeaker_sound` to derive the candidate's precondition with the original valuation and token
footprints. `equiv_of_typed_left` supplies finished executions and agreement of all finished
runs. The candidate also has `Exec` under the original permissions and `Done` under the original
postcondition. The observation covers exit status and trace, return pc, `a0`, declared outputs,
and memory outside the original stack zone; both return contracts preserve callee-saved registers.

The proof is about decoded words from the assembled and linked ELFs. The module checks the typed
descriptors against the selected symbol ranges; the CLI hashes the same bytes and re-checks the
kept ELFs before reporting success. An ELF changed afterwards must be compared by digest with the
reported identity. Whole-program relinking, deployment and loader adequacy are out of scope.

Requirements: two typed RV64 leaf functions with total signatures, and a certificate the
automatic path checker finds and the kernel validates. The candidate may change input bindings
and pure constraints if `sigWeaker` discharges them; capabilities, output witnesses and stack
size must agree structurally. A correct but larger replacement can be rejected by the code-range
condition. `not-established` covers both real differences and limits of the search.

## Limits (RV64)

Rejected: system calls; indirect jumps other than the return through the entry `ra`; calls out
of the region (calls into it are executed through); loads overlapping a store partially or at a
symbolic distance (kept as an opaque term); loops needing a ratio other than 1:1, 2:1, 1:2, or an
invariant not affine in registers and slots; facts outside the candidate comparisons. The
memory-safety checker rejects the P-256 `mulp256` signatures (index-arithmetic overflow), so that
pair is proved only with explicit `--region`s and no safety theorem. Against `-O0`, loops that read an array between their own stack stores are not yet accepted.

## Tests

`crates/nocompiler-rel/tests/`: `fiat.sh` (hand-optimised Fiat-Crypto `mul25519` variants in
`examples/rel/fiat/` against clang `-O3`, plus broken ones; `FIAT_LEAN=1` for theorems),
`tflm.sh` (forward branches, int32 preconditions; `TFLM_LEAN=1`), `relcert.sh` (certificate
text/Lean round trip), and `rust-checks.sh` (fmt, clippy, `cargo test`, and the three suites
without Lean). Budgets: `REL_CASE_SECS` (60 s per case), `REL_LEAN_CASE_SECS` (300 s per Lean
proof), `REL_SUITE_SECS` (300 s, 600 s with Lean).

Lean: `lean/RelTests/Basic.lean` (generated by `lean/scripts/relcases.py`: folding, strength
reduction, spills, if-conversion, store merging, LP64 `int` re-extension, and wrong rewrites
rejected), `SumTotal.lean` (`total_equiv` of `sum` and `sum_endptr`), `Sum.lean`.

## AArch64

`nocompiler equiv prove L.s[:fn] R.s[:fn] --prove`, target from the ELF (`e_machine` 183) or
`--target aarch64`. Statement: `A64/Rel/Spec.lean`, over the ISA-independent
`Core/Equiv.lean`.

**What is proved.** `A64.Rel.PartialEquiv cL DL eL cR DR eR pre o`, over `A64.Step c Perm.top`
(upstream's evaluator, every access allowed): two finished runs from the same state end at the
same pc, with the same status, result registers `o.outs`, AAPCS64 callee-saved registers
(x19–x29, sp), and memory outside the `o.zone` bytes below the entry sp. With both `A64.Meets`
this is total (`A64.Rel.equiv_of_meets`). For typed pairs, `A64.Rel.equiv_of_sig` uses
`A64.Fn.check_sound` of both and `A64.Rel.sigPreOk2`, and also requires `A64.Rel.outsOk σL σR X`:
every output register of either signature is in `X.outs`, and `X.zone` is at most the larger
signature `stack`. The driver adds the signatures' outputs to `outs` whatever `--outs` says, so a
promised result cannot be hidden (`examples/rel/a64/const1.s` vs `const2.s` is rejected). With
`A64.Rel.sigWeaker`, `total_equiv_left` (`A64.Rel.equiv_of_sig_left`, JSON `"proof":
"total-left"`) needs only the left signature.

**How.** The generic checker (`Rel/Gen/`) is the RISC-V checker with the machine (`Mach`) and
symbolic step (`Isa`) as parameters; the RISC-V checker (`Rel/Check.lean`) is separate. Terms,
normal forms, decision procedure, certificates and their text are shared. The AArch64 step
`A64.Rel.step1` is proved against upstream's evaluator class by class (`A64/Rel/Sound*.lean`,
`sym_sound`). Inference is Lean's (`A64.Rel.infer`).

* Flags N, Z, C, V and derived LT, HI, GT live in slots 32–38 as conditions, so `cmp; b.lt` meets
  RISC-V's `blt`; `cset` is a 0/1 word; `csel` is a conditional term. A flag built from conditions
  (after `ccmp`, HI after `adds`) is stored as `b2w c == 1` (`asB`). An unknown flag is rejected
  when read.
* `adc`, `sbc`, `adcs`, `sbcs` (`SoundCarry.lean`) read C as a 0/1 word; the flag-setting forms
  give N, Z and C, leaving V unknown. 64-bit `extr` is a shift pair or rotate; 32-bit `extr` is
  rejected.
* 32-bit operations keep the low word zero-extended. Mask and shift normal forms (shared, in
  `Rel/Norm.lean`) let `-O0` byte/word reloads meet values kept in registers.
* Memory is compared one store footprint at a time (`Rel.Gen.memEq`, `wordEq`), byte by byte only
  if that fails. `--kernel` tables keep only used entries, most used first (`orderByUse`).
* Calls: `bl` (and `blr` to a known address) into the image are executed as part of the
  function; the driver adds reached functions to the domain and their frames to the zone, so
  `-O0` (calls helpers) meets `-O2` (inlines). Calls out of the image are rejected.
* `svc`: the machine steps it by the system-call contract (`A64/Env.lean`), but the symbolic step
  stops there and the path is rejected.
* Without `--zone`, the zone is the larger frame (`sub sp, sp, #N`, pre-indexed `stp`/`str`).
* Not expressible: loops unrolled with a remainder loop (one loop against two); two calls to a
  callee known only through its signature (`A64.MeetsF`).

**Shared-graph checker** (`A64/Rel/Dag*.lean`). Tried first for straight-line code (forward
jumps and in-image calls, no conditional branch), falling back to the general checker.
`dagA_sound : dagCheckA … C = true → A64.Rel.PartialEquiv … (RegionsOk C.regions) ⟨C.outs,
C.zone⟩` (standard axioms); each step agrees with the general checker's (`Agree`, `dStep_agree`).
Table lookups use untrusted hints (`DAGCert.hints`), no hashing in the kernel. Carries are 0/1
words with `ovf` over sorted multisets, so sums in any order meet. Atom bounds (`atomUb`, `wfTab`)
drop masks of one-bit carries. Loads read the latest store at the same address and width, or pass
stores they provably miss. Regions: `--region REG:OFF:LEN[:ro]` with AArch64 names. Not handled
here: calls out of the image, SIMD, FP, one-operand data processing (`clz`, `rev`, …), loops;
there is no `--bv` for AArch64.

**Tests.** `crates/nocompiler-rel/tests/a64.sh` (clang 15 at `-O0`–`-O3`, `-mcpu=neoverse-n1`,
`-mcpu=cortex-a53`, hand rewrites, a typed pair, wrong variants), `a64-fiat.sh` and
`a64-tflm.sh` (`examples/rel/a64/{fiat,tflm}`, regenerated by `examples/rel/a64/gen.sh`),
`lean/RelTests/A64Basic.lean`. Not shown equal: `w25519` against `fast25519`/`sh13` (needs input
ranges or lemmas), `MultiplyByQuantizedMultiplier` `-O0` vs `-O2` (a `csel` on a condition the
left path does not decide). Kernel proof of `sh13` `-O0` vs `-O2` exceeds 12 GB; it is proved
natively.

### Vector registers (NEON) and dot product (`A64/Rel/Vec*.lean`, `SoundVec*.lean`)

The symbolic state holds the 32 vector registers (`VecDefs.lean`): register `vj` takes 17 slots
from 64 on, a layout (lane size 8, 16 or 32; anything else means 64) and up to 16 lanes, each a
word term holding the lane zero-extended (`laneN`). The generic checker carries them as
`Rel.Gen.Mach.xrep`; at entry or a cut a register is unknown, seen as two 64-bit halves. An
instruction reads lanes at its arrangement (`rdL`): small lanes are combined, large ones cut, and
a lane cut from an unsigned load is the load of those bytes, so `ldr q` in 32-bit lanes meets the
scalar `ldr w`. 32-bit lanes drop 32-bit extensions, also in products (`strip32M`), and a
sign-extended unsigned lane load is the signed load, so `smull`/`smlal` meet `ldrsh`/`madd`.

Covered, each proved against upstream's evaluator (or the extension layer's):

- `ldr`/`str`/`ldp`/`stp` of d and q registers (all addressing modes), `ld1`/`st1` of one to four
  registers; a store writes the lanes at the register's layout;
- `and`, `bic`, `orr` (`mov`), `orn`, `eor`, `add`, `sub`, `mul`, `mla`, `mls`;
- `saddl`, `saddw`, `ssubl`, `ssubw`, `smlal`, `smlsl`, `smull`, unsigned forms, and `…2` halves;
- `addv`, `saddlv`, `uaddlv`;
- `dup`, `ins`, `umov`, `smov`, `fmov` between general and vector registers;
- `shl`, `ushr`, `sshr`, `ushll`/`sshll`; `movi` with cmode 1110;
- `SDOT`/`UDOT` from the extension layer (`A64/Ext/Dot.lean`, `vDot`, `SoundVecDot.lean`); the
  driver assembles with `-march=armv8.2-a+dotprod`.

Rejected: saturating, rounding, narrowing and pairwise operations, permutes, table lookups,
`ld2`–`ld4`, other `movi` forms; `ldr s`/`str s`/`ldp` of s registers; `sshr v.4s` against scalar
`asr w` (normal forms differ). Vector registers are not observed (d8–d15 not compared) and cuts
do not carry them, so a loop with a vector accumulator across iterations is rejected; straight-line
kernels and loops that rebuild vector state each iteration are covered. Tests:
`examples/rel/a64/neon` (`neon.c` vector vs scalar, SDOT/UDOT, wrong pairs rejected).

### Floating point (`fpStep`, `A64/Rel/SoundFp.lean`)

A floating-point operation is an uninterpreted function of its operands' bits (`Tm.uf k a b c`,
evaluated via `Env.u`; the generic checker interprets it by `Mach.uf`, assumed by `Sym.sound`).
AArch64's interpretation `fpU` is upstream's operation (`evalFp2Op64`, `evalFp3Op32`,
`evalFpCmp64`, …) with FPCR fixed at 0. The checker knows only that the same operation on equal
operands is equal: pairs with the same FP operations and different integer code (addresses, stack
slots, allocation, scheduling) are checked bit for bit; reordering, contraction (`fmadd` for
`fmul` + `fadd`) or swapped operands are rejected.

Covered: `fadd`, `fsub`, `fmul`, `fdiv`, `fmax`, `fmin`, `fmaxnm`, `fminnm`, `fnmul`; `fmadd`,
`fmsub`, `fnmadd`, `fnmsub`; `fmov` (register, immediate), `fabs`, `fneg`, `fsqrt`, `fcvt`
single/double; `fcmp`/`fcmpe` (flags as 0/1 comparisons, read by `b.mi` and `fcsel`); `fcsel`;
`fcvt{n,p,m,z}{s,u}` to and `scvtf`/`ucvtf` from general registers. FPSR is neither modelled nor
observed. Half precision and vector FP are not covered. Tests: `examples/rel/a64/neon/fp.c`
(`-ffp-contract=off`).
