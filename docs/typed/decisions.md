# Typed RISC-V: implementation decisions

The spec is `docs/Tab 1.md` (the design note, "the note") and `docs/健全性の証明.md` ("the
proof"). This file lists where the implementation reads or departs from them. Where the two
differ, the proof wins. Code comments cite the IDs.

## Scope and trust

- **I1 Solver.** The checker has its own decision procedure for quantifier-free Presburger
  arithmetic (`crates/nocompiler-typed/src/presburger.rs`): DNF of the negated goal,
  divisibility as equations with fresh variables, equality elimination, and the Omega test.
  Arithmetic is on `i128`; overflow answers "not proved" (sound). Every query goes to the ledger.
- **I2 The checker is trusted.** Until the Lean-verified checker covers a function, "safe" means
  "accepted by `nocompiler-typed`", and the ledger says `checked`, not `proved`.
- **I3 Structural rules.** The checker checks the proof's S1–S6 on the assembly text:
  - S1: only RV64IM + Zba + Zbb (no C); jumps and branches go to labels of the same function or
    to function entries.
  - S2: loops (I36; `--loops interval` keeps the address-interval rule).
  - S3: `sp` is written only by `addi sp, sp, k`; the first write is the prologue
    `addi sp, sp, -F` (F the declared frame size, a multiple of 16); the depth at each point is 0
    or F; returns and tail calls happen at depth 0.
  - S4: the frame declaration (I8) has non-overlapping 8-byte slots at multiples of 8 and
    address-taken ranges, all in `[0, F)`.
  - S5: the call graph of safe functions has no cycle (across files: I34).
  - S6: static data as in I30 and I32.

## Syntax

- **I4 Annotations** are assembler comments starting with `#:`, so the file assembles unchanged
  with `clang`/`llvm-mc`. The object's `.text` is compared with the checked instructions (I15).
- **I5 ASCII and Unicode.** `↦`/`|->`, `∣`/`|`, `≤`/`<=`, `≥`/`>=`, `≠`/`!=`, `∧`/`&&`/`,` in
  `where`, `∨`/`||`, `¬`/`!`, `⇒`/`=>`, `−`/`-`, `·`/`*`; Greek letters in identifiers. `2^64`
  and other powers of two are literals.

## Signatures and their meaning

- **I6 Exit fields of a borrow.** `{…} -> {…}` gives entry then exit fields; without `->` the
  exit fields are the entry fields.
- **I7 Preserved registers** are `ra`, `sp`, `s0`–`s11`, `gp` and `tp` (matching Lean's
  `Preserved`).
- **I8 Frame declaration.** `frame F slots k1, k2, … addr [o1, l1), …`: the prologue lowers `sp`
  by F; slots are 8-byte save slots at offsets from the lowered `sp`; `addr` ranges become `rw`
  capabilities after the prologue. No clause means F = 0.
- **I9 Exit on `exit`.** `onExit` is `True`: a run ending by `exit` promises nothing more.
- **I10 Tokens in Lean.** A token's footprint is a finite list of regions; its invariant is a
  predicate on (footprint, memory) that depends only on the footprint's bytes. Entry footprints
  are parameters of ⟦σ⟧; returned footprints are existential.
- **I11 Valuation.** Index variables are natural numbers; a valuation is `Nat → Int`; names are
  for display. `int` without an index is a fresh variable.
- **I12 Capability identity.** The return check matches each `borrow` obligation to the
  capability that came from that clause at entry, by identity.
- **I13 Loop heads.** Annotated registers take the annotated types; other registers written in
  the loop (including those a call in it clobbers) become `int`; the rest keep their entry
  expressions. Facts: the entry edge's plus the annotation's `where`. Capabilities: the entry
  edge's. Fields and slots the back edge cannot re-establish are dropped, iterating until stable.
- **I14** Superseded by I30 and I32.
- **I15 Text versus object.** `check --object FILE.o` compares the object's `.text` words (and
  data bytes, I30) with the encodings of the checked instructions, resolving `jal`/call
  relocations from the object's relocation entries.
- **I16 Join.** A join keeps a register's expression when it is syntactically equal (after
  normalisation) on every incoming edge, a fact or capability when every edge has it (by
  identity), and a field when equal on all edges.
- **I17 Syscalls.** `ecall` needs `a7` provably one of 63, 64, 93, 94, with the signatures of I31.
  93/94 have no successor. Registers other than `a0` are unchanged.

## Lean side

- **I18 Byte-wise permissions.** `Perm.canRead`/`canWrite` are byte by byte
  (`∀ i < n, readable (a + i)`); the one-region form is the lemma `canRead_of_covers`.
- **I19 Total and partial meaning.** ⟦σ⟧ is `VerifiedImg c D entry (σ.spec Tok)`. A `partial`
  signature means `Typed.MeetsP` (`VerifiedImgP`: every prefix of every run is safe, and it
  stops only where the exit conditions hold). A total proof gives a partial one (`Meets.toP`).
  A partial signature's back edges need no measure; a non-partial function calls no partial one;
  `Prog.check` admits only non-partial functions.

## Rust checker

- **I20 Access address modulo 2^64.** If the memory rule fails for `a = e_rs + c`, the checker
  retries with `u(a)`, the unsigned representative, which is the actual address. This is needed
  for `bgeu i, n` bounds checks.
- **I21 `call`/`tail` pairs.** `auipc t, %pcrel_hi(f)` + `jalr rd, %pcrel_lo(f)(t)` (built with
  `-mno-relax`) is typed as one call (`rd = ra`) or tail call (`rd = zero`, `t = t1`) of `f`, with
  `t` clobbered. The object comparison checks the pair against the relocation's symbol.
- **I22 The note's `read_sum`.** Its `fail:` jumps back to a label that heads no loop, which S2
  forbids, so the literal example is rejected (`tests/typed/corpus/note_read_sum.s`); with the
  error block before the join it is accepted (`note_read_sum_fwd.s`).
- **I23 Arithmetic rules beyond the note's table** (each only widens what passes):
  - constant folding when every operand is a constant; `lui` is a constant;
  - `xori rd, rs, -1` is `int(−1 − e)`;
  - `andi` with `c = 2^k−1` gives `e = x + 2^k·j`; with `c = −2^k`,
    `x = u(e) − (u(e) mod 2^k)`; with `c = 2^k`, `x = 2^k·bit`; `and` with a constant is `andi`;
  - `slt[i][u]` give `x ∈ {0,1}`, `x = 1 ⇔` the comparison; `min[u]`/`max[u]` give
    `x = u1 ∨ x = u2`; `divu`/`remu` by a constant `c > 0` give `u(e) = c·q + r`;
  - `srai` uses `s(e)`; `slliw`, `mulw` by a constant and `addiw` use the 32-bit rule;
    `add.uw`/`shNadd.uw`/`slli.uw`/`zext.h` use zero-extension facts; `clz`/`ctz`/`cpop` give
    `x ≤ 64` (or 32).
- **I24 Contradictory edges.** A branch edge whose facts are contradictory is not followed. The
  query `Ψ ⊢ ¬cond` runs with a smaller budget; no answer keeps the edge.
- **I25 Conditional capabilities.** `ψ ⇒ c` is used where `Ψ ⊢ ψ` and held unguarded from there.
  At a join with different guards, the guard is their conjunction.
- **I26 Stack default.** No `stack` clause means `stack 0`.
- **I27 Lending.** One held capability may serve several `ro` clauses of a call; a `rw` clause
  served by the same capability as another must be provably disjoint from it. `take` and token
  clauses use a capability exclusively. A clause length that is a bare unknown variable takes the
  length of a held capability with the same base.
- **I28 Loop-head facts on back edges.** The back edge proves θ(fact) for every head fact that
  mentions a head-bound variable, even if the edge inherited the fact (it is about the current
  iteration). Regression test: `neg_loop_inv_back.s`.
- **I29 Bitwise operations.** `and`/`or`/`xor` of two values in {0, 1} are exact; `or`/`xor` with
  a constant `c` are `u(e) + c` when Ψ proves the bits disjoint; the result `x` of `xor a, b`
  remembers `(a, b)`, so `andi x, 2^k − 1` also gives `r = 0 ⇔ a ≡ b (mod 2^k)`.
- **I30 Read-only static data.** Every label in a read-only section (`.rodata*`, `.srodata*`, or
  flags without `w`) is a data symbol with address variable ℓ_sym and the bytes the source gives
  (a symbol reference is an unknown byte). Every function implicitly holds
  `ℓ_sym ↦ bytes[size] ro`, with a field per known aligned 8-byte word, and `align ∣ ℓ_sym`.
  `auipc rd, %pcrel_hi(sym)` gives `int(ℓ_sym − L)`, and a `%pcrel_lo(label)` operand uses that
  auipc's `L`, so the pair yields ℓ_sym exactly. Other relocation operators are rejected. In ⟦σ⟧
  the implicit capability is an ordinary `borrow` clause with ℓ_sym a parameter (see "T on I30").
- **I32 Writable static data through signatures.** Every data symbol has ℓ_sym, written `@sym`,
  with `0 ≤ ℓ_sym`, `ℓ_sym + size ≤ 2^64` and `align ∣ ℓ_sym`. Writable symbols have no implicit
  capability: access needs one from the signature (e.g. `borrow @data ↦ bytes[40] rw`). In ⟦σ⟧,
  `@sym` is the linked address.
- **I33 Review fixes** (regression cases in `tests/typed/corpus/review/`):
  1. Every field a call clause names, on entry or exit, needs `Ψ ⊢ k + 8 ≤ θn` (it lies in the
     lent length); Lean: `Fn.fieldsLent`.
  2. `in` and `out` may not type `zero`, `ra` or `sp`.
  3. Unknown directives are errors. `.p2align`'s fill byte is used in data and refused in code; a
     maximum skip is refused; `.fill` is supported; `.ascii "a", "b"` is a list.
  4. Section flags, when given, decide read-only-ness.
  5. A symbol in an `M` section is usable only if it is exactly one entry-size piece; in `MS`
     never.
- **I34 Whole program (`nocompiler-typed link A.s B.s …`).** Every safe function declared in one
  file must be defined in exactly one file with the identical signature; unsafe/extern
  declarations stay contracts; S5 is checked on all files together. A program is safe when every
  file checks and `link` reports no error.
- **I35 More arithmetic.** The result of `xor a, b` also gets `x = 0 ⇔ 2^64 ∣ a − b`;
  `srliw rd, rs, c` and `srlw` by a constant `c` ≥ 1 give `zext32(e) = 2^c·x + r`, `0 ≤ r < 2^c`.
- **I36 Natural loops** (the default). Back edges go to a dominating label with `inv`; the CFG
  without them must be acyclic. The checker builds an order τ per region of the loop-nesting
  forest and checks: every non-back edge goes up in τ, every loop is a τ-interval, no edge enters
  an interval except at its head. τ is in the export (export.md). `--loops interval` keeps the
  address-interval rule (`#! expect-interval` lines in the corpus). An `inv` on a label that heads
  no loop is a `join` and needs no measure.
- **I37 Witness-free facts.** Recorded facts mention only variables that the state, signature or
  an annotation also mentions: `u(e) = x` is `2^64 ∣ e − x`, the 32-bit rule `2^32 ∣ e − x`, a
  quotient `0 ≤ e − c·q < c`, a remainder `c ∣ e − r, 0 ≤ r < c`. This lets Lean find θ from
  registers. Exception: the single-bit `andi` rule.
- **I38 The `heap` mark.**
  - A `heap` clause is lent only from a held `heap` capability with the same base and length.
  - `TokDef.unit : List Region → Region → Prop` gives the live allocation units of a token,
    from its footprint; the allocator's token is `Heap`. A `heap` capability is valid only if
    its range is a unit of `Heap`.
  - Post has Q5: every unit of `Heap` at entry outside the Pool and the stack is still a unit at
    exit.
  - For Q5 to hold: a `take` clause is never lent from a capability that came from the
    function's own borrows, and every own borrow is still held at a call.
- **I39 Field guarantees across calls.** A field survives a call when it is proved disjoint from
  every write loan. A surviving byte capability takes the fields of each unconditional borrow
  exit clause that lies at a nonnegative constant offset inside it (earlier clauses win at
  duplicate offsets), keeping its identity, origin, guard, mode and heap mark. `give` adds
  capabilities with substituted fields. Lean: `Cap.subst_valid`, `Cap.restoreFields_valid`,
  `Fn.afterCall_inv`.
- **I40 Callees that never return.** A callee with exit condition `false` (`Sig.noReturn`) needs
  no edge to the return point, so a call can end a path. For a call at the last point, the
  callee's domain must avoid `f.size + 1` words from `f`'s entry (`Fn.apartFrom`). The frontend
  writes `extern fn f [] out a0: int where false stack N` for LLVM `noreturn` callees.
- **I41 Or then mask.** `or rd, a, b` of non-bit words gives `x` with `0 ≤ x < 2^64` and, for
  each mask width `k` of the function, `2^k ∣ x ⇔ 2^k ∣ a ∧ 2^k ∣ b` (`orBitFact`). This decides
  tests such as `(len | ptr) & 7 == 0`.
- **I42 And with a mask.** `and rd, a, b` with one operand `m ∈ [−1, 0]` gives `x` with
  `0 ≤ x < 2^64` and `(m = 0 ∧ x = 0) ∨ (m = −1 ∧ x ≡ e (mod 2^64))` (`selFact`), tried after
  I29.
- **I43 A region whose length is stored in the region** (libfdt's `totalsize`).
  - A byte field `{k: u8(e)}` says the byte at offset `k` is `e`, in `[0, 2^8)`; in Sem.lean,
    `k + 1 ≤ len ∧ (m (base + k)).toNat = ⟦e⟧`.
  - Contract form: a read-only header capability with byte fields for the length bytes, and a
    read-only body whose length is their big-endian value, e.g.
    `[p, b0, b1, b2, b3] borrow p ↦ bytes[40] ro {4: u8(b0), …, 7: u8(b3)},
    p ↦ bytes[16777216·b0 + 65536·b1 + 256·b2 + b3] ro where 0 ≤ bi < 2^8`.
  - `lbu` at a constant offset with a byte field gives the field's value; otherwise, in a
    read-only capability, the load adds the field `k: u8(x)`.
  - `or rd, a, b` with `Ψ ⊢ 2^k ∣ a ∧ 0 ≤ b < 2^k` (k among the function's shift amounts) is
    `int(a + b)`.
  - At a call, a clause's byte field must equal the held one exactly; a callee variable that is
    a bare byte field value is instantiated from it.
  - Scope: only from an explicit source annotation (`nocompiler.inband p 40 be32@4 t`); only on
    read-only capabilities (`sig` error otherwise); one hart. The end-to-end statement comes from
    an explicit-length wrapper that checks `n ≥ 40` and `totalsize ≤ n` (`pos_byte_field.s`
    `wrap`; `neg_byte_field_wrap.s`).
- **I44 Lean edge instantiation.** `Fn.edge` does not propose binding variables that `edgeOk`
  would refuse to bind (such as a loop measure); those registers match by entailment.

## AArch64

Goal: memory safety and functional equivalence for production AArch64 firmware, with the same
developer experience as RISC-V.

### Semantics and trusted base

- **A64-1 Vendored ISA semantics.** The ISA layer of google-deepmind/code-verification
  `arm64-semantics` (`Arm64/Trusted/ISA/{Syntax,Decode,Memory,State,Float,Eval}.lean`) is copied
  unmodified at a pinned commit under upstream's module names; `scripts/arm64/check-vendor.sh`
  checks it. Upstream's `Semantics.lean` and Linux syscall model are not vendored; the step
  relation is ours (A64-3, A64-T3).
- **A64-2 Upstream decoding gaps are not patched.** Valid encodings upstream does not decode only
  cost completeness (no `A64.Step`, no theorem). For unallocated encodings upstream does decode
  (`6f00fc90`, `6f10ed00` as `simdImmShift`), `access` is `.none`.
- **A64-3 The step relation goes through `access`.** `A64.InstrOk` is defined by
  `access : Instr → State → Access` (none, pure, read `[a, a+n)`, write `[a, a+n)`), which keeps
  case splits small. Each profile extension is a new `access` line, listed in docs/isa/trust.md.
- **A64-4 Hardware permissions.** A signature's meaning assumes the capabilities' and the stack's
  bytes are mapped (`Mapped`). The proof-side `Perm` is RISC-V's. Stores keep what was mapped
  (`MemMono`).
- **A64-5 Calling convention: Linux AAPCS64.** Arguments x0–x7, results x0–x1; preserved
  x19–x29, sp and the low 64 bits of v8–v15; return to entry x30. x16, x17 and x18 are not
  preserved. Nothing is claimed for x18 on platforms that reserve it.

### The type system on AArch64

- **A64-6 One core, ISA-specific machines.** `Core/Reach.lean` and `Core/Rank.lean` are written
  over an abstract step relation, and AArch64 instantiates them. The typed layer (`Typed.Lang`,
  `STy.ent`, `Typed.Sem`, `HasInt`) is shared. Registers map x0–x30 ↦ 0–30, sp ↦ 31; xzr is not a
  location. RISC-V stays off Core (A64-22).
- **A64-7 Flags are a relation in the type.** `subs`/`adds`/`cmp`/`cmn` record NZCV as the
  comparison of two expressions (width 32 or 64), used by `b.cond`, `csel`/`csinc`.
  `mi`/`pl`/`vs`/`vc` learn nothing.
- **A64-8 Two tiers of rules.** Exact rules where the value is linear; otherwise an unknown word
  and unknown flags. Only what makes safety unprovable is rejected. The Rust checker never
  computes a stronger type than the Lean rule and numbers fresh variables as `freshAt`.
- **A64-9 Loops.** As I36: natural loops with an order τ; ranks are lists compared
  lexicographically, one component per loop. `--loops interval` keeps address intervals.
- **A64-10 Contradictory incoming types.** The Rust join and inheritance ignore inputs whose type
  entails false; Lean's `edgeOk` accepts an edge whose type entails `false`. The edges are kept,
  not dropped, because Lean cannot refute every such contradiction.
- **A64-11 Stores and fields.** A store must lie in a held exclusive capability or a known stack
  slot. A function holding a capability with fields cannot store (profile). `MemOk` states that
  readable/writable bytes stay so and capabilities stay valid.
- **A64-12 Frames.** The type has 8- and 4-byte stack slots at sp₀ + c. sp is written by
  `add`/`sub sp, sp, #imm`; an sp-based access needs `16 ∣ sp`; `stp`/`ldp` of x registers address
  the stack. `inv` can type slots (`[sp + c]: τ`, `[sp + c, 4]: τ`).
- **A64-13 Calls assume `MeetsF` of the callee** (`Meets` plus: bytes outside the write
  permission unchanged, permissions monotone); externals assume it via `Lib.Ok`. Calls check the
  callee's pre, borrows, `stack_g ≤ stack_f + (sp − sp₀)` with `16 ∣ sp`, and keep x19–x29, sp
  and slots at or above the call's sp.
- **A64-14 take/give without tokens.** A callee's take is checked like a borrow; a callee's give
  adds nothing to the caller's type. A function's own gives are checked at return: each inside
  one take, writable only from an rw take, two from one take disjoint unless both read-only.
  Tokens are A64-23.
- **A64-15 Indirect branches.** `blr` is accepted when the register holds one of a known list of
  function entries; `br` and jump tables are outside the profile (`-fno-jump-tables`).
- **A64-16 Static data.** `adrp`/`adr` give constants; `:lo12:` is a decoded immediate. Data is
  reached through signature borrows with `ℓ = address` in `pre` (as I30/I32). Link with
  `ld.lld --no-relax` so the image matches the checked text.
- **A64-17 SIMD/FP.** Vector registers are not typed; crypto instructions are excluded.
  - Data processing in docs/isa/trust.md is `pure`; `simdSuccs` gives a written general register
    an unknown word, marks a written v8–v15, and keeps flags except for `fcmp`/`fccmp`.
  - Soundness is proved per constructor without computing values and without `bv_decide` (it adds
    an axiom the audit rejects).
  - Loads/stores: `ldr`/`str`/`ldur`/`stur` of b, h, s, d, q; `ldp`/`stp` of s, d, q; `ld1`/`st1`
    of one to four whole registers (no write-back, or post-index). Loads read inside a capability
    or the stack; stores write inside an exclusive capability or, for d by `str`/`stp`, an 8-byte
    stack slot.
  - v8–v15: `vdirty` lists those whose low half may differ from entry; it must be empty at return.
    `Fn.vVar` names each entry low half; a `str`/`stp d_i` of an unmarked v_i saves it in a slot
    (`vSaved`, `dStore`), and loading it back unmarks it (`vBack`, `vLoad`).
- **A64-18 Record size.** At unannotated points the Rust checker drops registers and facts the
  rest of the function does not use (`needs`/`forget`), including `or` facts on dead values. Each
  point is its own theorem (`chk_f_k`, `Fn.check_of_parts_n`). Use `--certs` for large functions.
- **A64-19 Extern declarations must match their bodies.** A caller's theorem assumes its
  externals meet their declarations (`Lib.Ok`), so a declaration weaker than the body makes it
  rest on a false hypothesis; the execution tester's link test catches this.
- **A64-20 Shared developer experience.** Same subcommands and flags, annotation grammar (except
  register names), rule names, corpus format (`tests/typed/corpus/a64/`), and Lean record shape
  (namespace `NoCompiler.A64`). The target comes from `--target`, ELF `e_machine`,
  `#! target aarch64`, or the mnemonics.
- **A64-21 Dot product (`SDOT`/`UDOT`).** An extension layer (docs/isa/a64-extensions.md) decodes
  it where upstream decodes nothing. The rule is A64-17's default; `extAccess` (`.dot` is `pure`)
  is the only trusted change. Assemble with `-march=armv8.2-a+dotprod`.
- **A64-22 RISC-V stays off Core.** AArch64 instantiates `Core` (A64-6); RISC-V keeps its own
  `Reach`/`Exec`/`Spec` and soundness proofs until a separate migration.
- **A64-23 Tokens and heap units across calls.**
  - Static capabilities (non-unit byte ranges, `Fn.caps`) are fixed for the run. Own
    capabilities (`Ty.own`: borrowed tokens, taken heap units, ranges a callee gives) may change at
    calls. `OwnOk` states them under a current footprint: valid, mutually apart and apart from the
    static ones, in the permission, outside the stack, inside the pool, without fields, exclusive.
  - Call rule (`tokCallAt`): the callee borrows at most one unguarded token, takes unguarded `rw`
    heap units without fields, gives `rw` ranges without fields (heap units only with `Heap`
    borrowed). Each clause is lent from a distinct own capability (`tokLend`). A borrowed token
    must be the only own capability of its kind.
  - After the call, taken units are gone and given ranges get new identities (`nextId`).
  - A parameter only a taken unit's length names takes the held unit's length (`unitArg`).
  - Edges compare own capabilities by `capSub`. At return, a borrowed token must be held again.
  - Not supported: tail calls to such callees, giving back an own unit, borrowing a heap unit.
- **A64-24 System calls: a generic contract.**
  - `SysContract` (`lean/NoCompiler/A64/Env.lean`) lists calls by number in x8; each `SysCall`
    gives its buffer (pointer and length registers), a constraint on x0, and whether it ends the
    process. The handler must keep to the calls (`sound`) and answer every call (`total`).
  - A returning call changes only x0 and the bytes of a buffer it writes, and continues at pc + 4
    (`SysCall.Allowed`).
  - `Step.svc` runs under `sysEnv`; `Fn.svcOk K` and `svc_sound` take any contract, so another
    environment is a new `SysContract` and a change of `sysEnv`.
  - First instance: Linux AArch64 (`linux`): read 63, write 64, exit 93, exit_group 94; arguments
    x0–x5, result x0; read/write results as I31. No event trace.
  - Only `svc #0` with x8 a known constant (`syscall`, `profile` errors otherwise). Buffers get a
    call's capability checks (`rw` for read).
  - Exits: `Spec.Done` has an exit branch (as I9); an exited state is final; a callee's exit is the
    caller's. An `svc` after `mov x8, #93|#94` in the same straight-line run has no successor.
  - Adequacy assumes the machine's handler keeps to the contract (`Adequacy.HandlerOk`;
    docs/isa/trust.md, environment.md).

### Testing and adequacy

- **A64-T1 Execution tester (`tests/a64_exec.rs`).** Accepted functions run on upstream's
  evaluator through `lake exe a64exec`; each step is checked to be an `A64.Step c P` step inside
  the code domain (up to 100 000 steps, 10 000 for `partial`). Callees declared only by signature
  are played against their contract. Mutated signatures check that the tester catches loosened
  rules. A link test runs bodies from other corpus files with their callers (A64-19).
- **A64-T2 Decoder differential test (`tests/a64_decode.rs`).** Upstream `decode`,
  `nocompiler-arch` and LLVM read every corpus word and its 1–4-bit variants; readings are
  compared by re-encoding with `llvm-mc`. Known `nocompiler-arch` errors are in `KNOWN`.
- **A64-T3 Adequacy (`lean/NoCompiler/A64/Adequacy.lean`).** Upstream's machine is restated
  without hooks (`fetchMem`, `HwStep`) and checked equal to `Arm64.Step` against a pinned
  checkout (`scripts/arm64/upstream-step/check.sh`). `Exec.hw_safe`, `Exec.hw_final`,
  `Exec.hw_terminates` and `VerifiedImg.hw` carry results to that machine under `Code.LoadedA`.
  Loader promises (`Code.LoadedA`, `Entry`, `Mapped`, `Protected`) stay hypotheses.

## Proposals

- **P1 Natural loops.** Adopted as I36.
- **T on P1.** Loops are intervals of a recorded order τ, not of addresses (I36).
- **T on I30.** No change to ⟦σ⟧: an implicit read-only data capability is a
  `borrow ℓ_sym ↦ bytes[size] ro {fields}` clause with ℓ_sym a parameter. The loader must
  establish it for `_start`.
- **I31 Syscall signatures follow Env.lean.** `read` and `write` return `int(r)` with
  `−4095 ≤ r ≤ −1 ∨ (0 ≤ r ≤ n ∧ r ≤ 0x7ffff000)`; `write` also has `n ≥ 1 ⇒ r ≥ 1` on success,
  which write loops need to terminate. This is a kernel assumption (docs/isa/environment.md).

Not implemented (open design proposals):

- **P2 Per-byte content facts at joins** (musl `memchr`): indexed fields `{[e]: u8(x)}` at a
  symbolic offset, invalidated like fields.
- **P3 NUL-terminated strings**: `s ↦ str[n] ro`, meaning `bytes[n + 1]` with the first 0 at `n`.
  Needs a quantified per-byte fact. Until then, strings are pointer + length in safe code.
- **P4 Function pointers**: a value type `fn σ` so `jalr ra, 0(rs)` is a call of σ. Needs S1, the
  Lean model and S5 extended to indirect calls.
- **P5 Products of two variables**: `mul` gives an uninterpreted atom `a ⋆ b`, matched
  syntactically against a callee's `bytes[size ⋆ nmemb]`.
- **P8 Splitting and joining a held capability**: annotations `split κ at k` and `join κ1 κ2`,
  folded into the edge rule's subtyping; `heap` capabilities are never split.

Implemented:

- **P6 Writable static data in signatures.** Covered by I32.
- **P7 Canonical signatures across files.** Exported signatures number parameters 0.., then
  `out` variables, then the rest; each lists only the data symbols it uses; `link --prove`
  proves `Prog.check` over all files' functions (export.md). `Prog.callsOk` compares by `=`.
- **P9 Theorem D relative to callee contracts.** With `--image`, declared-only callees go into
  the environment; such functions are `proved_assuming` with the assumed callees listed, distinct
  from `proved`. `link --prove` (P7) discharges the assumption.
