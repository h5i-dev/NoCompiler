# Layered soundness across ISAs (design; approved, being implemented)

Status: approved (design commit 28cc7b53); implementation in progress, see Appendix A. Branch `refactor/layered-isa-soundness`
(from `feat/thumb2-shared-isa`; unrelated to the merged call-proof work of
`refactor/shared-isa-call-proof`, PR #70, which this builds on).

Goal: adding an ISA should mean proving *its semantics and its connection to a shared
verifier*, not writing a new checker and thousands of lines of soundness proof. The interface
must not just move the large theorems into an adapter.

## 1. Where we are (survey of `feat/thumb2-shared-isa` @ a029be67)

### Size

| | Checker | Soundness proof | Theorems in the proof | Shape of the step proof |
|---|---|---|---|---|
| Typed, RV64 (`Typed/`, `Typed/Sound/`) | ≈2.4k | 10.5k (47 files) | 393 | per-operation files |
| Typed, AArch64 (`A64/`, `A64/Sound/`) | ≈2.1k | 10.1k + 0.55k adequacy | 548 | per-operation files; reuses ≈1.5k of RV64's `Typed/Sound` |
| Typed, Armv7em (`Armv7em/`, `Armv7em/Sound/`) | ≈1.5k + 1k machine | 6.8k + 0.4k adequacy | 120 | **one 2.6k-line proof** (`stepExecuted_sound`, `Sound/Main.lean:723`–`3386`) |
| Rel, RV64 (`Rel/`) | own checker | own core ≈0.8k + DAG/slices etc. | 584 (incl. shared terms/arith) | `symStep_sound` 221 lines |
| Rel, shared (`Rel/Gen`) | 240 | 804 | 27 | — |
| Rel, AArch64 (`A64/Rel`) | ≈1.1k sym step | ≈5.5k for `Sym.sound` (+DAG 2.5k, SigPre, Infer) | 564 | ≈60 `cov_*` lemmas |
| Rel, Armv7em (`Armv7em/Rel`) | 550 sym step | 2.2k for `Sym.sound` | 68 | **one 796-line proof** (`stepExec_sound`) |
| `Core/` (Reach, Rank, Equiv, Composition, CallProof) | — | 840 | 45 | used by A64, Armv7em; RV64 bridged |

### What is already shared

* The constraint language and its decision procedure (`Typed.Lang`, `Lin`, `Presburger`,
  `Search`, `CheckBase`; `Query.decide_sound`): all three ISAs.
* `Core.Reach`/`Core.Rank` (A64, Armv7em; RV64 has its own `Step.Reach` and `Typed/Sound/Rank`,
  bridged by `Rel/CallProof.lean` `reach_iff_core_live`).
* `Core.CallProof.CallTarget` (four instances: RV64, RV64 mixed, A64, Thumb).
* `Rel.Gen` (A64, Armv7em; RV64 keeps its own copy because Gen lacks typed "uni" facts at
  cuts, the event trace and `refineLoad`).
* Term normalisation and Presburger refutation for Rel (`Rel/Term`, `Norm`, `Arith`).

### Duplicated (the same mathematics, 2–3 copies)

Typed side, ≈5.7k lines in all (largest rows):

| Layer | Content | RV64 | A64 | Armv7em |
|---|---|---|---|---|
| 1 | region / perm / domain | `Step.lean:30–189` | reuses RV64 (64-bit) | `Machine.lean:32–112` (`Region32`…, a line-for-line copy) |
| 1 | little-endian read/write frame lemmas | `Mem.lean`, `Lemmas.lean`, `Sound/Addr` | `Sound/Mem.lean`, `Adequacy:162` | `Sound/Core:1076–1154`, `Step:423` |
| 1 | capability semantics (valid, separated, Pre/Post/Meets) | `Typed/Sem.lean` | rewraps RV64 | `Armv7em/Sem.lean` (32-bit copy) |
| 1 | `HasInt`, modular arithmetic | `WordFacts`, `ArithFacts`, `ArithBase` | `Values` | `Core:40–146` (`hasInt32_*`) |
| 1 | AddWithCarry / NZCV / condition facts | — | `Values:13–420`, `Cond` | `Core:146–310`, `Step:163–253` |
| 1 | entailment, subtyping, edge soundness | `Inv:1–540` (shared with A64) | `Basic:552–735` | `Core:590–697`, `1231–1308` |
| 2 | access safety (cap-cover, stack-cover, alignment) | `MemAccess`, `Addr`, `FrameSlot` | `Step:34–98`, `Stack` | `Core:856–1076` |
| 2 | load/store abstract-state update | `MemStore`, `MemLoad` | `Store`, `Load` | `Step:423–830` |
| 3 | return | `Ret` | `Ret` | `Core:697–856` |
| 3 | calls | `Call*`, `Rename` (≈2k) | `Call`, `CallOwn` (1.7k) | `Step:1039–1743` |
| 3 | loop/rank driver, function/program wrappers | `Rank`, `Runner`, `Main`, `Prog` | `Main`, `Prog` | `Main:3386–3707` |

Rel side, ≈2.1k lines (≈1.5k proof): RV64 core vs `Rel.Gen` (exploration, symbolic memory,
cut entry/exit, loop-cut induction, final observation: ≈0.8k), `SigPre` (RV64/A64), DAG checker
(RV64/A64), `Infer` (untrusted, RV64/A64), Spec/Main wrappers, flag/condition terms (A64/Armv7em).

### Genuinely ISA-specific

Decode and fetch (Thumb 16/32-bit offsets), register file and ABI (x0, x30/sp, AAPCS32 r4–r11,
Thumb bit), addressing modes (base+imm; pre/post-index, register offset, pairs, LD1;
`ldm`/`stm`/`push`/`pop`), flags and conditional execution (none; NZCV + csel/ccmp; NZCVQ + IT),
per-opcode value semantics (division, bit-field, DSP, SIMD), system calls, hardware adequacy,
RV64's byte tracking.

### Metrics (current values; the targets are in §5)

| Metric | Now |
|---|---|
| Proof obligations an ISA must discharge (typed) | the whole soundness theorem (no interface) |
| Proof obligations an ISA must discharge (rel) | `Mach` (8 trivial) + `Sym` (4 trivial + `sound`, which is the whole step proof) |
| Duplicated theorems/lines | ≈5.7k (typed) + ≈2.1k (rel) |
| Proof for a 4th ISA, Armv7em-like features | ≈6.5–7k typed + ≈3k rel ≈ 10k |
| Proof for a 4th ISA, AArch64-like features | ≈10–11k typed + ≈6k rel |

## 2. The central idea: lower each instruction to shared micro-operations

Making the step proof generic needs more than shared lemmas: today every ISA proves one theorem
"the transfer function is sound for every instruction", and a shared lemma library only shortens
it. The design instead puts **one shared micro-operation language** between the ISA and the
checkers:

```lean
/-- Shared, width-parameterised micro-operations (Layer 1). `w` is the register/address width. -/
inductive MOp (w : Nat) (R : Type) where
  | setReg   (d : R) (e : VExp w R)                 -- d := e (pure bit-vector expression)
  | load     (d : R) (acc : Access) (a : VExp w R)  -- d := ext (mem[a, acc.bytes])
  | store    (acc : Access) (a : VExp w R) (v : VExp w R)
  | setFlags (f : FlagExp w R)                      -- NZCV(Q) from AddWithCarry / logic / sat
  | branch   (c : CExp w R) (t : VExp w R)          -- conditional pc update
  | call     (t : VExp w R) | ret (t : VExp w R)
  | sys      (n : Nat)                              -- syscall, ISA env decides
  | havoc    (ds : List R)                          -- opaque: result unknown, no memory effect

structure Access where
  bytes : Nat          -- 1, 2, 4, 8, 16
  align : Nat          -- required alignment (natural for the three ISAs)
  signed : Bool        -- extension on load
  -- little-endian for all three ISAs; endianness is a parameter of `readLE`/`writeLE`
```

`MOp.run : List (MOp w R) → MState w R → Option (MState w R)` is the shared meaning, on a
shared byte memory `BitVec w → Byte`, registers `R → BitVec w`, flags and pc.

Each ISA supplies (Layer 2):

```lean
structure IsaLowering (w : Nat) where
  State : Type
  Instr : Type
  R     : Type                       -- its register names (Fin 32, Reg4, …)
  view  : State → MState w R         -- registers, memory, flags, pc as the shared state
  lower : Instr → Option (List (MOp w R))
  -- the only semantic obligation: the ISA step is the lowered program on the view
  lower_sound : ∀ i ops s s', lower i = some ops → step i s = some s' →
                  MOp.run ops (view s) = some (view s')
  -- and the converse for safety: if the shared run faults, so does the machine
  lower_fault : ∀ i ops s, lower i = some ops → MOp.run ops (view s) = none → step i s = none
```

`lower_sound` is proved **per instruction by `simp`/`rfl` against the ISA's own `exec`**: it
states what the instruction does (address computation, register update, flags), not why the
checker is right. Instructions the shared language cannot express precisely (SIMD lanes, DSP,
saturating arithmetic, `clz`) lower to `havoc` of their destinations plus, optionally, an
ISA-local value lemma (`Facts`) the typed checker may use; this keeps them sound and is
conservative (the checker learns nothing it was not told). This is the precise point where the
"giant theorem in an adapter" risk is avoided: the adapter's obligation is a statement about the
ISA's semantics only, one small lemma per opcode class, and contains no checker invariant.

The checkers (typed and relational) then run on the lowered micro-operations:

* typed: `transfer : MOp w R → Abs → Option Abs` (and successors for branches), proved sound
  **once** against `MOp.run`;
* relational: `symStep : MOp w R → Side → …` (the `Rel.Gen.Isa.sym` field becomes the
  composition `symMOps ∘ lower`), with `Sym.sound` proved **once** for micro-operations.

## 3. The layers

### Layer 1 — shared primitives, proved once (`NoCompiler/Shared/`)

| Module | Content | Replaces |
|---|---|---|
| `Shared/Mem` | `Region w`, `Perm w`, `Dom w`, `canRead/canWrite`, `readLE`/`writeLE` on `BitVec w → Byte`, `aligned`; frame lemmas (read-after-write same/disjoint, region cover, no wrap of aligned accesses at `2^w`) | `Step.lean:30–189`, `Armv7em/Machine.lean:32–142`, LE lemmas ×3, `embedMem` lemmas later |
| `Shared/Access` | `Access`; `access_safe`: an access covered by a capability (or the stack frame) with the required alignment is inside `Dom` with the needed permission and does not fault | `MemAccess`/`Addr`/`FrameSlot`, A64 `Step:34–98`/`Stack`, Armv7em `Core:856–1076` |
| `Shared/BV` | `HasInt w`, modular-arithmetic facts, AddWithCarry and NZCV(Q) facts, condition codes | `WordFacts`/`ArithFacts`, A64 `Values`/`Cond`, Armv7em `Core:40–310` |
| `Shared/Cap` | capability semantics over width `w` (valid, separated, pools, tokens), Pre/Post/Meets | `Typed/Sem`, `A64/Sem`, `Armv7em/Sem` |
| `Shared/MOp` | `MOp`, `MState`, `MOp.run` | — |
| existing | constraint language, `Query.decide_sound`, certificate checking, `Core.*` | unchanged |

The definitions in `Typed.Lang` that fix width 64 (`HasInt` on `Word`, `Field.width = 8`) are
split out so that `Lin`/`Presburger`/`Search` no longer import the RV64 machine.

### Layer 2 — ISA refinement (per ISA, `NoCompiler/<Isa>/Lower*.lean`)

* `IsaLowering` instance: `view`, `lower`, `lower_sound`, `lower_fault`.
* `Abi w R` instance (data + small facts): argument/result registers, callee-saved registers,
  link register and how a return address is formed (Thumb bit), stack pointer and its alignment,
  red zone. Its facts are about register names only.
* Fetch/decode adequacy (unchanged, ISA-specific): `Step` = fetch → decode → `exec`.
* Optional `Facts` for opaque instructions.

The relation γ_I of the request is `Abs.holds (view s)`: the abstract state is shared, so γ is
shared too; what each ISA proves is that its state *is* a shared state (`view`) and that its
instructions *are* micro-operation sequences (`lower_sound`). The access-safety part of
"LocalSound" follows from `Shared/Access` applied to the lowered `load`/`store`.

### Layer 3 — generic checkers, proved once (`NoCompiler/Generic/`)

* `Generic.Typed.check (L : IsaLowering w) (A : Abi w L.R) (P) (C) : Bool` — the program-point
  driver (cuts with annotations, edges by subtyping, loops by `Core.Rank`, calls through
  `Core.CallProof` with `Abi`, returns, whole function, whole program).
* `Generic.Typed.check_sound : check L A P C = true → Safe L P C` where `Safe` is stated with
  `Core.Reach` over the ISA's own step; its proof uses only `lower_sound`/`lower_fault` and the
  shared lemmas.
* `Rel.Gen` stays the relational layer 3; `Rel.Gen.Isa.sym` is obtained from the lowering, and
  `Sym.sound` is proved once (`Generic.Rel.sym_sound L`). The remaining `Mach` fields are the
  trivial `setPc_*` facts.

### Correspondence with today's theorems

| Today | After |
|---|---|
| `Typed.Fn.check_sound`, `A64.Fn.check_sound`, `Armv7em.Fn.check_sound` | `Generic.Typed.check_sound` instantiated; the old names kept as corollaries with the same statements |
| `Prog.check_sound` ×3, `check_sound_hw` | idem, plus the unchanged ISA adequacy |
| `A64.Rel.sym_sound`, `Armv7em.Rel.sym_sound` | `Generic.Rel.sym_sound` + `lower_sound` |
| `Rel.check_sound` (RV64 own core) | through `Rel.Gen` once Gen has uni facts, trace and the load hook |
| RV64 `Step.Reach`, `Typed/Sound/Rank` | `Core.Reach`, `Core.Rank` |

Statements of the existing public theorems (and the names the Rust side emits into generated
proofs) do not change; `TypedTests/*Audit*` keep checking their axioms.

## 4. Migration (small steps; each ends with all three ISAs' tests and axiom audits green)

Each step: full `lake build` through `nc-lean` (module by module when needed), the `#print axioms`
audits, `cargo test -p nocompiler-rel -p nocompiler-cli -p nocompiler-typed`, the QEMU
differential test, and the relational/benchmark corpora accepted exactly as before. Kernel-time
regressions in `decide +kernel` tests are watched: shared definitions must stay reducible to the
same normal forms (`abbrev`/`@[reducible]` instances), and each step records build time and peak
memory of the heaviest RelTests.

| Step | Change | Est. lines touched | Risk |
|---|---|---|---|
| M0 | merge main (#79 touches `Typed/Sound/Inv`); a shell script that prints the metrics of §1 (lines, theorems, duplicated declarations) | small | — |
| M1 | **`Shared/Mem` (the first primitive: load/store)**: `Region w`/`Perm w`/`Dom w`/`readLE`/`writeLE` + frame lemmas; RV64 `Region` = `Region 64`, `Region32` = `Region 32` as abbreviations; the three LE-lemma copies replaced by the shared ones | +400 / −700 | low (definitional abbreviations) |
| M2 | `Shared/Access`: one access-safety lemma; RV64 `MemAccess`, A64 `Step`/`Stack`, Armv7em `Core:856–1076` use it | +300 / −700 | medium |
| M3 | `Shared/BV`: `HasInt w`, NZCV(Q) facts; A64 (32/64) and Armv7em use them | +400 / −800 | low |
| M4 | `Shared/Cap`: width-parameterised capability semantics; `Typed/Sem`, `A64/Sem`, `Armv7em/Sem` become instances | +300 / −500 | medium (RV64 generated proofs mention these names: keep aliases) |
| M5 | RV64 onto `Core.Reach`/`Core.Rank`; generic loop/point driver used by all three | +500 / −900 | high churn in RV64 `Typed/Sound` |
| M6 | `Shared/MOp` + `IsaLowering`; generic typed transfer and its soundness; **Armv7em first** (replaces the 2.6k-line `stepExecuted_sound`), then A64, then RV64 | +3k / −8k over the three | high; the main step |
| M7 | `Abi w R`; generic calls/returns on `Core.CallProof` | +1k / −3k | high |
| M8 | Rel: `Generic.Rel.sym_sound` from the lowering (Armv7em, then A64); Gen gains uni facts, trace and the load hook; RV64 Rel onto Gen | +1.5k / −4k | high (RelTests are kernel-heavy) |
| M9 | width-parameterised `Rel` memory, removing `embedMem` | optional | high, deep in `Rel/` |

Rough effort: M0–M4 a few sessions each; M5–M8 the bulk.

## 5. Targets

| Metric | Now | After M8 |
|---|---|---|
| ISA proof obligations (typed) | the whole soundness theorem | `lower_sound`/`lower_fault` per opcode class, `Abi` facts, adequacy |
| ISA proof obligations (rel) | `Sym.sound` (the whole step proof) | none beyond the lowering and trivial `Mach` facts |
| Duplicated theorems | ≈7.8k lines | ISA-specific value semantics only |
| Proof for a 4th ISA | ≈10k (Armv7em-like) | ≈2–3.5k: lowering per opcode class (≈1.5–3k), ABI (≈0.3k), flags if any |

## 6. Guarantees kept

No new axioms, `sorry`, unproved hypotheses or trusted code; the trusted machine models
(`isa/*`, `Arm64/Trusted`) are not changed; the public theorem statements and the module names
used by generated proofs stay; nothing accepted today (tests, proofs, benchmarks) may be
rejected after a step. A step that cannot meet these is not merged into the branch.

## 7. Questions raised at review, and decisions

1. Is the micro-operation lowering (§2) acceptable as the shared interface, rather than a
   library of shared lemmas each ISA still assembles into its own proof?
2. RV64's byte tracking (`Track*`, ≈2.6k) and A64's SIMD/own-capability features: keep them as
   ISA-local extensions of the generic checker (extra abstract-state fields with their own
   transfer lemmas), or generalise them?
3. Order: M6 starts with Armv7em (smallest feature set, largest monolithic proof). RV64 last.

**Decisions** (taken with the approval, following the recommendations):

1. **Decided: micro-operation lowering.** The shared interface is `IsaLowering`
   (`lower`, `lower_sound`, `lower_fault`), not a lemma library: the per-ISA obligation is a
   statement about the ISA's semantics only.
2. **Decided: ISA-local extensions.** RV64 byte tracking and AArch64 SIMD / own capabilities
   stay ISA-local extensions of the generic checker: extra abstract-state components with their
   own transfer functions and lemmas, plugged into the generic driver through a fixed extension
   interface (the generic proof is parametric in the extension), so they do not reintroduce a
   whole-checker proof per ISA. They are generalised only if a second ISA needs the feature.
3. **Decided: order** M1 (memory primitives) → M2–M4 (access, bit-vector, capability
   primitives) → M5 (RV64 onto `Core.Reach`/`Core.Rank`, shared driver) → M6 lowering, Armv7em
   first, then AArch64, then RV64 → M7 ABI/calls → M8 relational side (Armv7em, AArch64 through
   the lowering; RV64 onto `Rel.Gen`).

## Appendix A. Progress

Each step is committed and pushed only with the whole `lake build` (through `nc-lean`, heavy
modules one at a time), `cargo test -p nocompiler-rel -p nocompiler-cli -p nocompiler-typed`,
the QEMU differential test and the axiom audits passing.

| Step | State | Commit | Notes |
|---|---|---|---|
| M0 | done | (this) | baseline, `scripts/toolkit/soundness-metrics.sh`: typed RV64 10,495 lines / 393 theorems, A64 10,696 / 575, Armv7em 7,311 / 136; rel RV64 13,616 / 593, A64 10,630 / 565, Armv7em 3,056 / 94; shared 1,884 / 71; 86 theorem names in 2+ ISAs. Full `lake build` 721 jobs; heaviest modules: `RelTests.DeploymentMemory` 211–335 s / 9.7 GB peak alone (above the 8 GB cap only when built alongside others), `Armv7em.Sound.Main` 139–152 s / 1.5 GB |
| M1a | done | (this) | `Shared/Mem.lean`: `Region w`, `Perm w`, `Dom w` and their lemmas (incl. `within`, `le_of`, `le_top`, `canRead_of_covers`, `canWrite_far`, `sub_of_ranges`), `readLE`/`writeLE` with `readLE_congr`, `writeLE_other`, `readLE_writeLE_same`. RV64/A64 `Region`/`Perm`/`Dom` and Armv7em `Region32`/`Perm32`/`Dom32` are now abbreviations; the two copies (Step.lean, Lemmas.lean, Spec.lean, Rel/Main.lean, Armv7em/Machine.lean, Armv7em/CallProof.lean) are deleted. lake build 721 jobs OK, standard axioms; cargo tests 118 OK; QEMU diff 64 programs OK |
| M1b | next | | RV64 `readLE`/`writeLE` onto the shared ones; Armv7em/RV64 store-load lemmas merged |
