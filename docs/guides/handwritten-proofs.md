# Hand-written proofs

The checkers decide memory safety and equivalence. What they do not decide — what a function *computes*, or a goal a checker cannot settle — you can prove by hand in Lean, on top of what the checker already gave you. The example is [`lean/Examples/SumCorrect.lean`](../../lean/Examples/SumCorrect.lean):

- `sum_safe`: the typed checker accepts `sum`, so it meets its signature — memory safe, terminating, callee-saved registers preserved. No hand work.
- `sum_correct`: the value `sum` returns is the sum of its `n` words modulo 2^64. Proved by hand, reusing `sum_safe`.

The theorem is about the machine code itself. A hand proof adds a property of the original program; it never replaces the program by a specification.

## 1. The function and what the checker proves

`sum` is clang's RV64 output for summing `n` 64-bit words at `ρ`: nine instructions at `0x1000` with one loop. As Lean data:

- `code : Code` — the nine instruction words at base `0x1000`;
- `sig : Sig` — `a0 = ρ`, `a1 = n`, a read-only borrow `ρ ↦ bytes[8n]`, `8 ∣ ρ`, and some integer returned in `a0`. It says nothing about *which* integer;
- `fn : Fn` — the checker's input: the signature, the loop (head, last instruction, measure) and a type at each instruction;
- `D : Dom` — the code region `[(0x1000, 36)]`.

The checker runs inside Lean and its soundness theorem turns the run into the semantic statement:

```lean
theorem fn_checked : fn.check code = true := by decide

theorem sum_safe (T : TokEnv) : Meets code D fn.entry T sig :=
  Fn.check_sound_leaf fn code T fn_checked rfl
```

`Meets code D entry T sig` unfolds to `VerifiedImg code D entry (sig.spec T)`:

```lean
def VerifiedImg (c : Code) (D : Dom) (entry : Word) (sp : Spec α) : Prop :=
  ∀ a s, Entry D entry s → sp.pre a s → Exec c (sp.perm a s) D (sp.Done a s) s
```

From every entry state `s` that meets the precondition, every run stays within the permission `sp.perm a s`, leaves `D`, and is `Done`: it returned with the postcondition and the frame. `Exec` is the inductive "every run reaches a final state satisfying `Q`", which is where termination comes from ([specification/memory-safety.md](../specification/memory-safety.md)).

In a real project you do not write `fn` by hand: `nocompiler safe prove FILE.s --image LINKED.elf --export-lean OUT.lean` exports it with the code words from the linked image and proves the `Meets` theorem.

## 2. The property to prove

The value, in plain Lean over the entry memory:

```lean
def sumTo (mem : Word → Byte) (p : Word) : Nat → Word
  | 0 => 0
  | k + 1 => read64 mem (p + BitVec.ofNat 64 (8 * k)) + sumTo mem p k
```

The goal: from the same entries as `sum_safe`, every run ends `Done` *and* with `a0 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat`:

```lean
theorem sum_correct (T : TokEnv) (a : Val × TokFp) (s0 : State) (he : Entry D fn.entry s0)
    (hpre : (sig.spec T).pre a s0) :
    Exec code ((sig.spec T).perm a s0) D
      (fun s => (sig.spec T).Done a s0 s ∧
        s.reg 10 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat) s0
```

The hypotheses are those of `VerifiedImg`; the conclusion strengthens its `Exec` goal.

## 3. Reuse the checker's result, add an invariant

Use the `Exec` from `sum_safe` and obtain `PointsHold` from the same accepted type annotations.
`Exec.refine_cutpoints` keeps the original exit guarantee and supplies a concrete finished
run. Use `consume_segment` and `segment_vcs` to prove each path's Lean postcondition.
Each accepted segment returns a concrete prefix and a strictly shorter suffix leading to
the same final state.

- The entry segment initializes the accumulator. Its zero-length path goes straight to the
  epilogue, and its other path establishes the loop-head predicate at `k = 0`.
- At the loop head, `At s0 k u` says that `a0 = ρ + 8k`, `a1 = n − k`, and
  `a2 = sumTo … k`. `uniCheck_sound` derives `a1 ≠ 0` from the checked type, so there is a
  word left to sum. The symbolic iteration reads the word from the segment's entry memory
  and keeps that memory unchanged. The taken branch reestablishes `At` at `k + 1`, and the
  fallthrough branch proves that `k + 1 = n`.
- The epilogue moves the completed sum to `a0` and returns outside the code region.
  The proof composes the segments by induction on the number of steps left in the concrete
  run supplied by the checker.

`PointsHold.refine` is also available for stepwise preservation proofs. It supplies the checked
source type and the memory frame outside the entry write permission.

`sum_correct_nat` restates the result over `Nat` (`Σ_{i<n} mem[ρ + 8i] mod 2^64`) through
`sumTo_toNat`.

## 4. Check it

```sh
cd lean && lake build Examples.SumCorrect
nocompiler proof check lean/Examples/SumCorrect.lean --theorem Examples.SumCorrect.sum_correct
```

`proof check` compiles the theorem as its own module and audits it in a separate Lean process. The report lists the axioms the theorem uses; `sorry` or a user `axiom` gives `not-established` with `reason: audit-failed`, and so does any compiler axiom under `--kernel-only` ([trust.md](../trust.md)).

## Writing your own

1. Get the `Meets` theorem from the tool (`safe prove … --export-lean`), not by hand.
2. State the property as `Exec … (fun s => Done ∧ P s) s0` under the same hypotheses as
   `VerifiedImg`.
3. Write a Lean invariant at the cutpoints and use the generated entry, loop, and
   return path obligations to establish the invariant and the final property.
4. Keep the program as it is. A functional specification next to the code is fine; replacing the
   original by a specification in an original-vs-optimized comparison is not.

Every such hand proof is a *residual goal* of a checker; [lean-library.md](lean-library.md#4-residual-goals)
maps the command-line features to the library form. Other places a hand proof plugs in:
- a region of a replacement: `equiv prove ORIG.elf CAND --function FUNC --region-proof FUNC=Module.theorem`, or
  `proof export ORIG.elf:FUNC CAND.s` then `proof check FILE --theorem T --for ORIG.elf:FUNC
  --candidate CAND.s` ([specification/replacement.md](../specification/replacement.md#3-the-region-theorem));
  for one RV64 function whose candidate leaves caller-saved registers different (the obligation
  observes the ABI outputs and callee-saved registers, `RegionEqV … obsV`), `proof export … --name
  NAME`, then `nocompiler equiv prove ORIG.elf CAND.s --function FUNC --name NAME
  --overwrite --region-proof FUNC=MODULE:THEOREM` with `MODULE` importing `L4Gen.NAME.Region`;
- goals the relational checker cannot decide
  ([implementation/relational-checker.md](../implementation/relational-checker.md#goals-proved-by-hand-goal--in---lemmas)).


## Generating segment obligations

Supply the cut addresses with their visit counts, the registers to observe, and
an ordinary Lean postcondition to `consume_segment`. In the resulting
`SegmentVC` goal, use `segment_vcs`. It computes the actual explored paths
and checks the projected list in Lean. Each path gets its own goal with the
concrete endpoint `u`, its control and memory facts, register facts `r0`,
`r1`, … in the requested order, and branch facts `b0`, `b1`, … in path order
(most recent branch first). The tactic does not need an expected symbolic state
from the proof author.

`Exec.refine_cutpoints` generates the entry invariant and the obligation to
advance from a cut or establish the final postcondition. It reuses the checked
execution's safety, termination, and original postcondition.
`translatePointSeed_of_point` accepts a list of ordinary terms checked by
`uniCheck`, a partial translator into segment terms, and a proof that each
successful translation preserves truth between the two valuations. If any
translation fails, the entire seed is rejected. `pointSeed_of_point` provides
a register-rebasing instance for the unary fragment. Each referenced
function-entry register needs an expression equal to its original value,
and current registers come from the reached state. Untyped segments can
supply a sound path directly, including an empty one.

Sum's preservation VC uses the checked unsigned bound on its loop count.
Pack uses checked address facts to discharge `disjP` and obtains concrete
region disjointness from `disjointFootprints_sound`.
`consume_seededWith` also accepts an existing path decider and load resolver
with their soundness proofs.

`consume_pair` gives two independently explored segments to a Lean
relation, with the right obligations allowed to use the concrete left
endpoint. AsyncLoop composes those obligations with `Core.pairedLoop`.
UnrollTwo uses the same VC generation for either update width, including
the zero entry and the odd tail.

## Framing endpoints and calls

The generated endpoint frame describes agreement with the memory underneath
the explored stores. `endpointMemoryFrame` identifies that memory using an
equality supplied by the preceding cut. This can be the segment entry
or a fresh memory produced by a checked summary. The frame describes the
prefix to the chosen cut, including a cut reached again at the starting PC.
The store terms may omit writes whose effects were overwritten.
`CoveredPrefix` is the separate evidence for all ordinary writes, counting
even overwritten stores. It requires a supported instruction footprint and
coverage proof at every step in the supplied prefix.

PackCorrect first establishes the packed words, then transports their
predicate across the scratch segment using `WriteFrame.after_cut`. The
packing segment stops before scratch and its footprint excludes that later
store. The epilogue is checked separately. `reach_after_cut` lifts the same
rule to two certified executions with a suffix footprint depending on the
intermediate state.

`reach_effect_bind` works over any existing `Core.Reach` step relation with
a memory projection. The certified prefix and suffix each select an outcome
and supply that outcome's endpoint frame. The normal continuation receives
the union of the two footprints and can transport a predicate using the
suffix frame. An unsupported outcome from either phase needs its own
checked continuation. The rule supplies no frame for that outcome's
unsupported phase.

The callee exports its narrow endpoint frame through `Spec.refineReturn`.
`VerifiedImg.call_with_return_frame` uses this frame in the normal-return
continuation and retains the checked permission frame on early exit.
PackCorrect's caller receives the 24-byte frame even though the stack
permission covers 32 bytes.

`VerifiedImg.call_then_frame` applies the cut rule after a summarized call.
Use the callee's postcondition to establish the fresh memory predicate at
normal return. Supply a certified suffix with its endpoint frame and a
disjointness proof for the predicate's read regions. The suffix can use
a footprint selected at the return state. Early exit runs its own
continuation with the checked permission frame.

## Replaying a segment produced by Rust

Run `nocompiler equiv dev segment --image fn.elf:0x1000:32 --cut 0x101c:1
--emit-lean Segment.lean` to emit an untrusted derivation for a linked RV64
range. The developer command also accepts raw
instruction words with `--base` and `--words`. Use `--entry` to start at an
internal cut and `--fuel` to bound instructions per path.

Run `lake env lean Segment.lean` from the Lean workspace. The certificate
records the PCs and fetched instruction words, branch choices, and stop
boundaries. Lean replays the supplied tree with the decoded local semantics.
A branch may supply both sides or one side and a decision checked under its
path. A cut must match the declared arrival schedule. A missing step,
unsupported instruction, or exhausted fuel causes replay to fail.

The producer splits branches by default. `--prune-constants` and
`--choose PC:BOOL` propose a particular branch. The latter can be paired
with `--seed` using the relational term syntax, for example `x11 != 0`.
The artifact certifies replay **under** that seed. To apply the result,
supply evidence that the seed holds at the actual entry state, for example
from `translatePointSeed_of_point`. `--arithmetic` selects the existing
arithmetic decider for local branches and `--resolve-loads` selects
path-aware load resolution. `--hand-witnesses MODULE[:NAMESPACE]` imports
an existing `hand : HandRefs` and `hand_ok : HandOk hand` and wires them into
the branch and load checks. Lean users can supply other sound deciders and
load resolvers to `consume_replayWith`.

Use `consume_replay` with the artifact's `checked` theorem and
`segment_vcs` to prove an ordinary Lean postcondition of the concrete
prefix. It returns the remaining concrete run with strictly fewer steps.
The proof route is parameterized by `Gen.Isa` and `Gen.Sym`. The CLI producer
currently targets RV64. An unsupported transfer can be an explicit cut
followed by a separate verified call rule. The replayer has no internal
call-summary nodes. `exploreSegment` remains available for Lean discovery.

### Replay from mixed-width ELF files and through summaries

Pass `--image FILE:START:SIZE` for an aligned region of ordinary RV64
instructions in a static little-endian ELF64 executable. Selection uses
executable file-backed PT_LOAD addresses. Other parts of the image may
contain compressed code. The emitted `certified` theorem combines the
replay check with a separate kernel check of the selected bytes and
instruction widths, using a tree over the original file and the Lean ELF
header parser. A changed selected encoding or mapping fails this check.
Use `--namespace` to import multiple independently generated plans.

Use `consume_replaySliceWith` for a larger concrete integer run when its
fetch agrees with the certified region. In a mixed image, use
`replayElfBound_bindB` with the image's fetch agreement and
`consume_bound_mixed_replay` to obtain a prefix in the mixed semantics.
A deployment proof still supplies any necessary loader and instruction
memory protection premises.

Pass `--auto-witnesses` to search for per-occurrence branch decisions
from the current symbolic state and facts. Seeds use the existing `--seed`
syntax and the Lean translation bridge can obtain their concrete truth
from checked types (`replayPrefix_of_point`). The producer supports
common word arithmetic, comparisons, and entry-memory loads as search
inputs. It uses bounded SMT queries when graph matching does not settle
a branch. Unknown results leave both branches in the tree. Arithmetic
proposals must pass the Lean decider at the exact tree occurrence. If
Lean cannot establish a proposal, the artifact reports unsupported
replay. Omit `--auto-witnesses` to request the conservative producer.
External solver answers carry no proof authority.

At a call or block boundary, use `replay_summary_replay`. Feed the
existing checked `Reach` proof through `ReplaySummary.of_reach`. A
normal continuation receives the summary postcondition and endpoint
frame, and can use those to discharge the suffix seed. Alternate prefix
paths and early summary exits require their own ordinary Lean
postconditions. The first replay consumes a strict prefix of the actual
run, the summary consumes its checked portion of that same run, and the
suffix returns the remaining run with progress. See
`Examples.PackCorrect.replay_verified_pack_call` and
`Examples.PackCorrect.replay_pack_block`.

### Generate and verify a replay bundle

`nocompiler equiv cert replay` (also `nocompiler-rel cert replay`) produces a Lean
bundle from the actual linked ELF and checks it in the same command. For
a single returning segment, run this from the repository root after
building `NoCompiler.ISA.RV64.Rel.Composition.Replay.Workflow` with Lake.

```sh
nocompiler equiv cert replay --elf examples/deployment/rv64-add3_l.elf \
  --range 0x100078:8 --name Leaf --out leaf-replay
nocompiler equiv cert replay --recheck --out leaf-replay
```

One plan is `--range START:SIZE` (named by `--name`, default `Segment`).
The optional `--entry PC` defaults to the range start. Repeat
`--cut PC:VISITS` for the arrival schedule and `--seed TERM` for
existing relational term syntax. `--fuel STEPS`, `--auto-witnesses`,
`--resolve-loads`, `--arithmetic`, `--prune-constants`,
`--choose PC:BOOL`, and `--hand-witnesses MODULE[:NAMESPACE]` select the
corresponding segment options (the same options as `equiv dev segment`).
Several plans come from a plans file, `--plans FILE.toml`, one `[[plan]]`
table each, in composition order:

```toml
contract = "pack-workflow.lean:PackWorkflow.contract"   # optional, two plans
[[plan]]
name = "PackEntry"
range = "0x201c:4"
cuts = ["0x2000:1"]
fuel = 1
[[plan]]
name = "PackContinuation"
range = "0x2020:8"
fuel = 2
seeds = ["ld(M0, sp - 32) == 0"]
cuts = ["0x2028:1"]
choose = ["0x2024:false"]
```

A plan table also takes `entry`, `hand_witnesses`, and the booleans
`auto_witnesses`, `resolve_loads`, `arithmetic`, `prune_constants`.
Hand witness modules must be available
in the Lean project. The audit includes their decision and load
soundness theorems. A seed is a concrete proof obligation when a caller
uses the plan.

To verify two plans around a summary, list the prefix plan first and
the suffix plan second, and set `contract = "FILE.lean:Namespace.contract"`
(relative to the plans file).
The Lean source imports `ReplayPlans` and defines an ordinary
`ReplayWorkflow.Contract PrefixName.plan SuffixName.plan`. Each plan
contains the generated instructions, exact arrival schedule, seed,
decision/load configuration and replay tree. The contract supplies the
enclosing `Code`, domain and caller inputs, then a `Pipeline` with
the two per-path VCs, a `ReplaySummary` obtained from the existing
verified call or block theorem, and the alternate/early predicates.
The final theorem quantifies over the caller's input type, which can
carry the concrete entry facts and other semantic premises. See the
[Pack bridge](../../crates/nocompiler-rel/tests/pack-workflow.lean) for
the existing verified packing call. Its continuation uses the packed
contents to establish the checked seed for the suffix.

The output directory is new on generation. It retains `image.elf`,
its SHA-256, `ReplayImage.lean`, `ReplayPlans.lean`, the optional
`ReplayContract.lean`, `ReplayVerified.lean`, and the Lean logs. The
generated sources refer to the bundle's ELF by relative path. Recheck
recompiles the sources, checks the saved words and schedules against
that ELF, and audits the final theorem transitively. It uses existing
compiled imports in the project selected by `--lean-dir` and checks
one module at a time. `--timeout` and `--mem` bound each module. A
failed generation, ELF or schedule check, contract elaboration,
enclosing-image check, or audit reports its phase and retains the
available logs.

The bundle supports static little-endian RV64 ELF64 with ordinary
four-byte instructions in selected executable file-backed ranges.
The summary bridge currently requires its entire enclosing contiguous
`Code` to bind to the same ELF. The kernel-only audit accepts
`propext`, `Classical.choice`, and `Quot.sound`. In contrast to the
portable Person handoff, sparse enclosing code and proofs depending
on existing native-check axioms require the lower-level Lean interfaces.
Independent plans can still cover separate ELF ranges in one bundle.
