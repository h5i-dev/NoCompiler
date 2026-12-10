# Hand-written proofs

The checkers decide memory safety and equivalence. What they do not decide — what a function
*computes*, or a goal a checker cannot settle — you can prove by hand in Lean, on top of what the
checker already gave you. This guide walks through one complete example,
[`lean/Examples/SumCorrect.lean`](../../lean/Examples/SumCorrect.lean):

- `sum_safe`: the typed checker accepts `sum`, so it meets its signature — memory safe, terminating,
  callee-saved registers preserved. No hand work.
- `sum_correct`: the value `sum` returns is the sum of its `n` words modulo 2^64. Proved by hand,
  reusing `sum_safe`.

The theorem is about the machine code itself. A hand proof adds a property of the original program;
it never replaces the program by a specification.

## 1. The function and what the checker proves

`sum` is clang's RV64 output for summing `n` 64-bit words at `ρ`: nine instructions at `0x1000`
with a loop from `0x1008` to `0x1018`. The file states it as Lean data:

- `code : Code` — the nine instruction words at base `0x1000`;
- `sig : Sig` — the signature: `a0 = ρ`, `a1 = n`, a read-only borrow `ρ ↦ bytes[8n]`, `8 ∣ ρ`,
  and some integer returned in `a0`. It says nothing about *which* integer;
- `fn : Fn` — the checker's input: the signature, the loop (head, last instruction, measure `m`),
  and a type at each instruction;
- `D : Dom` — the code region, `[(0x1000, 36)]`.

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

From every entry state `s` (pc at `entry`, return address outside `D`, aligned `sp`, …) that meets
the precondition, every run stays within the permissions `sp.perm a s`, leaves `D`, and is `Done`:
it returned with the postcondition and the frame. `Exec` is `Reach … (Final ∧ Q)`, the inductive
"every run reaches a final state satisfying `Q`" (`NoCompiler/ISA/RV64/Step.lean`). This is where
termination comes from.

In a real project you do not write `fn` by hand: `nocompiler safe prove FILE.s --image LINKED.elf
--export-lean OUT.lean` exports it (with the code words from the linked image) and proves the
`Meets` theorem for you. The example writes it out so the file is self-contained.

## 2. The property to prove

The value, defined in plain Lean over the entry memory:

```lean
def sumTo (mem : Word → Byte) (p : Word) : Nat → Word
  | 0 => 0
  | k + 1 => read64 mem (p + BitVec.ofNat 64 (8 * k)) + sumTo mem p k
```

and the goal: from the same entries as `sum_safe`, every run ends `Done` *and* with
`a0 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat`:

```lean
theorem sum_correct (T : TokEnv) (a : Val × TokFp) (s0 : State) (he : Entry D fn.entry s0)
    (hpre : (sig.spec T).pre a s0) :
    Exec code ((sig.spec T).perm a s0) D
      (fun s => (sig.spec T).Done a s0 s ∧
        s.reg 10 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat) s0
```

The hypotheses are exactly those of `VerifiedImg`; the conclusion strengthens its `Exec` goal.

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

Build the example (it is the `GuideExamples` library, a default target of `lean/`):

    cd lean && lake build Examples.SumCorrect

Check a theorem the way the CLI checks any hand proof — compiled as its own module, audited in a
separate Lean process, `proved` only with the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`):

    nocompiler proof check lean/Examples/SumCorrect.lean --theorem Examples.SumCorrect.sum_correct

The report lists the axioms the theorem uses; `sorry`, a user `axiom` or `native_decide` give
`not-established` with `reason: audit-failed` ([CLI](../reference/cli.md#lean-proofs-proof-export-proof-check-proof-inspect)).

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
  NAME`, then `nocompiler equiv l4 ORIG.elf:FUNC CAND.s --name NAME --overwrite --region-proof
  MODULE:THEOREM` with `MODULE` importing `L4Gen.NAME.Region`;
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
