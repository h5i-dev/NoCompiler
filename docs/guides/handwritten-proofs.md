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
`Exec.refine_of_run` keeps the original exit guarantee and lets the functional proof work with a
concrete finished run. `segment_refine` applies `Gen.explore_sound` to that run. Its Lean
postcondition can use the entry and exit representations and the path condition. Each accepted
segment returns a concrete prefix and a strictly shorter suffix leading to the same final state.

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
3. Write an invariant over the pcs of the code region, with an explicit disjunct for the state after
   the return; prove it step-preserved; read `P` off the final disjunct.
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


## Reusing the interface across memory, calls, and loops

`SegmentObservation.project` selects the registers a proof needs and retains the path
condition and symbolic memory. `segment_paths` checks the projected list and supplies its
concrete interpretation to each Lean proof. The checker supplies the symbolic terms.
The example supplies the Lean postcondition and proves it for feasible paths.

- In `Examples.PackCorrect`, two stores pack the input words into the first 16 bytes
  of a stack frame. A later store uses scratch at offset 16 in that same frame.
  The packed predicate holds at the cut before that store. `step_segment_frame`
  computes the store's complete write range from its decoded instruction and
  concrete source address. `WriteFrame.transport` preserves the packed predicate
  because it reads only the first 16 bytes. All three stores are within the same
  writable permission.
- `VerifiedImg.refine_return` packages the packed-word predicate in the callee's
  ordinary return contract. The tail caller uses `VerifiedImg.call_with_write_frame`
  with that strengthened contract and the entire callee write permission, including
  the stack. The caller proof gets the packed words from the contract.
- In `Examples.AsyncLoop`, the input is a positive even counter. The left
  explorer stops after two visits to its loop head and the right after one.
  Each pair advances the accumulator by two and subtracts two from the counter.
  `Core.pairedLoop` composes their exact prefixes. The equivalence compares the
  accumulator, memory, trace, exit status, and fallthrough address. The separate
  `loop_total` theorem supplies safety and termination for both regions.

`segment_refine_frame` combines the symbolic segment result with a concrete write
cover. Its coverage obligation applies to each reachable step, including any
store whose bytes are overwritten before the endpoint. An unknown instruction,
environment step, or fault opcode has no ordinary instruction footprint. A
summarized call instead uses the verified call frame and a proved upper bound
on the entire callee write permission.
