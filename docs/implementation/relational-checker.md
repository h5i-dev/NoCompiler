# The relational checker

How equivalence of two functions is established. The statements are in [equivalence.md](../specification/equivalence.md); the commands in [cli.md](../reference/cli.md).

The design rule: everything that searches is untrusted and only proposes; a Lean checker that is proved sound decides. A proposal that is wrong is rejected, never believed.

```mermaid
flowchart LR
  pair["two linked functions"] --> route{"route"}
  route -->|"straight-line"| dag["shared-graph checker"]
  route -->|"loop-free with branches (--strategy bitvector)"| bv["path-pair bv_decide"]
  route -->|"otherwise"| inf["certificate inference (Rust or Lean, untrusted)"]
  inf --> cert["certificate: cuts + invariants"]
  cert --> path["general path checker (Lean, proved sound)"]
  types["typed checker: per-point types"] -.->|"unary facts, checked against the type"| path
  hand["hand-proved lemmas and goals"] -.-> path
  hand -.-> dag
  dag --> thm["PartialEquiv / total equivalence"]
  bv --> thm
  path --> thm
```

`--strategy` chooses the checker. With `auto` (the default) straight-line pairs go to the shared-graph checker (untyped pairs always, typed ones above 64 instructions each) and everything else to the path checker; `dag` uses the shared-graph checker only (for typed pairs too), `path` the path checker only, `bitvector` the branch checker.

## Certificates and the path checker

A certificate says which program points of the two functions correspond (cuts) and what holds between their states there:

```
cut L .LBB0_1 R .LBB0_1         # label, label+offset, or 0x… address
  vars k sum                    # the cut's variables
  L a0 = a0 + 8*a2 - 8*k        # a0 alone is its entry value
  L a2 = k
  L free a4                     # value does not matter here
  R a0 = a0 + 8*a2 - 8*k        # registers not given keep their entry value
  R a2 = k
  fact k != 0                   # proved on arrival, assumed after
```

Other lines: `pre` (entry facts), `sep A, LA, B, LB` (the byte ranges `[A, A+LA)` and `[B, B+LB)` neither wrap nor overlap; a precondition of the theorem like `pre`, which lets a load pass a store at a symbolic distance), `slot` (a stack slot's value), `uni` (a fact about one side, from its type), `k 2 1` (visits per side, for unrolled loops). On rejection the reasons come back in the same notation.

`use L t1, …` lines are nonlinear lemma hints. The arithmetic is linear, so a product of two unknowns is an opaque atom, and a row-major bound such as `p·D + oc < P·D` from `p < P` and `oc < D` is out of reach. A hint names a lemma proved once in Lean and its terms; when a condition stays open and a hint's conclusion mentions one of its products, the checker proves the hint's premises under the path and retries with the conclusions as facts. A wrong hint is just not used.

| hint | premises | conclusions |
|---|---|---|
| `use mulLe a, b, c, d, B, D` | `a ≤ b`, `c ≤ d`, `b ≤ B`, `d ≤ D` | `a·c ≤ b·d` |
| `use rowMajor a, b, c, d, B, D` | `a < b`, `c < d`, `b ≤ B`, `d ≤ D` | `a·d + c < b·d` |
| `use mulBound a, b, A, B` | `a ≤ A`, `b ≤ B` | `a·b ≤ A·B` |
| `use addwExact a, b, A, B` | `a ≤ A`, `b ≤ B` | `addw(a, b) = a + b` |
| `use mulwExact a, b, A, B` | `a ≤ A`, `b ≤ B` | `mulw(a, b) = a·b` |

Comparisons are unsigned; the constant bounds' product must be below 2^64, so nothing overflows; for `addwExact` (`mulwExact`) their sum (product) is below 2^31, so the 32-bit result is exact. When the decision leaves a condition open, the checker proves a hint's premises under the path and retries with its conclusions as facts (`decLem`, `Rel/Symbolic/LemmaSound.lean`), so a wrong hint is not used. The Rust inferrer proposes `rowMajor` hints at cuts with two strict bounds on their variables.

The checker runs every left path from the entry or a cut to a return or a cut, then the right side under that path's conditions. Paired ends must both return with equal results and memory, or both reach the same cut and establish its invariant. Symbolic terms are compared after normalisation: linear forms mod 2^64 (products of atoms are atoms with ordered operands, so `(i + 1)·k` and `i·k + k` meet), congruence, loads resolved through stores when the footprints are provably disjoint. Path conditions are decided by the Presburger procedure of the type checker, which produces certificates the Lean side re-checks; searches run beforehand and leave tables Lean re-checks. Stack slots in the invariant let `-O0` code meet register-allocated code. With many conditional branches, block-level cuts avoid an exponential number of paths.

### Reordering loop iterations (`reorder`)

Two loop nests that compute the same cells in a different order (forward against backward, a
different tiling) have no common cut: at a head visit the two sides have done different
iterations. A `reorder` block (`Rel/Reorder/`, `ReorderCert`) proves them equal per cell instead.
Each side is a loop head with a one-sided invariant, a rank (which iteration this is), a count and
the cells the iteration writes, as expressions over the registers at the head:

```
reorder L 0x1004 exit 0x1020 R 0x2004 exit 0x2020
  vars c
  L t0 = c                  # head registers, as in a cut (others kept, `free` ones dropped)
  R t0 = c
  fact L c <u a2            # head facts; `pre` facts hold on both sides
  fact R 1 <=u c
  rank L t0                 # rank R a2 - t0: the backward loop counts down
  count L a2
  cell L a0 + t0            # cell R a0 + t0 - 1
  out a0                    # the iterations write [out, out + len)
  len a2
```

Rank, count and cells are built from registers, literals, `+`, `-`, `*` and frame words
`ld(M0, sp + 120)` (`AExp.slot`: the 8-byte word at a register plus a constant at the visit; a slot
the head declares with `slot L|R <address> <width> = <value>` resolves to its value). Ranks and
counts may also use the block's `vars` (`AExp.cvar`: the cut variable at this visit; at the next
visit, the value the path pins it to), cells may not: a visit's cells are a function of the
machine state.

The checks (`ReorderCert.check`), per side: every path of one iteration ends at the head with the
rank one higher and below the count, or at the exit after the last one, and stores only to its
cells or the stack zone (`Spec.check`); the cells lie in `[out, out + len)`, count · cells = len,
and two iterations of different rank have disjoint cells (`visitOk`). Across the sides, for each
pair of explored iterations and each pair of cells, the path proves the cells different or the
byte written equal (`pairCheck`): both sides' terms in one valuation, right-side loads outside
out ∪ zone redirected to the left start memory. `ReorderCert.sound` (`reorder_full`): two nests
started at their first head visits on the same memory reach their exits with memory equal
outside the zone. Each iteration must be loop-free from head to head (an inner loop needs a
summary first). Example: `lean/RelTests/Reorder/Basic.lean` (forward against backward copy) with
rejections for a read after write across iterations, an overlapping cell, a missing cell, a wrong
mapping and a wrong rank; relcert.rs `reorder_block` pins the Lean literal the test checks.

Ranks, counts and cells may use the 32-bit operations (`addw(a, b)`, `mulw(a, b)`, … : `AExp.rw`),
so a cell can be the address exactly as the code computes it. The certificate's `use` lines are
also the `reorder` blocks' hints (`ReorderCert.lemmas`, in the block's cut-variable names): all
three checks decide with `decLem`, over the hints and their copies for the second visit's and
each side's variable names (a hint holds at every instance, so a copy is sound anywhere). Example:
`lean/RelTests/Reorder/Hint.lean` (a `mulw` index against a 64-bit one, rejected without the hint
or with an unproved bound).

A unit may contain inner counter loops: a side's `sum` blocks are its **jumps** (`Spec.jumps`,
`Rel/Summary/SumJump.lean`). The unit's exploration stops at a jump's loop head, checks the loop's
head cut there (`jumpOk`: the summary itself is checked as for a `sum` block, the counter below
the bound, the exit cut's registers over its fixed variables and result) and goes on from the
loop's exit: the fixed variables as pinned at the head, the result and the other registers as
fresh variables (from `2^20·(d+1)` for the `d`-th jump on a path), the head's memory (the loop
stores nothing). `jump_sound` gives a valuation for the continuation that agrees below the fresh
variables and has the result equal to the fold (`SumSpec.Fact`); the unit's ends carry these
facts (`Spec.SegEnd`). Example: `lean/RelTests/Reorder/Jump.lean` (a unit with an inner summing
loop; rejected without the jump or with a wrong exit).

When a stored value depends on a jump's result, the two sides' results must be related. Each side
may **declare** a jump's summary over the unit's start valuation (`declare L|R <jump> counter i
from <A0> at <k0> count <cnt> term <term>`, `SumDecl`, `Rel/Reorder/Declarations.lean`). The checker
checks the declaration on every end: the head's accumulator and counter equal `A0` and `k0` under
the end's path, the count is `N − k0`, and the loop's term at a symbolic counter in range equals
`term`. **Links** (`link sum L i == sum R j`) are literals over the joint valuation that the
per-cell comparison assumes. `ReorderCert.sound` takes one hypothesis, `LinksOk`: given the
declared facts, start memories that agree outside out ∪ zone, and the heads' facts, the links
hold. It is a statement about the declared terms only (no code), proved by hand (trivial without
links, `linksOk_nil`). Example: `lean/RelTests/Reorder/Link.lean` (both sides add the same inner
sum; `rk_links` proves the link; rejected without it or with a wrong declaration).

The zone may also cover `[sp, sp + N)` (`zone-hi N`, `Spec.zoneHi`, region `zoneR`): frame slots
that the units write above `sp`. Both sides must declare the same zone. Cells must lie outside
it; right loads are redirected to the left start memory only outside it. Example:
`lean/RelTests/Reorder/ZoneHi.lean` (a unit stores its counter to `8(sp)`; rejected without
`zone-hi`).

An inner loop whose only effect is an accumulation gets a **sum summary** first (`sum` blocks,
`Rel/Summary/Sum.lean`, `SumSpec`):

```
sum L 0x1008 exit 0x101c
  vars k a s
  head t0 = k               # the head's registers (one-sided cut), `head free …` dropped
  head a3 = a
  exit a3 = s               # the exit's registers
  fact k <u a2
  counter k                 # the counter, the accumulator, the exit's result
  acc a
  result s
  fixed …                   # head variables every iteration keeps
  term lbu(M1, a1 + k)      # what one iteration adds (fixed variables, k, entry registers, memory)
  bound a2
  w32                       # an `addw` accumulator
```

`SumSpec.check` explores one iteration: no store, and either the head again with `k + 1 < N`, the
fixed variables kept and `a' = a + term` (`addw`), or the exit with `s = a + term` and
`k + 1 = N`. `sum_sound`: from a head visit with `k < N` the run reaches the exit with `s` the
fold of the update over `term[k := k + i]`, `i < N − k` (`wfold_add`: `a + Σ`; `wfold_addw`: the
sign extension of the 32-bit sum). Example: `lean/RelTests/Summary/SumRule.lean` (byte sums, `add` and
`addw`) with rejections for the wrong width, summand and bound; relcert.rs `sum_block` pins the
literal it checks.

An inner loop that fills a buffer gets a **map summary** (`map` blocks, `Rel/Summary/Map.lean`,
`MapSpec`): iteration `j` has counter `k0 + j` and stores `h` (a word over the fixed variables, the
counter and the head's memory) at `base + 8j`. The block is written like a `sum` block, with
`start <k0>`, `base <b>` and `store <h>` in place of `acc`/`result`/`term`. `MapSpec.check`
explores one iteration (one 8-byte store at `base + 8(k − k0)`; `h`'s loads miss the buffer).
`map_sound`: the exit's memory is the head's outside the buffer, and the stored words inside it. A
unit passes the loop as a jump (`Rel/Summary/MapJump.lean`). The continuation's memory is the
head's stores over a fresh memory variable, which the jump's fact describes. The buffer must lie in
the zone (`writesOk`, `bufZone`). Example: `lean/RelTests/Reorder/Map.lean`.

A head may carry **buffer invariants** (`buf L|R index j base <b> count <n> word <h>`,
`Spec.bufs`, `Rel/Summary/Buffer.lean`): the words at `b + 8j`, `j < n`, are `h`. They are part of
the head invariant and premises of `LinksOk`, so a hand-proved link can read a buffer in the zone.
At every end back at the head the checker shows the end memory's word at a fresh index `j < n'`
equals the end's `h`. Two instances are known at that index: the start's invariant, and each map
jump's stored word. Loads of a jump's fresh memory outside its buffer read the head's memory.
Example: `lean/RelTests/Reorder/Buffer.lean` (rejected with a wrong word or a bound past the filled
part).

**A reorder block as one cut step of the general checker** (`Rel/Checker/Gen/ReorderBlock.lean`,
`checkWithBlocks`). At a cut whose pcs are a block's start points the general checker checks the
block instead of a segment, then goes on from the block's exit cut; `checkWithBlocks_sound` has
the general checker's conclusion, given each block's `LinksOk`. A `reorder` block with `block`
becomes a `Reorder.Block` (`Rel/Reorder/Block.lean`):

```
  block
  bind sp = sp - 2384       # a block variable as a term over the entry registers (else fresh)
  keep R sp - 8 = s0        # an 8-byte frame word R keeps (saved register), over entry registers
  wzone R 0 2296            # where the side writes, within the zone (below sp, above sp)
  prelude R at 0x10e2f0     # code from the block's start to the first head visit:
  prelude R free t0 t1      #   its start cut (registers, `slot`, `fact`, `fuel`), rank 0 of 1
  exit vars n               # the exit cuts' own variables
  exit L sp = sp + 2032     # each side's exit cut (`Spec.exitC`): registers, `slot`, `fact`
  exit R ra = ra
```

The block's variables (`var i`, `i < 32`) are the registers at the start, not the entry
registers: the entry link renames them (`bind`, else fresh variables pinned at the cut,
`Block.entryOk`) and checks both start cuts and the kept words against the general cut's sides.
Each side leaves its memory unchanged outside its write zone and the out region, so a kept word
outside the write zone still holds at the exit. The exit cut (`Block.exitCut`) carries the exit
cuts renamed, the kept words, and the right side's zone as fresh words over the left memory
(`exit_holds`). Example: `lean/RelTests/Reorder/Block.lean` (`fwd`/`bwd` as whole functions;
rejected without the block or with a wrong cell); relcert.rs `reorder_gen_block` pins its `BT`.

`exit ADDR` (an address or label outside both regions) makes a jump there a path end: a tail call, or a hot patch's fallback. Two ends at the same exit are compared like two returns (registers in `outs`, memory outside the zone); ends at different exits do not pair, and an exit inside either region is rejected (`Cert.exits`, `checkWith_sound_with`).

The path checker proves partial equivalence: if both sides finish, they agree. For loop-free code, `runsV` (Rel/Checker/Total.lean) adds that a run exists: `Gen.exploreP` explores with each instruction's progress conditions (`Lowered.need`: aligned load/store addresses and jump targets, no `ecall`/`unimp`) and checks that every path's conditions imply them. `total_of_checkV` combines `checkV` with `runsV` on both sides: both runs exist and are observably equal. Write the facts the conditions need as `pre` lines, in the code's own form (`ra & 3 == 0` for a `ret`).

Non-linear facts are decided without leaving the kernel-checkable route by an extended query that adds proved facts for atoms the linear encoding leaves opaque: shifts as quotients by powers of two, the range of 32-bit operations and of products of 32-bit values, masks as remainders, case splits on `ite`, zero tests of `or`/`xor`. A shift by a variable amount the path bounds to few values is split into one case per value (`decSplit_sound`).

## Certificate inference

Two interchangeable proposers, selected with `--infer rust|lean`; the same Lean check decides whatever either proposes.

- **Rust** runs both functions on random inputs, places cuts at loop latches with visit ratios taken from the sampled visit counts (k:1 for unrolled loops), solves each register as an affine term mod 2^64 (and degree-2 terms of a counter and an argument register), and keeps candidate facts that hold in every sample. A sampled discrepancy is diagnostic evidence only. When it proposes nothing, the report gives an `inference_failure.code` (`unsupported_cfg`, `different_loop_structures`, `unsupported_sampling`, `sampling_fuel_exhausted`, `insufficient_usable_samples`, `no_loop_cut_alignment`).
- **Lean** proposes cuts at loop heads and latches from a fixed list of ratios filtered by how the segments end, prunes non-inductive facts (Houdini), and keeps the first certificate the checker accepts.

Callees reached by direct calls and tail calls are run as part of the function: their code is added to the domain, so the theorem speaks of runs that include them.

## Type-guided facts

When both sides are typed, the typed checker's per-point types supply facts the symbolic state cannot derive: loop-invariant index ranges at cuts, values loaded from capabilities, and `where` relations between inputs. Candidates are generated from the type at a cut (address links between a pointer register and its capability, no-wrap of a capability, separation of an exclusive capability from the others), and each is kept only if the type entails it by one Presburger query (`uniCheck_sound` on RV64, `TyView.entails` on the shared view for AArch64 and Thumb-2). The facts then join the path, so a load through a store into a different capability resolves. Soundness rests on the typed checker's per-point invariant: the type at a pc holds at every reachable state there (`equiv_of_sigU` on AArch64 and Thumb-2). Width matters: on Thumb-2 an address link holds modulo 2^32, which a 64-bit fact cannot state, so it is dropped.

## Straight-line code: the shared graph

Loop-free pairs without conditional branches (for example Fiat-Crypto field arithmetic) need no cuts. Both sides run into one graph of linear forms mod 2^64, with carries as atoms (`dag_sound`). The precondition (regions, separation, input ranges) comes from the left `#:` signature; an input range is a `where` fact `0 ≤ f ≤ M` on a field. For typed pairs `dag_equiv_of_typed` gives total equivalence (`"safe": true`); otherwise the result is partial.

## Loop-free code with branches (`--strategy bitvector`)

Each side's paths are enumerated symbolically; paths may not store or loop. Every pair of paths whose conditions can hold together must agree on the outputs, one `bv_decide` theorem per pair (`bv_equiv`). `--sext` and `--range` become part of the precondition. RV64 only.

## Hand-supplied lemmas and goals

One lemma file (`--lemmas FILE`) holds both kinds of hand-supplied facts:

- **rewrite lemmas** `(lemma …)` for the shared graph: equalities the normal forms cannot reach, typically products of shifted operands;
- **goals** `(goal …)` for the path checker: a condition the checker cannot decide (or decides too slowly), stated as literals no environment satisfies.

```
(lemma mul_pre13
  (vars x y) (when (< x 2^58) (< y 2^57))
  (lhs (mul (* 64 x) (* 128 y))) (rhs (* 8192 (mul x y)))
  (proof lean preshift13.lean mul_pre13))
```

```lean
abbrev HandGoal (e : List (Tm × Bool)) : Prop := ∀ ρ : Env, (∀ q ∈ e, q.1.B ρ = q.2) → False
```

Each is proved by the Lean theorem the file names, else `bv_decide` (native mode only), else `omega`, else not at all. A named proof is checked against the statement (`theorem hg_NAME_ok : HandGoal hg_NAME := @PROOF`), so it counts only if it proves exactly that goal. If one stays open, the verdict is `accept (checker)`: the checker accepts assuming it, and there is no theorem; the run writes `sorry` slots to fill.

`prove` collects goals as it goes: the condition left open on a rejection, and conditions still undecided after `--goal-secs N` seconds. With `--goal-rounds N` it assumes an open goal and checks again, so one run collects them all into `goals.lem`. A proved goal also acts as a fact: on a path that contains all but one of its literals, the negation of the last joins the path, so a hand-proved bound feeds the checker's own arithmetic. Hand proofs may be partial or written for any goal; they never replace the comparison of the two functions with a specification of one.

`nocompiler-rel check` is an untrusted Rust version of the checker (with SMT sweeping through z3 and Bitwuzla) for millisecond verdicts while rewriting; it never yields a theorem.

## Linked code ranges and slices

`nocompiler typed image-proof program.elf --start 0x1000 --end 0x1020 --namespace NS -o NS.lean` exports a virtual address range of an RV64 or AArch64 ELF as literal instruction words with kernel-checked decoding and one step lemma per instruction. `binds` checks that the same words sit at the same addresses in a larger image; `slice` then lifts a theorem about the range to the containing image and domain without restating it (`Slice.rv64Exec`, `Slice.a64Exec`; `Slice.ofSegments` decides from the layout so large images with gaps are cheap). A changed word, a misplaced range or a domain outside the containing one makes the check false. RV64 ranges with compressed instructions use the byte-addressed mixed-width model.

The image export also gives reusable facts about linked code: both edges of a conditional branch, the effective address of an `auipc`-relative load with its read-only literal data, the target and return address of a direct call, and argument-register writes. A proof about one linked layout can thus be replayed against another layout of the same code by supplying the address correspondence; callee entry permissions and return behaviour stay separate obligations.

Calls compose through one interface, `Core.CallTarget`, with a thin adapter per ISA (step relation, pc, link register, stack and link alignment). `Core.CallContract` records target, return address, callee domain, argument registers, frame size and the loans delegated to the callee; `checkedCallReturn` runs the callee proof under the loans alone and resumes the caller at the checked return address (`reach_of_call` per ISA).
