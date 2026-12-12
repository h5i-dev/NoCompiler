# Heads by the disjoint route (work in progress, not built)

`Person.ConvFn.conv_fn` (benchmarks/optimization/person) proves ConvPerChannel's function-level
equivalence under the named hypothesis `Heads T`: both preludes reach the loop nests' rank-zero
heads with matching block words. This directory holds the unfinished material for discharging it.
Nothing here is a lake target. The imports follow the person library's reorganization (module paths
under `Person/Conv`, `Person/Program`, …); these modules keep their old names (`Person.Fast.*`,
`PersonScan.*`) and were last built at commit `bb3bd98e` (branch `rel/conv-lib`).
Most `PersonScan` modules (22) use `Person.Program.*` (the Linux-model derivations), which were removed
with person's whole-program theorems; their statements need another home before this builds again.

## Why not the order route

`Person.Generated.Replay.Certificate.replayCert.R`'s rank-0 cut facts order the arrays (inputs end before the output,
the output below the stack frames). Under qemu, all 28 ConvPerChannel calls of person-orig violate
that order (the input, multiplier and shift arrays lie above the output), so `Heads` as stated
cannot be discharged from a true entry contract. The disjoint route re-checks the loop nest with
separation facts (modular gaps, from the typed capabilities) instead of an order.

## State

- Library, done: `NoCompiler.Rel.Symbolic.Gap` (`GapRow`, `gapRows_ok`), and the Rust gap rule
  (`replay_gap`), path-independent disjointness rows, structural rank rules before SMT.
- `conv/reorder-block-disj-wip.cert`: `cert explore --side L --emit-replay` finishes with no
  uncertified step. `cert refute` leaves 11 of 591 SMT rows without a cutting-plane certificate.
- Left: `lean/Person/Fast/DataLD.lean` (generated replay data, builds in ~100 s) and
  `lean/Person/Fast/CheckLD.lean` (the replay check plus the gap rows; never built).
  `lean/Person/Fast/CoreLUAt.lean` (`valLU_core_at`: the cell value with the read span in place of
  the order facts), `lean/PersonScan/LeftNestVisits.lean`. Row queries: `nocompiler-rel cert queries lean/Person/Fast/DataLD.lean --def replayFacts replayMapChecks replayMapUpdates replaySumTransitions --refute`.
  Not done: `visitsL`, `LeftCellOut`, the start from the entry.
- Right: `visitsR` (`DisjointRightVisits`, `DisjointRightRepack`), the repack step, `RightCellArgs`,
  `RightCellBytes`. Not done: `RightCellOut` (byte → `convByte`, and `ShiftData` on the visit's
  start memory).
- Heads from the entry: `DisjointHeads`, `FirstMapCell`, `BodyEntryPins`, `TypedPackLinux`,
  `HeadsDataView`, and the left/right prelude replays under `lean/Person/Fast/` (`Left*`, `Right*`,
  `First*`, `Pack*`, `Operand*`, `SetupShape`, `FilterClear`, `CandidateBodyFrame`, `Dot*`).
- The older prelude checks `ConvPreR`, `ConvPreRCheck`, `ConvPreLEnd`, `ConvPreLChk` ran the
  explorer under `native_decide` (`Spec.check`). That is not allowed any more: a new version must
  check a Rust replay certificate instead (the `DataR`/`CheckR` form).
- `KeptR` (the candidate's saved s0–s11/ra at the rank-0 head) is not proved: the patch keeping
  s0–s11 (a `noDst` scan of the candidate code) and the setup's saves remain.

## Next steps

1. Find in Rust which facts the 11 uncertified rows are and add certificates (or a rule); then
   build `CheckLD` once.
2. `visitsL` from `CheckLD`, `LeftCellOut`, B's `RightCellOut`; then
   `disjoint_nest_of_visits` replaces `nest_of_hcell`, and `Heads` is restated against those specs.
