import NoCompiler.Rel.Composition.SegmentReplay
import NoCompiler.Rel.Composition.WriteFootprint
import NoCompiler.Rel.Composition.CallProof

namespace NoCompiler.Core

/-- A checked summary must cover the actual run's next step. It may
    stop immediately, for example at an early exit. -/
theorem Reach.consumeRun {σ : Type} {step : σ → σ → Prop} {inside Q : σ → Prop}
    {s : σ} (summary : Reach step inside Q s) :
    ∀ {n f}, Run.N step inside n s f →
      ∃ t m, Q t ∧ Steps step inside s t ∧ m ≤ n ∧ Run.N step inside m t f := by
  induction summary with
  | done post =>
    intro n f run
    exact ⟨_, n, post, .refl _, Nat.le_refl _, run⟩
  | step inside _ _ ih =>
    intro n f run
    cases run with
    | done stop => exact (stop inside).elim
    | step _ next rest =>
      obtain ⟨t, m, post, took, count, tail⟩ := ih _ next rest
      exact ⟨t, m, post, .step inside next took, by omega, tail⟩

end NoCompiler.Core

namespace NoCompiler.Rel

/-- A checked replay or another strict prefix on the same counted run. -/
def ReplayPrefix (c : Code) (D : Dom) (s : State) (Post : State → Prop) : Prop :=
  ∀ {n sf}, Gen.RunN (M := traceMach s.trace) c D n s sf →
    ∃ u m, Post u ∧ Steps c D s u ∧ m < n ∧
      Gen.RunN (M := traceMach u.trace) c D m u sf

theorem replayPrefix_of_checked {c : Code} {D : Dom} {cuts : List (Word × Nat)}
    {fuel : Nat} {pc : Word} {seed : Path} {tree : Gen.Replay}
    {dec : Path → Tm → Option Bool} {loads : Path → LdOp → Tm → Tm → Tm}
    {outs : List (Side × Path)} {s : State} {Post : State → Prop}
    (decSound : DecSound dec) (loadSound : LdSound loads)
    (regs : List Reg) (checked : replaySegmentWith c D cuts dec loads fuel pc seed tree = some outs)
    (atPC : s.pc = pc) (live : s.exit = none) (alignedRA : aligned (s.reg 1) 4)
    (seedSound : seed.Holds (entryEnv s))
    (vc : SegmentVC regs outs s Post) : ReplayPrefix c D s Post :=
  fun run => consume_replayWith decSound loadSound regs checked atPC live alignedRA seedSound run vc

/-- A producer-selected seed is an input to replay. This adapter uses it only
    after the checked point and environment translation establish its truth. -/
theorem replayPrefix_of_point {c : Code} {D : Dom} {cuts : List (Word × Nat)}
    {fuel : Nat} {pc : Word} {seed : Path} {tree : Gen.Replay}
    {dec : Path → Tm → Option Bool} {loads : Path → LdOp → Tm → Tm → Tm}
    {outs : List (Side × Path)} {f : Typed.Fn} {T : Typed.TokEnv}
    {a : Typed.Val × Typed.TokFp} {s0 s : State}
    {side : Bool} {facts : List Tm} {translate : Tm → Option Tm} {Post : State → Prop}
    (decSound : DecSound dec) (loadSound : LdSound loads)
    (regs : List Reg) (checked : replaySegmentWith c D cuts dec loads fuel pc seed tree = some outs)
    (points : PointsHold f T a s0 c D) (history : Steps c D s0 s)
    (structureOk : f.StructSpec) (atPC : s.pc = pc) (live : s.exit = none)
    (alignedRA : aligned (s.reg 1) 4) (pointChecked : uniCheck side f pc facts = true)
    (computed : translatePointSeed translate facts = some seed)
    (sound : ∀ t ∈ facts, ∀ result, translate t = some result →
      t.B (uniEnv side s0 s) = true → result.B (entryEnv s) = true)
    (vc : SegmentVC regs outs s Post) : ReplayPrefix c D s Post :=
  fun run => consume_replayWith decSound loadSound regs checked atPC live alignedRA
    (translatePointSeed_of_point points history structureOk atPC live pointChecked computed sound) run vc

/-- Adapt a checked call (including its exit policy) or block proof to the
    run threaded by replay. Strengthen its ordinary Lean postcondition
    with the checked endpoint frame when the next segment needs one. -/
def ReplaySummary (c : Code) (D : Dom) (s : State) (Post : State → Prop) : Prop :=
  ∀ {n sf}, Gen.RunN (M := traceMach s.trace) c D n s sf →
    ∃ u m, Post u ∧ Steps c D s u ∧ m ≤ n ∧
      Gen.RunN (M := traceMach u.trace) c D m u sf

theorem ReplaySummary.of_reach {c : Code} {D : Dom} {s : State} {Post : State → Prop}
    (summary : Reach c Perm.top D Post s) : ReplaySummary c D s Post := by
  intro n sf run
  have core := reach_iff_core_live.mp summary
  obtain ⟨u, m, h, took, le, tail⟩ := core.consumeRun run
  exact ⟨u, m, h, steps_of_gen (tr := s.trace) took, le, tail⟩

/-- Normal summary returns establish the suffix precondition and an endpoint
    frame. Alternate prefix outcomes and summary exits have separate
    postconditions. The result keeps the full concrete prefix and progress
    even when a summary finishes immediately. -/
theorem replay_summary_replay {c : Code} {D : Dom} {s : State}
    {Cut PrefixExit Post : State → Prop}
    {Resume Early : State → State → Prop}
    {writes : State → State → Footprint}
    (prefixPlan : ReplayPrefix c D s (fun t => Cut t ∨ PrefixExit t))
    (summary : ∀ t, Cut t → ReplaySummary c D t (fun u =>
      (Resume t u ∧ WriteFrame (writes t u) t u) ∨ Early t u))
    (suffix : ∀ t u, Cut t → Resume t u → WriteFrame (writes t u) t u →
      ReplayPrefix c D u Post)
    (alternate : ∀ t, PrefixExit t → Post t)
    (early : ∀ t u, Cut t → Early t u → Post u) :
    ReplayPrefix c D s Post := by
  intro n sf run
  obtain ⟨t, k, ht, first, progress, rest⟩ := prefixPlan run
  rcases ht with cut | stopped
  · obtain ⟨u, m, hu, mid, le, rest'⟩ := summary t cut rest
    rcases hu with ⟨resume, frame⟩ | stopped
    · obtain ⟨v, l, hv, last, lt, tail⟩ := suffix t u cut resume frame rest'
      exact ⟨v, l, hv, first.trans (mid.trans last), by omega, tail⟩
    · exact ⟨u, m, early t u cut stopped, first.trans mid, by omega, rest'⟩
  · exact ⟨t, k, alternate t stopped, first, progress, rest⟩

/-- The ordinary memory predicate established at a summary return can
    discharge suffix seed facts, using the summary or suffix endpoint frame. -/
theorem replaySeed_of_frame {reads writes : Footprint} {P : Mem → Prop}
    {t u : State} {seed : Path}
    (frame : WriteFrame writes t u) (locality : ReadsOnly reads P)
    (disjoint : Footprint.Disjoint reads writes) (established : P t.mem)
    (seedOf : P u.mem → seed.Holds (entryEnv u)) :
    seed.Holds (entryEnv u) :=
  seedOf (frame.transport locality disjoint established)

end NoCompiler.Rel
