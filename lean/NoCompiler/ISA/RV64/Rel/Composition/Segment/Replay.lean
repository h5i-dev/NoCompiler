import NoCompiler.ISA.RV64.Rel.Checker.Replay
import NoCompiler.ISA.RV64.Rel.Composition.Segment.VC
open NoCompiler.ISA.RV64

namespace NoCompiler.ISA.RV64.Rel
open NoCompiler.Rel

/-- Consume the certified prefix using the same ordinary Lean path VCs as
    symbolic discovery. The caller provides the input seed's semantics and a
    concrete run, typically obtained from a checked typed execution. -/
theorem consume_replayWith {c : Code} {D : Dom} {cuts : List (Word × Nat)}
    {fuel : Nat} {pc : Word} {seed : Path} {tree : Gen.Replay}
    {dec : Path → Tm → Option Bool} {loads : Path → LdOp → Tm → Tm → Tm}
    {outs : List (Side × Path)} {s sf : State} {n : Nat} {Post : State → Prop}
    (decSound : DecSound dec) (loadSound : LdSound loads)
    (regs : List Reg) (checked : replaySegmentWith c D cuts dec loads fuel pc seed tree = some outs)
    (atPC : s.pc = pc) (live : s.exit = none) (alignedRA : aligned (s.reg 1) 4)
    (seedSound : seed.Holds (entryEnv s))
    (run : Gen.RunN (M := traceMach s.trace) c D n s sf)
    (vc : SegmentVC regs outs s Post) :
    ∃ u m, Post u ∧ Steps c D s u ∧ m < n ∧ Gen.RunN (M := traceMach u.trace) c D m u sf := by
  have rep : Gen.Rep (traceMach s.trace) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (entryEnv s) (entrySide pc) s :=
    ⟨atPC, live, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), rfl, trivial, rfl⟩
  obtain ⟨o, ho, path, u, m, repr, rest, progress, taken⟩ :=
    Gen.replay_sound (traceSym s.trace) { segmentCfg c D cuts with dec := dec, ldf := loads }
      rfl decSound loadSound replayStamp (show aligned ((entryEnv s).w 1) 4 from alignedRA)
      rfl _ _ _ _ _ _ checked s n rep seedSound run
  have exitRep := sideRep_of_rep repr
  exact ⟨u, m, ObservationVCs.sound vc _ (List.mem_map_of_mem ho) u
    (SegmentObservation.of_rep path exitRep), steps_of_gen taken, progress, exitRep.2.2.1 ▸ rest⟩

theorem consume_replay {c : Code} {D : Dom} {cuts : List (Word × Nat)}
    {fuel : Nat} {pc : Word} {seed : Path} {tree : Gen.Replay}
    {outs : List (Side × Path)} {s sf : State} {n : Nat} {Post : State → Prop}
    (regs : List Reg) (checked : replaySegment c D cuts fuel pc seed tree = some outs)
    (atPC : s.pc = pc) (live : s.exit = none) (alignedRA : aligned (s.reg 1) 4)
    (seedSound : seed.Holds (entryEnv s))
    (run : Gen.RunN (M := traceMach s.trace) c D n s sf)
    (vc : SegmentVC regs outs s Post) :
    ∃ u m, Post u ∧ Steps c D s u ∧ m < n ∧ Gen.RunN (M := traceMach u.trace) c D m u sf :=
  consume_replayWith lookup_sound (fun ρ _ op mem addr _ => nf_eval ρ (.ld op mem addr))
    regs checked atPC live alignedRA seedSound run vc

end NoCompiler.ISA.RV64.Rel
