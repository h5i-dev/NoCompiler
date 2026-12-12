import NoCompiler.ISA.RV64.Rel.Composition.Segment.Replay
import NoCompiler.Deployment.Link.RegionSlice
import NoCompiler.Deployment.RV64.Elf.Basic
open NoCompiler.ISA.RV64

namespace NoCompiler.ISA.RV64.Rel
open NoCompiler.Rel
open Deployment NoCompiler.Deployment.RV64.Elf

/-- Fetch from the effective executable, file-backed LOAD. All four bytes
    must belong to that mapping before an ordinary instruction can bind. -/
def replayElfFetch (headers : ElfHeaders) (get : Nat → Option UInt8)
    (pc : Word) : Option (NoCompiler.ISA.RV64.Mixed.Width × BitVec 32) := do
  let seg ← headers.segments.reverse.find? (fun s => s.pagesContain linux4K pc.toNat)
  if !(aligned pc 4) || !seg.executable || !seg.fileContainsRange pc.toNat 4 then none else
    fetchG (fun i => (get (seg.fileOffset + (pc.toNat - seg.address) + i)).map toByte) pc pc

/-- Check an independently supplied region against ELF headers and bytes.
    A failed header parse, width check or encoding comparison rejects it. -/
def replayElfBound (size : Nat) (get : Nat → Option UInt8) (code : Code) : Bool :=
  match parseElfHeaders linux4K 243 size (readBytesLEFrom get) with
  | none => false
  | some headers => bindF (replayElfFetch headers get) code

theorem replayElfBound_fetch {size get code pc w}
    (bound : replayElfBound size get code = true) (word : code.fetch pc = some w)
    (decoded : (decode w).isSome) :
    ∃ headers, parseElfHeaders linux4K 243 size (readBytesLEFrom get) = some headers ∧
      replayElfFetch headers get pc = some (.ordinary, w) := by
  unfold replayElfBound at bound
  split at bound
  · contradiction
  · rename_i headers parsed
    refine ⟨headers, parsed, ?_⟩
    unfold Code.fetch at word
    dsimp only at word
    split at word
    · rename_i aligned
      let k := (pc - code.base).toNat / 4
      have kw : code.words[k]? = some w := word
      have hk := (Array.getElem?_eq_some_iff.mp kw).1
      have addr : pc = code.base + BitVec.ofNat 64 (4*k) := by
        dsimp only [k]
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero aligned), BitVec.ofNat_toNat]
        bv_omega
      have h := List.all_eq_true.mp bound k (List.mem_range.mpr hk)
      rw [kw] at h
      rw [addr]
      obtain none | checked := Bool.or_eq_true_iff.mp h
      · simp [Option.isNone_iff_eq_none.mp none] at decoded
      · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    · cases word

/-- The same ELF certificate binds any concrete mixed image whose fetch is
    the effective ELF fetch on the selected words. The caller can establish
    this premise once for a linked segment and reuse it at every cutpoint. -/
theorem replayElfBound_bindB {size get code img headers}
    (bound : replayElfBound size get code = true)
    (parsed : parseElfHeaders linux4K 243 size (readBytesLEFrom get) = some headers)
    (image : ∀ pc w, replayElfFetch headers get pc = some (.ordinary, w) →
      NoCompiler.ISA.RV64.Mixed.Image.fetch img pc = some (.ordinary, w)) :
    NoCompiler.Deployment.RV64.bindB img code = true := by
  rw [bindB_eq]
  unfold replayElfBound at bound
  rw [parsed] at bound
  apply List.all_eq_true.mpr
  intro k hk
  have h := List.all_eq_true.mp bound k hk
  change (match code.words[k]? with
    | none => false
    | some w => (decode w).isNone ||
        ((replayElfFetch headers get (code.base + BitVec.ofNat 64 (4*k)) == some (.ordinary, w)) &&
        NoCompiler.ISA.RV64.Mixed.decodeOrdinary w == (decode w).map .integer && decode w != some .ecall)) = true at h
  cases hword : code.words[k]? with
  | none => simp [hword] at h
  | some w =>
    rw [hword] at h
    simp only at h ⊢
    obtain none | checked := Bool.or_eq_true_iff.mp h
    · exact Bool.or_eq_true_iff.mpr (.inl none)
    obtain ⟨both, noSys⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨found, decoded⟩ := Bool.and_eq_true_iff.mp both
    exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨beq_iff_eq.mpr (image _ _ (beq_iff_eq.mp found)), decoded⟩, noSys⟩))

/-- The replay prefix executes on a concrete mixed image with the same
    fetched encodings. The supplied integer run identifies the suffix,
    while the prefix is also a proof in mixed-machine semantics. -/
theorem consume_bound_mixed_replay {img : NoCompiler.ISA.RV64.Mixed.Image}
    {c : Code} {D : Dom} {cuts : List (Word × Nat)} {fuel : Nat}
    {pc : Word} {seed : Path} {tree : Gen.Replay}
    {dec : Path → Tm → Option Bool} {loads : Path → LdOp → Tm → Tm → Tm}
    {outs : List (Side × Path)} {s sf : State} {n : Nat} {Post : State → Prop}
    (bound : NoCompiler.Deployment.RV64.bindB img c = true) (initial : NoCompiler.ISA.RV64.Mixed.State)
    (decSound : DecSound dec) (loadSound : LdSound loads)
    (regs : List Reg) (checked : replaySegmentWith c D cuts dec loads fuel pc seed tree = some outs)
    (atPC : s.pc = pc) (live : s.exit = none) (alignedRA : aligned (s.reg 1) 4)
    (seedSound : seed.Holds (entryEnv s))
    (run : Gen.RunN (M := traceMach s.trace) c D n s sf)
    (vc : SegmentVC regs outs s Post) :
    ∃ u m, Post u ∧ Core.Steps (NoCompiler.ISA.RV64.Mixed.Step img Perm.top)
        (fun v => D.mem v.integer.pc) { initial with integer := s } { initial with integer := u } ∧
      m < n ∧ Gen.RunN (M := traceMach u.trace) c D m u sf := by
  obtain ⟨u, m, post, path, progress, tail⟩ :=
    consume_replayWith decSound loadSound regs checked atPC live alignedRA seedSound run vc
  refine ⟨u, m, post, ?_, progress, tail⟩
  clear atPC live alignedRA seedSound run vc post tail progress
  induction path with
  | refl => exact .refl _
  | step inside st _ ih => exact .step inside (NoCompiler.Deployment.RV64.step_lift bound st initial) ih

/-- Use a small checked replay on the actual run of an enclosing integer
    code image. A missing slice word cannot justify a local step. -/
def sliceReplayMach (full : Code) (tr : List Event) : Gen.Mach :=
  { traceMach tr with step := fun _ => Step full Perm.top }

def sliceReplayIsa (part : Code) : Gen.Isa :=
  { NoCompiler.ISA.RV64.Rel.Lowered.isa with sym := fun _ ld pc side =>
    if (part.fetch pc).isSome then NoCompiler.ISA.RV64.Rel.Lowered.isa.sym part ld pc side else .stuck }

theorem sliceReplaySym {full part : Code} (tr : List Event)
    (agree : ∀ pc w, part.fetch pc = some w → full.fetch pc = some w) :
    Gen.Sym (sliceReplayMach full tr) (sliceReplayIsa part) := by
  let h := traceSym tr
  refine ⟨h.ra_lt, h.sp_lt, h.inDom_iff, h.cutOk_sound, ?_, h.calls_ok⟩
  intro _ ld ρ σ s u pc loads rep here ra uf step
  change Gen.Covers (sliceReplayMach full tr) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra ρ u
    (if (part.fetch pc).isSome then NoCompiler.ISA.RV64.Rel.Lowered.isa.sym part ld pc σ else .stuck)
  cases word : part.fetch pc with
  | none => simp [Gen.Covers]
  | some w =>
    simp only [Option.isSome_some, ite_true]
    have same : NoCompiler.ISA.RV64.Rel.Lowered.isa.sym part ld pc σ = NoCompiler.ISA.RV64.Rel.Lowered.isa.sym full ld pc σ := by
      unfold NoCompiler.ISA.RV64.Rel.Lowered.isa NoCompiler.ISA.RV64.Rel.Lowered.symL Code.instr
      simp only [word, agree _ _ word]
    rw [same]
    exact h.sound full ld ρ σ s u pc loads rep here ra uf step

def replaySliceWith (part : Code) (D : Dom) (cuts : List (Word × Nat))
    (dec : Path → Tm → Option Bool) (loads : Path → LdOp → Tm → Tm → Tm)
    (fuel : Nat) (pc : Word) (seed : Path) (tree : Gen.Replay) : Gen.ReplayOut :=
  Gen.replay (sliceReplayIsa part) { segmentCfg part D cuts with dec := dec, ldf := loads }
    replayStamp fuel [] (entrySide pc) seed tree

theorem consume_replaySliceWith {full part : Code} {D : Dom} {cuts : List (Word × Nat)}
    {fuel : Nat} {pc : Word} {seed : Path} {tree : Gen.Replay}
    {dec : Path → Tm → Option Bool} {loads : Path → LdOp → Tm → Tm → Tm}
    {outs : List (Side × Path)} {s sf : State} {n : Nat} {Post : State → Prop}
    (agree : ∀ pc w, part.fetch pc = some w → full.fetch pc = some w)
    (decSound : DecSound dec) (loadSound : LdSound loads)
    (regs : List Reg) (checked : replaySliceWith part D cuts dec loads fuel pc seed tree = some outs)
    (atPC : s.pc = pc) (live : s.exit = none) (alignedRA : aligned (s.reg 1) 4)
    (seedSound : seed.Holds (entryEnv s))
    (run : Gen.RunN (M := traceMach s.trace) full D n s sf)
    (vc : SegmentVC regs outs s Post) :
    ∃ u m, Post u ∧ Steps full D s u ∧ m < n ∧ Gen.RunN (M := traceMach u.trace) full D m u sf := by
  have rep : Gen.Rep (sliceReplayMach full s.trace) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (entryEnv s) (entrySide pc) s :=
    ⟨atPC, live, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), rfl, trivial, rfl⟩
  obtain ⟨o, ho, path, u, m, repr, rest, progress, taken⟩ :=
    Gen.replay_sound (sliceReplaySym s.trace agree)
      { segmentCfg part D cuts with dec := dec, ldf := loads }
      rfl decSound loadSound replayStamp (show aligned ((entryEnv s).w 1) 4 from alignedRA)
      rfl _ _ _ _ _ _ checked s n rep seedSound run
  have repr' : Gen.Rep (traceMach s.trace) 1 (entryEnv s) o.1 u := by
    obtain ⟨pc, live, regs, flags, mem, extra⟩ := repr
    exact ⟨pc, live, regs, flags, mem, extra⟩
  have exitRep := sideRep_of_rep repr'
  exact ⟨u, m, ObservationVCs.sound vc _ (List.mem_map_of_mem ho) u
    (SegmentObservation.of_rep path exitRep), steps_of_gen (tr := s.trace) taken,
      progress, rest⟩

end NoCompiler.ISA.RV64.Rel
