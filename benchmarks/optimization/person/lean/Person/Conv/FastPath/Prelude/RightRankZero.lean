import Person.Conv.FastPath.Right.Segment
import Person.Conv.FastPath.Prelude.InitialMap
open NoCompiler.ISA.RV64

/-! Close the rank arithmetic at the candidate's first cell once the
cut's saved slots and buffer contents are identified by the replay. -/
namespace Person.Conv.FastPath.Prelude.RightRankZero
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder
open Person.Fast.PairCellRightSegment

abbrev mach := NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u

/-- Rank arithmetic at the first cell uses only counts and the four
arithmetic cut facts. Output placement is independent of the rank. -/
theorem first_rank {ρ : Env} {v : State}
    (firstPair : ρ.w 39 = 0) (count : v.reg 20 = ρ.w 41)
    (pixels : (0 : Word) < ρ.w 41)
    (channels : (2 : Word) ≤ ρ.w 30) (channelsMax : ρ.w 30 ≤ 256)
    (savedChannels : loadVal .ld v.mem (v.reg 2 + 128) = ρ.w 30)
    (even : (Tm.br .beq (.rop .and (.var 30) (.lit 1)) (.lit 0)).B ρ = true)
    (dims : (Tm.br .beq (.var 41) (.rop .mul (.var 3) (.var 4))).B ρ = true)
    (H : (Tm.bnot (.br .bltu (.lit 128) (.var 3))).B ρ = true)
    (W : (Tm.bnot (.br .bltu (.lit 128) (.var 4))).B ρ = true) :
    ∃ N, 0 < N ∧ (spec.rank.eval (mach.reg v) (mach.mem v) ρ.w).toNat = 0 ∧
      (spec.N.eval (mach.reg v) (mach.mem v) ρ.w).toNat = N := by
  have rankZero : (spec.rank.eval (mach.reg v) (mach.mem v) ρ.w).toNat = 0 := by
    change (ρ.w 39 * ρ.w 41 + ρ.w 41 + 0xffffffffffffffff#64 * v.reg 20).toNat = 0
    rw [firstPair, count]
    bv_omega
  let N := (evalRW .srlw (ρ.w 30) 1#64 * ρ.w 41).toNat
  have nEq : (spec.N.eval (mach.reg v) (mach.mem v) ρ.w).toNat = N := by
    change (evalRW .srlw (loadVal .ld v.mem (v.reg 2 + 128)) 1#64 * ρ.w 41).toNat = N
    rw [savedChannels]
  simp only [Tm.B_br, Tm.W_var, Tm.W_rop, Tm.W_lit, evalBr, evalR, beq_iff_eq] at even
  have lo : 2 ≤ (ρ.w 30).toNat := BitVec.le_def.mp channels
  have hi : (ρ.w 30).toNat ≤ 256 := BitVec.le_def.mp channelsMax
  have twice := (Person.NestArith.srlw_half (ρ.w 30) hi even).2
  have half : 0 < (evalRW .srlw (ρ.w 30) 1#64).toNat := by omega
  have positive : 0 < N := by
    have p : 0 < (ρ.w 41).toNat := BitVec.lt_def.mp pixels
    change 0 < ((evalRW .srlw (ρ.w 30) 1#64).toNat * (ρ.w 41).toNat) % 2 ^ 64
    simp only [Tm.B_br, Tm.B_bnot, Tm.W_var, Tm.W_rop, Tm.W_lit, evalBr, evalR,
      beq_iff_eq, Bool.not_eq_true', BitVec.ult] at dims H W
    have hH : (ρ.w 3).toNat ≤ 128 := Nat.le_of_not_gt (of_decide_eq_false H)
    have hW : (ρ.w 4).toNat ≤ 128 := Nat.le_of_not_gt (of_decide_eq_false W)
    have pq := Nat.mul_le_mul hH hW
    have pixelBound : (ρ.w 41).toNat ≤ 16384 := by
      rw [dims, BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
      exact pq
    have halfBound : (evalRW .srlw (ρ.w 30) 1#64).toNat ≤ 128 := by omega
    have total := Nat.mul_le_mul halfBound pixelBound
    rw [Nat.mod_eq_of_lt (by omega)]
    exact Nat.mul_pos half p
  exact ⟨N, positive, rankZero, nEq⟩

theorem inv_of_first_cut {w : Nat → Word} {ρ : Env} {v : State}
    (cut : CutHolds (M := mach) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra spec.C ρ (ρ.w NoCompiler.ISA.RV64.Rel.Lowered.isa.ra) v v)
    (alignedLink : aligned (ρ.w 1) 4)
    (uf : ρ.u = mach.uf)
    (baseRegs : ∀ i, i < 32 → ρ.w i = w i)
    (firstPair : ρ.w 39 = 0) (firstPixel : ρ.w 40 = 0)
    (pixels : (0 : Word) < ρ.w 41)
    (channels : (2 : Word) ≤ ρ.w 30)
    (channelsMax : ρ.w 30 ≤ 256)
    (savedChannels : loadVal .ld v.mem (v.reg 2 + 128) = ρ.w 30)
    (buffers : ∀ B ∈ spec.bufs, B.Holds spec.C.mem ρ) :
    ∃ N, 0 < N ∧ spec.Inv mach NoCompiler.ISA.RV64.Rel.Lowered.isa w N 0 v := by
  have count : v.reg 20 = ρ.w 41 := by
    have h := cut.2.2.2.2.2.2.1 (20, .rop .sub (.var 41) (.var 40)) (by decide +kernel)
    change v.reg 20 = ρ.w 41 - ρ.w 40 at h
    simpa [firstPixel] using h
  have facts := cut.2.2.2.2.2.2.2.2.2.2
  obtain ⟨N, positive, rankZero, nEq⟩ := first_rank firstPair count pixels channels channelsMax
    savedChannels
    (facts (.br .beq (.rop .and (.var 30) (.lit 1)) (.lit 0)) (by decide +kernel))
    (facts (.br .beq (.var 41) (.rop .mul (.var 3) (.var 4))) (by decide +kernel))
    (facts (.bnot (.br .bltu (.lit 128) (.var 3))) (by decide +kernel))
    (facts (.bnot (.br .bltu (.lit 128) (.var 4))) (by decide +kernel))
  exact ⟨N, positive, ⟨ρ, cut, alignedLink, uf, baseRegs, rankZero, nEq, buffers⟩⟩

#print axioms inv_of_first_cut
end Person.Conv.FastPath.Prelude.RightRankZero

namespace Person.Conv.FastPath.Prelude.RightRankZero
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder
open Person.Fast.PairCellRightSegment
open Person.Conv.FastPath.Prelude.InitialMap (Ready RankZero MapEntry RepackedHead Packed J)

private theorem pack_source {p : Env} {t : State} (entry : MapEntry p t) :
    p.m J.C.mem = t.mem := by
  obtain ⟨r, head, _, _, _, _, _, preserved⟩ := entry.inv
  have mem : t.mem = r.m J.C.mem := head.2.2.2.2.2.2.2.2.1
  rw [mem]
  funext x
  exact (preserved.1 x (by simp)).symm

set_option maxRecDepth 12000 in
private theorem filter_frame {p : Env} {t v : State}
    (entry : MapEntry p t)
    (baseEq : J.base.W p = t.reg 2 + 136) (depthBound : (J.NN p).toNat ≤ 256)
    (frame : NoCompiler.Machine.MemoryFrame (Person.Conv.FastPath.Prelude.InitialMap.scratch (t.reg 2) ++ Person.Conv.FastPath.Prelude.InitialMap.packRegion p)
      t.mem v.mem) {i : Word} (hi : i < p.w 35) :
    v.mem (p.w 34 + i) = t.mem (p.w 34 + i) ∧
      v.mem (p.w 34 + p.w 35 + i) = t.mem (p.w 34 + p.w 35 + i) := by
  obtain ⟨r, head, _, _, _, _, pin, _⟩ := entry.inv
  have facts := head.2.2.2.2.2.2.2.2.2.2
  have sp := head.2.2.2.2.2.2.1 (2, .var 33) (by decide +kernel)
  change t.reg 2 = r.w 33 at sp
  rw [pin 33 (by decide +kernel)] at sp
  have top := facts (.br .bltu (.var 33) (.lit 0x1000000000000000)) (by decide +kernel)
  have side := facts Person.Conv.FastPath.Prelude.InitialMapRows.factFilter (by simp)
  have nowrap := facts Person.Conv.FastPath.Prelude.InitialMapRows.factNoWrap (by simp)
  rw [Person.Conv.FastPath.Prelude.InitialMapRows.factFilter, orT_B, Bool.or_eq_true] at side
  change BitVec.ult (r.w 33) 0x1000000000000000#64 = true at top
  change (!(BitVec.ult (r.w 34 + 2#64 * r.w 35 - 1#64) (r.w 34))) = true at nowrap
  change (!(BitVec.ult (r.w 33) (r.w 34 + 2#64 * r.w 35))) = true ∨
    (!(BitVec.ult (r.w 34) (r.w 33 + 0x950#64))) = true at side
  simp only [BitVec.ult] at top nowrap side
  simp at top nowrap side
  have e33 : r.w 33 = t.reg 2 := (pin 33 (by decide +kernel)).trans sp.symm
  simp only [e33, pin 34 (by decide +kernel), pin 35 (by decide +kernel)] at top nowrap side
  have bound : (p.w 35).toNat ≤ 256 := by
    have h := depthBound
    change (p.w 35 - 0#64).toNat ≤ 256 at h
    simpa only [BitVec.sub_zero] using h
  have hi' := BitVec.lt_def.mp hi
  have outside (x : Word) (hx : x.toNat < (t.reg 2).toNat ∨ (t.reg 2).toNat + 2384 ≤ x.toNat) :
      ¬ NoCompiler.Machine.Footprint.mem (Person.Conv.FastPath.Prelude.InitialMap.scratch (t.reg 2) ++ Person.Conv.FastPath.Prelude.InitialMap.packRegion p) x := by
    rintro ⟨region, member, hit⟩
    simp only [List.mem_append, Person.Conv.FastPath.Prelude.InitialMap.scratch, Person.Conv.FastPath.Prelude.InitialMap.packRegion,
      List.mem_singleton] at member
    rcases member with rfl | rfl
    · change (x - (t.reg 2 + 72#64)).toNat < 56 at hit
      bv_omega
    · change (x - J.base.W p).toNat < 8 * (J.NN p).toNat at hit
      rw [baseEq] at hit
      have size := depthBound
      bv_omega
  exact ⟨frame _ (outside _ (by bv_omega)), frame _ (outside _ (by bv_omega))⟩

/-- The reorder buffer is the checked MapSpec buffer at the current
pair's actual source address, regardless of the channel index. -/
theorem buffers_of_pair_map {p r : Env} {t v : State}
    (entry : MapEntry p t) (packedWords : Packed p v.mem)
    (baseEq : J.base.W p = t.reg 2 + 136) (depthBound : (J.NN p).toNat ≤ 256)
    (frame : NoCompiler.Machine.MemoryFrame (Person.Conv.FastPath.Prelude.InitialMap.scratch (t.reg 2) ++ Person.Conv.FastPath.Prelude.InitialMap.packRegion p)
      t.mem v.mem)
    (sp : r.w 2 = t.reg 2)
    (filter : r.w 16 + 2#64 * r.w 39 * r.w 31 = p.w 34)
    (depth : r.w 31 = p.w 35)
    (mem : r.m spec.C.mem = v.mem) :
    ∀ B ∈ spec.bufs, B.Holds spec.C.mem r := by
  intro B member i index
  change B ∈ [spec.bufs[0]'(by decide +kernel)] at member
  cases List.mem_singleton.mp member
  change i < r.w 31 at index
  rw [depth] at index
  have packed := packedWords i (by change i < p.w 35 - 0#64; rwa [BitVec.sub_zero])
  have base : J.base.W p = r.w 2 + 136 := baseEq.trans (congrArg (· + 136) sp.symm)
  rw [base] at packed
  change loadVal .ld (r.m spec.C.mem) (r.w 2 + 136 + 8 * i) =
    ((loadVal .lb (r.m 1) (r.w 16 + 2#64 * r.w 39 * r.w 31 + r.w 31 + i)) <<< 24) +
    loadVal .lb (r.m 1) (r.w 16 + 2#64 * r.w 39 * r.w 31 + i)
  have mv : spec.C.mem = 1 := by decide +kernel
  rw [← mv, mem, filter, depth]
  change BitVec.ofNat 64 (Machine.readLE v.mem (r.w 2 + 136 + 8 * i) 8) = _
  rw [packed, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change ((loadVal .lb (p.m J.C.mem) (p.w 34 + p.w 35 + (0#64 + i))) <<< 24) +
    loadVal .lb (p.m J.C.mem) (p.w 34 + (0#64 + i)) = _
  rw [BitVec.zero_add, pack_source entry]
  obtain ⟨low, high⟩ := filter_frame (p := p) (t := t) (v := v) entry baseEq depthBound frame index
  simp only [loadVal, Machine.readLE, low, high]

theorem buffers_of_map {p r : Env} {t v : State}
    (ready : Ready p t) (rank : RankZero p t v)
    (sp : r.w 2 = t.reg 2) (filter : r.w 16 = p.w 34)
    (depth : r.w 31 = p.w 35) (pair : r.w 39 = 0)
    (mem : r.m spec.C.mem = v.mem) :
    ∀ B ∈ spec.bufs, B.Holds spec.C.mem r := by
  refine buffers_of_pair_map (p := p) (r := r) (t := t) (v := v) ready.toMapEntry rank.packed rank.baseEq rank.bound rank.frame sp ?_ depth mem
  rw [pair, ← filter]
  simp

theorem buffers_of_repack {p r : Env} {t v : State}
    (entry : MapEntry p t) (head : RepackedHead p t v)
    (sp : r.w 2 = t.reg 2)
    (filter : r.w 16 + 2#64 * r.w 39 * r.w 31 = p.w 34)
    (depth : r.w 31 = p.w 35) (mem : r.m spec.C.mem = v.mem) :
    ∀ B ∈ spec.bufs, B.Holds spec.C.mem r :=
  buffers_of_pair_map (p := p) (r := r) (t := t) (v := v) entry head.packed head.baseEq head.bound head.frame sp filter depth mem

theorem cutMem_of_reads {r : Env} {m : Mem} {mv : Nat}
    {slots : List (Tm × Nat × Tm)} (base : r.m mv = m)
    (reads : ∀ q ∈ slots, q.2.1 = 8 ∧
      loadVal .ld m (q.1.W r) = q.2.2.W r) :
    (cutMem slots mv).M r = m := by
  induction slots with
  | nil => exact base
  | cons q slots ih =>
    have tail := ih (fun t ht => reads t (List.mem_cons_of_mem _ ht))
    obtain ⟨width, value⟩ := reads q List.mem_cons_self
    have word := congrArg BitVec.toNat value
    have h : Machine.readLE m (q.1.W r) 8 = (q.2.2.W r).toNat := by
      simpa only [loadVal, read64, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Machine.readLE_lt m (q.1.W r) 8)] using word
    change Machine.writeLE ((cutMem slots mv).M r) (q.1.W r) (q.2.2.W r).toNat q.2.1 = m
    rw [tail, width, ← h]
    funext x
    by_cases overlap : (x - q.1.W r).toNat < 8
    · exact writeLE_readLE _ _ _ _ _ (by decide) overlap
    · exact Machine.writeLE_other _ _ _ _ _ (Nat.le_of_not_gt overlap)

def firstCellFacts : List Tm :=
  [.br .bltu (.var 39) (.lit 128), .br .bltu (.var 40) (.var 41),
   .bnot (.br .bltu (.var 30) (.lit 2)), .bnot (.br .bltu (.lit 256) (.var 30)),
   .br .beq (.rop .and (.var 30) (.lit 1)) (.lit 0), .br .beq (.var 41) (.rop .mul (.var 3) (.var 4)),
   .bnot (.br .bltu (.lit 128) (.var 3)), .bnot (.br .bltu (.lit 128) (.var 4))]

def withFacts (fs : List Tm) : Spec := { spec with C := { spec.C with facts := fs } }

/-- Once the replay pins the registers and saved slots and the data layout
supplies the cut facts, initialize the actual repeated-cell invariant with
the current memory as cut base. The packed buffer follows from MapSpec. -/
theorem inv_of_first_map_cell_with_facts {fs : List Tm} {w : Nat → Word} {p r : Env} {t v : State}
    (ready : Ready p t) (rank : RankZero p t v)
    (mem : r.m spec.C.mem = v.mem)
    (regs : ∀ q ∈ spec.C.regsL, Rel.regN v q.1.val = q.2.W r)
    (slots : ∀ q ∈ spec.C.slotsL, q.2.1 = 8 ∧
      loadVal .ld v.mem (q.1.W r) = q.2.2.W r)
    (facts : ∀ f ∈ fs, f.B r = true)
    (arith : ∀ f ∈ firstCellFacts, f.B r = true)
    (alignedLink : aligned (r.w 1) 4)
    (uf : r.u = mach.uf) (baseRegs : ∀ i, i < 32 → r.w i = w i) :
    ∃ N, 0 < N ∧ (withFacts fs).Inv mach NoCompiler.ISA.RV64.Rel.Lowered.isa w N 0 v := by
  have spReg := regs (2, .var 2) (by decide +kernel)
  change v.reg 2 = r.w 2 at spReg
  have sp := spReg.symm.trans rank.sp
  have depthReg := regs (26, .var 31) (by decide +kernel)
  change v.reg 26 = r.w 31 at depthReg
  have depth := depthReg.symm.trans rank.depth
  have pair : r.w 39 = 0#64 := by
    have slot := (slots (.rop .add (.var 2) (.lit 88), 8,
      .rop .mul (.lit 2) (.var 39)) (by decide +kernel)).2
    change loadVal .ld v.mem (r.w 2 + 88) = 2#64 * r.w 39 at slot
    rw [← spReg, rank.copied _ (by decide +kernel), ready.pairZero] at slot
    have h := arith (.br .bltu (.var 39) (.lit 128)) (by decide +kernel)
    change decide ((r.w 39).toNat < 128) = true at h
    have small := of_decide_eq_true h
    bv_omega
  have pixel : r.w 40 = 0#64 := by
    have slot := (slots (.rop .add (.var 2) (.lit 16), 8, .var 41) (by decide +kernel)).2
    change loadVal .ld v.mem (r.w 2 + 16) = r.w 41 at slot
    rw [← spReg, rank.copied _ (by decide +kernel)] at slot
    have count := regs (20, .rop .sub (.var 41) (.var 40)) (by decide +kernel)
    change v.reg 20 = r.w 41 - r.w 40 at count
    rw [rank.remainingPixels, slot] at count
    bv_omega
  have source := (slots (.rop .add (.var 2) (.lit 72), 8,
    .rop .add (.var 16) (.rop .mul (.rop .mul (.lit 2) (.var 39)) (.var 31)))
    (by decide +kernel)).2
  change loadVal .ld v.mem (r.w 2 + 72) = r.w 16 + 2#64 * r.w 39 * r.w 31 at source
  rw [pair, BitVec.mul_zero, BitVec.zero_mul, BitVec.add_zero, ← spReg] at source
  have filter := source.symm.trans rank.filterSlot
  have memory := cutMem_of_reads mem slots
  have cut : CutHolds (M := mach) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (withFacts fs).C r (r.w NoCompiler.ISA.RV64.Rel.Lowered.isa.ra) v v := by
    exact ⟨rank.pc, rank.pc, rank.live, rank.live, trivial, trivial, regs, regs,
      memory.symm, memory.symm, facts⟩
  have saved := (slots (.rop .add (.var 2) (.lit 128), 8, .var 30) (by decide +kernel)).2
  change loadVal .ld v.mem (r.w 2 + 128) = r.w 30 at saved
  rw [sp, ← rank.sp] at saved
  have pixels : (0#64 : Word) < r.w 41 := by
    have h := arith (.br .bltu (.var 40) (.var 41)) (by decide +kernel)
    change decide ((r.w 40).toNat < (r.w 41).toNat) = true at h
    exact pixel ▸ BitVec.lt_def.mpr (of_decide_eq_true h)
  have channels : (2#64 : Word) ≤ r.w 30 := by
    have h := arith (.bnot (.br .bltu (.var 30) (.lit 2))) (by decide +kernel)
    change (!decide ((r.w 30).toNat < 2)) = true at h
    simp only [Bool.not_eq_true'] at h
    exact BitVec.le_def.mpr (Nat.le_of_not_gt (of_decide_eq_false h))
  have channelsMax : r.w 30 ≤ 256#64 := by
    have h := arith (.bnot (.br .bltu (.lit 256) (.var 30))) (by decide +kernel)
    change (!decide (256 < (r.w 30).toNat)) = true at h
    simp only [Bool.not_eq_true'] at h
    exact BitVec.le_def.mpr (Nat.le_of_not_gt (of_decide_eq_false h))
  have count : v.reg 20 = r.w 41 := by
    have h := regs (20, .rop .sub (.var 41) (.var 40)) (by decide +kernel)
    change v.reg 20 = r.w 41 - r.w 40 at h
    simpa [pixel] using h
  obtain ⟨N, positive, zero, total⟩ := first_rank pair count pixels channels channelsMax saved
    (arith (.br .beq (.rop .and (.var 30) (.lit 1)) (.lit 0)) (by decide +kernel))
    (arith (.br .beq (.var 41) (.rop .mul (.var 3) (.var 4))) (by decide +kernel))
    (arith (.bnot (.br .bltu (.lit 128) (.var 3))) (by decide +kernel))
    (arith (.bnot (.br .bltu (.lit 128) (.var 4))) (by decide +kernel))
  exact ⟨N, positive, ⟨r, cut, alignedLink, uf, baseRegs, zero, total,
    buffers_of_map ready rank sp filter depth pair mem⟩⟩

theorem inv_of_first_map_cell {w : Nat → Word} {p r : Env} {t v : State}
    (ready : Ready p t) (rank : RankZero p t v)
    (mem : r.m spec.C.mem = v.mem)
    (regs : ∀ q ∈ spec.C.regsL, Rel.regN v q.1.val = q.2.W r)
    (slots : ∀ q ∈ spec.C.slotsL, q.2.1 = 8 ∧
      loadVal .ld v.mem (q.1.W r) = q.2.2.W r)
    (facts : ∀ f ∈ spec.C.facts, f.B r = true)
    (alignedLink : aligned (r.w 1) 4)
    (uf : r.u = mach.uf) (baseRegs : ∀ i, i < 32 → r.w i = w i) :
    ∃ N, 0 < N ∧ spec.Inv mach NoCompiler.ISA.RV64.Rel.Lowered.isa w N 0 v := by
  apply inv_of_first_map_cell_with_facts ready rank mem regs slots facts _ alignedLink uf baseRegs
  have subset : firstCellFacts.all (fun f => spec.C.facts.contains f) = true := by decide +kernel
  intro f hf
  exact facts f (List.contains_iff_mem.mp (List.all_eq_true.mp subset f hf))

#print axioms inv_of_first_map_cell
#print axioms buffers_of_map
end Person.Conv.FastPath.Prelude.RightRankZero
