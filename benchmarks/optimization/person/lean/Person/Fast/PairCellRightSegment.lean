import Person.Fast.PairCellDotFold
import NoCompiler.Rel.Reorder.JumpVal
import Person.Nest.CoreL

/-! The candidate's scratch and output footprints at the explored segment ends. -/

namespace Person.Fast.PairCellRightSegment

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder
open NoCompiler.Rel.ReplaceCtxRV64 (domSubAll_sub)
open Person.Fast.R (certSpec replayCode)

def spec : Spec := { certSpec with
  C := { certSpec.C with facts := Person.Fast.PairCellRightFrame.cutFacts }
  ccs := [Person.RqContract.callR0] }

/-- Use the candidate requant's own contract during segment exploration. -/
abbrev dec := decN spec.decX

abbrev ends := spec.endsJ Lowered.isa dec replayCode Person.ConvHot.Drc

def scratchSpec : Spec := { spec with wzone := some (0, 136) }

abbrev cells := spec.cells.map (spec.sT dec)

abbrev End := Rel.Side × Path × List JRec

def scratchStores (e : End) : Bool :=
  (stores e.1.mem).all (fun p => storeOk Lowered.isa dec 0 136 cells e.2.1 p.1 p.2)

private def dotInputs : List (Nat × Tm) :=
  [(32, .lit 0), (33, .lit 0),
   (34, .rop .add (.var 14) (.rop .mul (.var 40) (.var 31))), (35, .var 2)]

private def dotCountTerm : Tm :=
  .ld .ld (.mvar 1) (.rop .add (.var 35) (.lit 112))

private def dotCountCheck (J : SumSpec) (head : Rel.Side) (path : Path) : Bool :=
  let memory := (J.C.memories head head 1).getD (.mvar 1)
  eqUnder dec 3 path (.ld .ld memory (.rop .add (.var 2) (.lit 112))) (.var 42)

def dotEntryOk (e : End) : Bool :=
  e.2.2.any fun r => match r with
    | (.sum J, 0, head) =>
      J.pinOk dec head e.2.1 dotInputs && J.memOk head 136 1 &&
      J.g == (certSpec.jumps[0]'(by decide)).g && J.k == 32 && J.a == 33 && !J.w32 &&
      J.N == dotCountTerm && dotCountCheck J head e.2.1
    | _ => false

/-- After a non-repacking visit the channel-pair index at the next cut is
the same as at the current cut. -/
def channelBinding (e : End) : Bool :=
  let term := match mapRecs e.2.2 with
    | [] => Tm.var 39
    | _ => Tm.rop .add (.var 39) (.lit 1)
  pin spec.C [] e.1 e.1 39 == some term

private def mapFootprint (e : End) : Bool :=
  match mapRecs e.2.2 with
  | [] => scratchSpec.writesOk Lowered.isa dec e
  | [(_, _, head)] =>
    (stores head.mem).all (fun p => storeOk Lowered.isa dec 0 136 cells e.2.1 p.1 p.2)
  | _ => false

def footprints : Bool :=
  !ends.isEmpty && ends.all fun e =>
    scratchStores e && dotEntryOk e && channelBinding e && mapFootprint e

set_option maxRecDepth 200000
set_option maxHeartbeats 0 in
theorem footprints_checked : footprints = true := by native_decide

theorem dec_sound : DecSound dec := decN_sound spec.decX_sound

theorem calls :
    CallsOk (Lowered.machU Person.RqContract.u) Lowered.isa.ra
      (spec.cfg Lowered.isa replayCode Person.ConvHot.Drc) := by
  intro C member
  change C ∈ [Person.RqContract.callR0] at member
  cases List.mem_singleton.mp member
  change CallC.Sem (Lowered.machU Person.RqContract.u) Lowered.isa.ra
    Person.ConvFinal.cRcF Person.ConvHot.Drc Person.RqContract.callR0
  have included := domSubAll_sub (D' := Person.RqContract.DL) (D := Person.ConvHot.Drc)
    (by native_decide)
  have bound := Person.ConvCodes.instrEqDom_sound
    (c := Person.RqFastL4.codeR) (c' := Person.ConvFinal.cRcF) (D := Person.RqContract.DL)
    (by native_decide)
  apply CallC.sem_extend Person.RqContract.rqR0_sem
  · intro state live
    exact ⟨included state.pc live.1, live.2⟩
  · intro state next live
    change Step Person.RqFastL4.codeR Perm.top state next ↔
      Step Person.ConvFinal.cRcF Perm.top state next
    constructor
    · intro step
      cases step with
      | exec h fetch perm effect => exact .exec h ((bound state live).symm.trans fetch) perm effect
      | sys h fetch perm effect => exact .sys h ((bound state live).symm.trans fetch) perm effect
    · intro step
      cases step with
      | exec h fetch perm effect => exact .exec h ((bound state live).trans fetch) perm effect
      | sys h fetch perm effect => exact .sys h ((bound state live).trans fetch) perm effect

private theorem footprint_at {e : End} (he : e ∈ ends) :
    ((scratchStores e = true ∧ dotEntryOk e = true) ∧ channelBinding e = true) ∧
      mapFootprint e = true := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp footprints_checked).2 e he
  simpa only [Bool.and_eq_true] using h

theorem scratchStores_checked {e : End} (he : e ∈ ends) :
    scratchStores e = true := (footprint_at he).1.1.1

theorem dot_entry {e : End} (he : e ∈ ends) {ρ : Env} (path : e.2.1.Holds ρ) :
    ∃ J head, (Jmp.sum J, 0, head) ∈ e.2.2 ∧
      J.g = (certSpec.jumps[0]'(by decide)).g ∧ J.k = 32 ∧ J.a = 33 ∧ J.w32 = false ∧
      J.memOk head 136 1 = true ∧ J.N.W (J.bEnv head ρ) = ρ.w 42 ∧
      ∀ q ∈ dotInputs, (J.bEnv head ρ).w q.1 = q.2.W ρ := by
  have h := (footprint_at he).1.1.2
  obtain ⟨⟨jump, depth, head⟩, member, checked⟩ := List.any_eq_true.mp h
  cases jump with
  | map J => simp at checked
  | sum J =>
    cases depth with
    | succ depth => simp at checked
    | zero =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at checked
      obtain ⟨⟨⟨⟨⟨⟨⟨pin, mem⟩, g⟩, k⟩, a⟩, wide⟩, bound⟩, count⟩ := checked
      have pins := J.pinOk_w dec_sound pin path
      have sp : (J.bEnv head ρ).w 35 = ρ.w 2 := pins (35, .var 2) (by decide)
      have memory :
          (J.bEnv head ρ).m 1 = ((J.C.memories head head 1).getD (.mvar 1)).M ρ := by
        simp only [SumSpec.bEnv, Env.cutUsing]
        cases J.C.memories head head 1 <;> rfl
      have countEq := eqUnder_sound dec_sound 3 _ _ _ count path
      have depth : J.N.W (J.bEnv head ρ) = ρ.w 42 := by
        rw [bound]
        simp only [dotCountTerm, Tm.W_ld, Tm.W_rop, Tm.W_var, Tm.W_lit, Tm.M_mvar, evalR]
        rw [memory, sp]
        exact countEq
      exact ⟨J, head, member, g, k, a, wide, mem, depth, pins⟩

abbrev bufferInv : BufInv := spec.bufs[0]'(by decide)

/-- The candidate's buffer invariant gives the weights expected by the
existing packed-dot theorem. -/
theorem packed_values {ρ : Env} (holds : bufferInv.Holds spec.C.mem ρ)
    (depth : (ρ.w 31).toNat = 8 * (ρ.w 42).toNat) :
    ∀ i < 8 * (ρ.w 42).toNat,
      loadVal .ld (ρ.m 1) (ρ.w 2 + BitVec.ofNat 64 (136 + 8 * i)) =
        BitVec.ofInt 64
          (Person.ConvCmp.fW (ρ.m 1) (ρ.w 16) (ρ.w 31).toNat
            (2 * (ρ.w 39).toNat + 1) i * 2 ^ 24 +
           Person.ConvCmp.fW (ρ.m 1) (ρ.w 16) (ρ.w 31).toNat (2 * (ρ.w 39).toNat) i) := by
  intro i hi
  have small : i < 2 ^ 64 := by
    have h := (ρ.w 31).isLt
    omega
  have index : BitVec.ofNat 64 i < ρ.w 31 := by
    apply BitVec.lt_def.mpr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, depth]
    exact hi
  have packed := holds (BitVec.ofNat 64 i) index
  change loadVal .ld (ρ.m 1) (ρ.w 2 + 136#64 + 8#64 * BitVec.ofNat 64 i) =
    (loadVal .lb (ρ.m 1) (ρ.w 16 + (2#64 * ρ.w 39) * ρ.w 31 + ρ.w 31 +
      BitVec.ofNat 64 i) <<< 24) +
    loadVal .lb (ρ.m 1) (ρ.w 16 + (2#64 * ρ.w 39) * ρ.w 31 + BitVec.ofNat 64 i)
    at packed
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, ← BitVec.add_assoc]
  rw [packed]
  unfold Person.ConvCmp.fW Person.ConvCmp.sb
  rw [BitVec.ofInt_add, BitVec.ofInt_mul, Person.NestVal.sext_ofInt64,
    Person.NestVal.sext_ofInt64, Person.ConvNest.lb_val, Person.ConvNest.lb_val,
    BitVec.shiftLeft_eq_mul_twoPow]
  simp only [Nat.add_mul, Nat.one_mul, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat]
  congr 3 <;> ac_rfl

/-- Interpret the actual dot jump recorded on this path, using the
packed weights and input bytes at the cut. -/
theorem packed_from_end {e : End} (he : e ∈ ends) {ρ : Env} {f0 f1 : Nat → Int}
    (path : e.2.1.Holds ρ) (jumps : ∀ r ∈ e.2.2, r.1.Fact r.2.1 r.2.2 ρ)
    (stack : (ρ.w 2).toNat < 2 ^ 60) (depth : (ρ.w 42).toNat ≤ 32)
    (buffer : ∀ i < 8 * (ρ.w 42).toNat,
      loadVal .ld (ρ.m 1) (ρ.w 2 + BitVec.ofNat 64 (136 + 8 * i)) =
        BitVec.ofInt 64 (f1 i * 2 ^ 24 + f0 i))
    (input : ∀ i < 8 * (ρ.w 42).toNat,
      ((ρ.w 14 + ρ.w 40 * ρ.w 31 + BitVec.ofNat 64 i)).toNat < (ρ.w 2).toNat) :
    ρ.w (fb 0) = Person.ConvCmp.accR (ρ.w 42).toNat f0 f1
      (fun i => ((ρ.m 1) (ρ.w 14 + ρ.w 40 * ρ.w 31 + BitVec.ofNat 64 i)).toInt + 128) := by
  obtain ⟨J, head, member, g, k, a, wide, mem, count, pins⟩ := dot_entry he path
  have startCounter : (J.bEnv head ρ).w 32 = 0 := pins (32, .lit 0) (by decide)
  have startSum : (J.bEnv head ρ).w 33 = 0 := pins (33, .lit 0) (by decide)
  have startBuffer : (J.bEnv head ρ).w 35 = ρ.w 2 := pins (35, .var 2) (by decide)
  have startInput : (J.bEnv head ρ).w 34 = ρ.w 14 + ρ.w 40 * ρ.w 31 :=
    pins (34, .rop .add (.var 14) (.rop .mul (.var 40) (.var 31))) (by decide)
  have fact : J.Fact 0 head ρ := jumps _ member
  have eq := Person.Fast.PairCellDotFold.dot_fact_of_buffer g k a wide fact
    startCounter startSum (congrArg BitVec.toNat count) startBuffer mem stack depth buffer
    (fun i hi => by rw [startInput]; exact input i hi)
  simpa only [startInput] using eq

open Person.ConvNest Person.ConvCmp in
/-- At the candidate cut, the recorded dot jump computes the packed fold
from the current buffer invariant and input bytes. -/
theorem packed_at_cut {e : End} (he : e ∈ ends) {ρ : Env}
    (headFacts : Person.Fast.PairCellRightFrame.path.Holds ρ)
    (path : e.2.1.Holds ρ) (jumps : ∀ r ∈ e.2.2, r.1.Fact r.2.1 r.2.2 ρ)
    (holds : bufferInv.Holds spec.C.mem ρ) :
    ρ.w (fb 0) = accR (ρ.w 42).toNat
      (fW (ρ.m 1) (ρ.w 16) (ρ.w 31).toNat (2 * (ρ.w 39).toNat))
      (fW (ρ.m 1) (ρ.w 16) (ρ.w 31).toNat (2 * (ρ.w 39).toNat + 1))
      (xIn (ρ.m 1) (ρ.w 14) (ρ.w 31).toNat (ρ.w 40).toNat) := by
  have f (t : Tm) (member : t ∈ Person.Fast.PairCellRightFrame.cutFacts) :=
    fact_of headFacts member
  have d8 := f (.br .beq (.var 31) (.rop .mul (.lit 8) (.var 42))) (by native_decide)
  have count := f (.bnot (.br .bltu (.lit 32) (.var 42))) (by native_decide)
  simp only [Tm.B_br, Tm.W_rop, Tm.W_var, Tm.W_lit, evalBr, evalR, beq_iff_eq] at d8
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_var, Tm.W_lit, evalBr, BitVec.ult, Bool.not_eq_true'] at count
  have n32 : (ρ.w 42).toNat ≤ 32 := Nat.le_of_not_gt (of_decide_eq_false count)
  have depth : (ρ.w 31).toNat = 8 * (ρ.w 42).toNat := by
    rw [d8, BitVec.toNat_mul]
    exact Nat.mod_eq_of_lt (by change 8 * (ρ.w 42).toNat < 2 ^ 64; omega)
  have head : P0R.Holds ρ := by
    have sub : P0R.all (fun q => Person.Fast.PairCellRightFrame.path.contains q) = true := by native_decide
    intro q hq
    exact headFacts q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  obtain ⟨pixel, _, _, _, dimensions, h, w, _, outputStack, stack⟩ := headR head
  have outputOrder := f (.bnot (.br .bltu
    (.rop .add (.var 29) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30))) (.var 29))) (by native_decide)
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_rop, Tm.W_var, evalBr, evalR, BitVec.ult, Bool.not_eq_true'] at outputOrder
  have noWrap := Person.NestArith.nowrap (BitVec.le_def.mpr
    (Nat.le_of_not_gt (of_decide_eq_false outputOrder)))
  rw [(offR head).2.2.1] at noWrap
  rw [Nat.mod_eq_of_lt noWrap] at outputStack
  let len := Tm.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 31)
  have inputOrder := f (.bnot (.br .bltu (.rop .add (.var 14) len) (.var 14))) (by native_decide)
  have inputOutput := f (.bnot (.br .bltu (.var 29) (.rop .add (.var 14) len))) (by native_decide)
  simp only [len, Tm.B_bnot, Tm.B_br, Tm.W_rop, Tm.W_var, evalBr, evalR, BitVec.ult,
    Bool.not_eq_true'] at inputOrder inputOutput
  have fromInput : ρ.w 14 ≤ ρ.w 14 + ρ.w 3 * ρ.w 4 * ρ.w 31 :=
    BitVec.le_def.mpr (Nat.le_of_not_gt (of_decide_eq_false inputOrder))
  have toOutput : ρ.w 14 + ρ.w 3 * ρ.w 4 * ρ.w 31 ≤ ρ.w 29 :=
    BitVec.le_def.mpr (Nat.le_of_not_gt (of_decide_eq_false inputOutput))
  have hD : ρ.w 31 ≤ 256#64 := BitVec.le_def.mpr (by change (ρ.w 31).toNat ≤ 256; omega)
  have pixelBound : (ρ.w 40).toNat < (ρ.w 3).toNat * (ρ.w 4).toNat := by
    rw [dimensions, BitVec.toNat_mul, Nat.mod_eq_of_lt] at pixel
    · exact pixel
    · have bound := Nat.mul_le_mul h w
      omega
  have inputBelow (i : Nat) (hi : i < 8 * (ρ.w 42).toNat) :
      (ρ.w 14 + ρ.w 40 * ρ.w 31 + BitVec.ofNat 64 i).toNat < (ρ.w 2).toNat := by
    have off := Person.NestArith.rowR pixelBound (x := i) (OD := (ρ.w 31).toNat) (by omega)
    obtain ⟨addr, below⟩ := Person.NestArith.below fromInput toOutput
      (k := (ρ.w 40).toNat * (ρ.w 31).toNat + i) (by
        rw [prod3_small (BitVec.le_def.mpr h) (BitVec.le_def.mpr w) hD]
        exact off)
    rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.ofNat_toNat, ← BitVec.add_assoc]
      at addr
    simp only [BitVec.setWidth_eq] at addr
    rw [addr]
    omega
  have packed := packed_from_end he path jumps stack n32 (packed_values holds depth) inputBelow
  have inputEq :
      xIn (ρ.m 1) (ρ.w 14) (ρ.w 31).toNat (ρ.w 40).toNat =
        (fun i => ((ρ.m 1) (ρ.w 14 + ρ.w 40 * ρ.w 31 + BitVec.ofNat 64 i)).toInt + 128) := by
    funext i
    unfold xIn sb
    rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.ofNat_toNat, ← BitVec.add_assoc]
    simp only [BitVec.setWidth_eq]
  rw [inputEq]
  exact packed

theorem channel_without_map {e : End} (he : e ∈ ends) (noMap : mapRecs e.2.2 = [])
    (ρ : Env) :
    (ρ.cutUsing (pin spec.C [] e.1 e.1) (spec.C.memories e.1 e.1)).w 39 = ρ.w 39 := by
  have checked := (footprint_at he).1.2
  unfold channelBinding at checked
  rw [noMap] at checked
  have pinEq : pin spec.C [] e.1 e.1 39 = some (.var 39) := beq_iff_eq.mp checked
  simp [Env.cutUsing, pinEq]

/-- Ordinary stores preserve a byte outside scratch and the visited output
cells. On a repacking path the base is the map jump's fresh memory. -/
theorem ordinary_frame {e : End} (he : e ∈ ends) {ρ : Env} (path : e.2.1.Holds ρ)
    {x : Word} (scratch : ¬ (zoneR (ρ.w Lowered.isa.sp) 0 136).mem x)
    (outputs : ∀ c ∈ cells, c.W ρ ≠ x) :
    e.1.mem.M ρ x = (Rel.base e.1.mem).M ρ x :=
  storeOk_M dec_sound (scratchStores_checked he) path scratch outputs

private theorem mapRec_mem {recs : List JRec} {J : MapSpec} {d : Nat} {head : Rel.Side}
    (member : (Jmp.map J, d, head) ∈ recs) : (J, d, head) ∈ mapRecs recs := by
  induction recs with
  | nil => simp at member
  | cons r rest ih =>
    rcases List.mem_cons.mp member with h | h
    · subst r
      simp [mapRecs]
    · obtain ⟨jump, depth, side⟩ := r
      cases jump with
      | sum _ => exact ih h
      | map _ => exact List.mem_cons_of_mem _ (ih h)

/-- If the segment has no map jump, its entire write footprint is narrow. -/
theorem frame_without_map {e : End} (he : e ∈ ends) (noMap : mapRecs e.2.2 = [])
    {ρ : Env} (path : e.2.1.Holds ρ)
    {x : Word} (scratch : ¬ (zoneR (ρ.w Lowered.isa.sp) 0 136).mem x)
    (outputs : ∀ c ∈ cells, c.W ρ ≠ x) :
    e.1.mem.M ρ x = (Rel.base spec.start.mem).M ρ x := by
  have h := (footprint_at he).2
  unfold mapFootprint at h
  rw [noMap] at h
  exact scratchSpec.writesOk_sound dec_sound h path (fun _ _ _ member => by
    have hm := mapRec_mem member
    rw [noMap] at hm
    exact False.elim (List.not_mem_nil hm)) scratch outputs

/-- The packed words begin at the top of the ordinary scratch footprint.
The current pair's output cells are below the stack. -/
theorem packed_byte_separated {ρ : Env} (path : Person.Fast.PairCellRightFrame.path.Holds ρ)
    {i : Word} (bound : i.toNat < 256) {j : Nat} (byte : j < 8) :
    let x := ρ.w 2 + 136#64 + 8#64 * i + BitVec.ofNat 64 j
    ¬ (zoneR (ρ.w Lowered.isa.sp) 0 136).mem x ∧
      (∀ c ∈ cells, c.W ρ ≠ x) := by
  have head : Person.ConvNest.P0R.Holds ρ := by
    have sub : Person.ConvNest.P0R.all
        (fun q => Person.Fast.PairCellRightFrame.path.contains q) = true := by native_decide
    intro q hq
    exact path q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  have sp := (Person.ConvNest.headR head).2.2.2.2.2.2.2.2.2
  let x := ρ.w 2 + 136#64 + 8#64 * i + BitVec.ofNat 64 j
  change ¬ (zoneR (ρ.w Lowered.isa.sp) 0 136).mem x ∧ ∀ c ∈ cells, c.W ρ ≠ x
  have offset : (136#64 + 8#64 * i + BitVec.ofNat 64 j).toNat = 136 + 8 * i.toNat + j := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    change ((136 + (8 * i.toNat) % 2 ^ 64) % 2 ^ 64 + j % 2 ^ 64) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega : 8 * i.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 136 + 8 * i.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (by omega)]
  have relative : x - ρ.w 2 = 136#64 + 8#64 * i + BitVec.ofNat 64 j := by
    dsimp [x]
    bv_omega
  have address : x.toNat = (ρ.w 2).toNat + 136 + 8 * i.toNat + j := by
    rw [show x = ρ.w 2 + (136#64 + 8#64 * i + BitVec.ofNat 64 j) by dsimp [x]; ac_rfl]
    rw [BitVec.toNat_add, offset, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_⟩
  · change ¬ (x - (ρ.w 2 - 0#64)).toNat < 136
    rw [BitVec.sub_zero, relative, offset]
    omega
  · intro c member
    have shape : cells = [Person.ConvNest.c0R, Person.ConvNest.c1R] := by native_decide
    rw [shape] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    have cellWord (e : Fin 2) :
        (if e = 0 then Person.ConvNest.c0R else Person.ConvNest.c1R).W ρ =
          (Person.Fast.PairCellRightFrame.storeAddr e).W ρ := by
      have he := e.isLt
      rcases (show e.val = 0 ∨ e.val = 1 by omega) with h | h
      · have eq : e = 0 := Fin.ext h
        subst e
        simp only [ite_true, Person.ConvNest.c0R, Person.Fast.PairCellRightFrame.storeAddr,
          Person.Fast.PairCellRightFrame.evenStore, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR]
        bv_omega
      · have eq : e = 1 := Fin.ext h
        subst e
        simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, Person.ConvNest.c1R,
          Person.Fast.PairCellRightFrame.storeAddr, Person.Fast.PairCellRightFrame.evenStore,
          Tm.W_rop, Tm.W_var, Tm.W_lit, evalR]
        bv_omega
    have below e := Person.Fast.PairCellRightFrame.storeAddr_below_sp path e
    rcases member with rfl | rfl
    · have eq := cellWord 0
      simp only [ite_true] at eq
      rw [eq]
      intro hit
      have h := below 0
      rw [hit, address] at h
      omega
    · have eq := cellWord 1
      simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false] at eq
      rw [eq]
      intro hit
      have h := below 1
      rw [hit, address] at h
      omega

theorem preserve_without_map {e : End} (he : e ∈ ends) (noMap : mapRecs e.2.2 = [])
    {ρ next : Env} {B : BufInv} (path : e.2.1.Holds ρ) (old : B.Holds spec.C.mem ρ)
    (nextMemory : next.m spec.C.mem = e.1.mem.M ρ)
    (base : B.base.W next = B.base.W ρ) (count : B.N.W next = B.N.W ρ)
    (contents : ∀ i, i < B.N.W next → B.Hv next i = B.Hv ρ i)
    (headFacts : Person.Fast.PairCellRightFrame.path.Holds ρ)
    (bufferAddress : B.base.W next = ρ.w 2 + 136#64)
    (depthBound : (B.N.W next).toNat ≤ 256) :
    B.Holds spec.C.mem next := by
  apply B.holds_of_frame old base count contents
  intro i hi j hj
  rw [nextMemory]
  have hlt := Nat.lt_of_lt_of_le (BitVec.lt_def.mp hi) depthBound
  obtain ⟨scratch, outputs⟩ := packed_byte_separated headFacts hlt hj
  rw [bufferAddress]
  exact frame_without_map he noMap path scratch outputs

/-- A repacking path uses the fresh memory produced by the map. The
ordinary stores after the jump preserve its packed words. -/
theorem preserve_after_map {e : End} (he : e ∈ ends) {J : MapSpec} {d : Nat} {head : Rel.Side}
    {ρ next : Env} {B : BufInv} (path : e.2.1.Holds ρ) (packed : J.Fact d head ρ)
    (memoryBase : Rel.base e.1.mem = .mvar (fb d))
    (nextMemory : next.m spec.C.mem = e.1.mem.M ρ)
    (base : B.base.W next = J.base.W (J.bEnv head ρ))
    (count : B.N.W next = J.NN (J.bEnv head ρ))
    (contents : ∀ i, i < B.N.W next →
      B.Hv next i = J.H (J.bEnv head ρ) (J.k0.W (J.bEnv head ρ) + i))
    (headFacts : Person.Fast.PairCellRightFrame.path.Holds ρ)
    (bufferAddress : B.base.W next = ρ.w 2 + 136#64)
    (depthBound : (B.N.W next).toNat ≤ 256) :
    B.Holds spec.C.mem next := by
  intro i hi
  have frame (j : Nat) (hj : j < 8) :
      next.m spec.C.mem (B.base.W next + 8 * i + BitVec.ofNat 64 j) =
      ρ.m (fb d) (B.base.W next + 8 * i + BitVec.ofNat 64 j) := by
    rw [nextMemory]
    have hlt := Nat.lt_of_lt_of_le (BitVec.lt_def.mp hi) depthBound
    obtain ⟨scratch, outputs⟩ := packed_byte_separated headFacts hlt hj
    rw [bufferAddress]
    have h := ordinary_frame he path scratch outputs
    rw [memoryBase, Tm.M_mvar] at h
    exact h
  rw [NoCompiler.Rel.loadVal_congr .ld (Shared.readLE_congr frame), base, contents i hi]
  exact MapSpec.Mem.loadWord J packed.1 (count ▸ hi)

/-- Use the checked control-flow and rank facts together with semantic buffer
preservation. The candidate's symbolic exploration is shared by both. -/
theorem segment_of_frame {endDec : Path → Tm → Option Bool}
    (endSound : DecSound endDec)
    (checks : ends.all (spec.endOkWith Lowered.isa endDec (fun _ _ => true)) = true)
    (buffer : ∀ e ∈ ends, ∀ B ∈ spec.bufs, ∀ ρ : Env,
      e.2.1.Holds ρ → B.Holds spec.C.mem ρ →
      (∀ r ∈ mapRecs e.2.2, r.1.stable r.2.1 r.2.2 = true ∧ r.1.Fact r.2.1 r.2.2 ρ) →
      B.Holds spec.C.mem (ρ.cutUsing (pin spec.C [] e.1 e.1) (spec.C.memories e.1 e.1)))
    (w0 : Nat → Word) (N k : Nat) {u sf : State}
    (inv : spec.Inv (Lowered.machU Person.RqContract.u) Lowered.isa w0 N k u)
    (hk : k < N) {n : Nat}
    (run : Core.Run.N ((Lowered.machU Person.RqContract.u).step replayCode)
      ((Lowered.machU Person.RqContract.u).inD Person.ConvHot.Drc) n u sf) :
    ∃ u' m, m < n ∧ Core.Run.N ((Lowered.machU Person.RqContract.u).step replayCode)
      ((Lowered.machU Person.RqContract.u).inD Person.ConvHot.Drc) m u' sf ∧
      Core.Steps ((Lowered.machU Person.RqContract.u).step replayCode)
        ((Lowered.machU Person.RqContract.u).inD Person.ConvHot.Drc) u u' ∧
      (∀ x, x ∉ spec.addrs (Lowered.machU Person.RqContract.u) u →
        ¬ spec.WZ Lowered.isa w0 x → u'.mem x = u.mem x) ∧
      spec.SegEnd (Lowered.machU Person.RqContract.u) Lowered.isa dec replayCode Person.ConvHot.Drc w0 u u' ∧
      (k + 1 < N → spec.Inv (Lowered.machU Person.RqContract.u) Lowered.isa w0 N (k + 1) u') ∧
      (k + 1 = N → spec.Exit (Lowered.machU Person.RqContract.u) Lowered.isa w0 u') := by
  have nonempty := (Bool.and_eq_true_iff.mp footprints_checked).1
  have pre : spec.pre Lowered.isa = true := by native_decide
  cases hr : spec.runs Lowered.isa dec replayCode Person.ConvHot.Drc with
  | none => simp [ends, Spec.endsJ, hr] at nonempty
  | some outs =>
    have accepted := hr
    unfold Spec.runs at accepted
    split at accepted
    case isFalse => cases accepted
    rename_i static
    have explored : ends = outs := by simp [ends, Spec.endsJ, hr]
    rw [explored] at checks buffer
    obtain ⟨v, m, hm, tail, steps, frame, seg, next⟩ :=
      spec_seg_at_with (Lowered.symU Person.RqContract.u) endSound w0 N
        (fact := fun r => r.1.Fact r.2.1 r.2.2) (fun _ _ _ _ h => h)
        pre static checks
        (fun e he B hB _ _ _ _ _ _ ρ hp hH hm => buffer e he B hB ρ hp hH hm)
        (fun _ s _ _ ρ _ hw hu hret rep path walk =>
          go_sound (Lowered.symU Person.RqContract.u) dec_sound w0 calls _ _ _ _ _ outs
            accepted ρ s _ hw hu hret rep path (by simp [Spec.start, cutSide]) (by simp) walk)
        k u n sf inv hk run
    exact ⟨v, m, hm, tail, steps, frame, by simpa only [Spec.SegEnd, explored] using seg, next⟩

end Person.Fast.PairCellRightSegment
