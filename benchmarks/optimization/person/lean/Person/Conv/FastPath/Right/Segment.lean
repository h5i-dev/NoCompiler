import NoCompiler.Shared.MemoryFrame
import Person.Conv.FastPath.PairCell.DotFold
import Person.Conv.FastPath.PairCell.Finish
import NoCompiler.Rel.Summary.JumpValues
import NoCompiler.Rel.Reorder.Value
import Person.Conv.FastPath.Left.CellValue
import Person.Conv.FastPath.LoadDecision

/-! The candidate's scratch and output footprints at the explored segment ends. -/

namespace Person.Fast.PairCellRightFrame
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder Person.ConvNest

private def pixel := Tm.var 40
private def pixels := Tm.var 41
private def pair := Tm.var 39
private def channels := Tm.var 30
private def pairs := Tm.rwop .srlw channels (.lit 1)
private def total := Tm.rop .mul pixels pairs
private def baseRank := Tm.rop .mul pair pixels
private def channelStep := Tm.br .blt (.rop .add (.rop .mul (.lit 2) pair) (.lit 2)) channels
private def pixelWrap := Tm.br .beq
  (.rop .add (.rop .add pixel (.rop .mul (.lit (-1)) pixels)) (.lit 1)) (.lit 0)
private def afterChannel := Tm.br .bltu (.rop .add pixels baseRank) total
private def afterPixel := Tm.br .bltu (.rop .add (.rop .add pixel baseRank) (.lit 1)) total

private theorem rankBound {ρ : Env} (hp : path.Holds ρ) {k p : Nat}
    (hk : k < (evalRW .srlw (ρ.w 30) 1#64).toNat) (hx : p < (ρ.w 41).toNat) :
    (ρ.w 41 * BitVec.ofNat 64 k + BitVec.ofNat 64 p).ult
      (ρ.w 41 * evalRW .srlw (ρ.w 30) 1#64) = true := by
  have hf : P0R.Holds ρ := by
    have sub : P0R.all (fun q => path.contains q) = true := by native_decide
    intro q hq
    exact hp q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  obtain ⟨_, _, _, he, dim, hH, hW, hOD, _, _⟩ := headR hf
  have P : (ρ.w 41).toNat ≤ 16384 := by
    rw [dim, BitVec.toNat_mul]
    have := Nat.mul_le_mul hH hW
    omega
  have halves := (Person.NestArith.srlw_half _ hOD he).2
  have N := Nat.mul_le_mul P (show (evalRW .srlw (ρ.w 30) 1#64).toNat ≤ 128 by omega)
  have kMul := Nat.mul_le_mul_left (ρ.w 41).toNat (Nat.le_of_lt hk)
  have rank' : k * (ρ.w 41).toNat + p <
      (ρ.w 41).toNat * (evalRW .srlw (ρ.w 30) 1#64).toNat := by
    have r := Person.NestArith.rowR (p := k) (P := (evalRW .srlw (ρ.w 30) 1#64).toNat) hk hx
    simpa only [Nat.mul_comm (evalRW .srlw (ρ.w 30) 1#64).toNat] using r
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (a := p) (by omega),
    Nat.mod_eq_of_lt (by omega : (ρ.w 41).toNat * k < 2 ^ 64)]
  rw [Nat.mul_comm (ρ.w 41).toNat k, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact rank'

def boundRows : TabN :=
  [(path ++ [(norm channelStep, true)], norm afterChannel, true),
   (path ++ [(norm pixelWrap, false)], norm afterPixel, true)]

theorem boundRows_sound : TabNOk boundRows := by
  intro row hr ρ hp
  have hbase (q : Path) (h : (path ++ q).Holds ρ) : path.Holds ρ :=
    fun l hl => h l (List.mem_append_left _ hl)
  have heads (q : Path) (h : (path ++ q).Holds ρ) : P0R.Holds ρ := by
    have sub : P0R.all (fun q => path.contains q) = true := by native_decide
    intro l hl
    exact hbase q h l (List.contains_iff_mem.mp (List.all_eq_true.mp sub l hl))
  simp only [boundRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · obtain ⟨pp, j, _, even, _, _, _, od, _, _⟩ := headR (heads _ hp)
    have h := hp (norm channelStep, true) (by simp)
    rw [norm_B] at h
    simp only [channelStep, pair, channels, Tm.B_br, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR,
      evalBr, BitVec.slt_eq_decide, decide_eq_true_eq] at h
    have natBound : 2 * (ρ.w 39).toNat + 2 < (ρ.w 30).toNat := by
      have hsmall : (ρ.w 39).toNat < 128 := j
      have : (2#64 * ρ.w 39 + 2#64).toNat < (ρ.w 30).toNat := by
        have sign : ∀ a b : Word, a ≤ 256#64 → b ≤ 256#64 → a.toInt < b.toInt → a.toNat < b.toNat := by
          intro a b ha hb hh
          have eq (x : Word) (hx : x ≤ 256#64) : x.toInt = x.toNat := by
            rw [BitVec.toInt_eq_toNat_cond]
            have h' : x.toNat ≤ 256 := BitVec.le_def.mp hx
            split <;> omega
          rw [eq _ ha, eq _ hb] at hh
          omega
        apply sign _ _ _ (BitVec.le_def.mpr od) h
        apply BitVec.le_def.mpr
        rw [BitVec.toNat_add, BitVec.toNat_mul]
        simp [Nat.mod_eq_of_lt (show 2 * (ρ.w 39).toNat < 2^64 by omega),
          Nat.mod_eq_of_lt (show 2 * (ρ.w 39).toNat + 2 < 2^64 by omega)] <;> omega
      rw [BitVec.toNat_add, BitVec.toNat_mul] at this
      simpa [Nat.mod_eq_of_lt (show 2 * (ρ.w 39).toNat < 2^64 by omega),
        Nat.mod_eq_of_lt (show 2 * (ρ.w 39).toNat + 2 < 2^64 by omega)] using this
    have half := (Person.NestArith.srlw_half _ od even).2
    have b := rankBound (hbase _ hp) (k := (ρ.w 39).toNat + 1) (p := 0)
      (by omega) (by omega)
    rw [norm_B]
    simp only [afterChannel, pixels, baseRank, pair, total, pairs, channels,
      Tm.B_br, Tm.W_rop, Tm.W_rwop, Tm.W_var, Tm.W_lit, evalR, evalBr]
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.mul_add] at b
    simpa [BitVec.mul_comm (ρ.w 41) (ρ.w 39), BitVec.add_comm] using b
  · obtain ⟨pp, j, chan, even, _, _, _, od, _, _⟩ := headR (heads _ hp)
    have h := hp (norm pixelWrap, false) (by simp)
    rw [norm_B] at h
    simp only [pixelWrap, pixel, pixels, Tm.B_br, Tm.W_rop, Tm.W_var, Tm.W_lit,
      evalR, evalBr, beq_eq_false_iff_ne] at h
    have px : (ρ.w 40).toNat + 1 < (ρ.w 41).toNat := by
      have ne : (ρ.w 40).toNat + 1 ≠ (ρ.w 41).toNat := by
        intro e
        apply h
        have e' : ρ.w 40 + 1#64 = ρ.w 41 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by
            have := (ρ.w 41).isLt
            change (ρ.w 40).toNat + 1 < 2 ^ 64
            omega)]
          exact e
        have algebra (p P : Word) :
            p + (0xffffffffffffffff#64 * P) + 1#64 = p + 1#64 - P := by bv_decide
        change ρ.w 40 + (0xffffffffffffffff#64 * ρ.w 41) + 1#64 = 0#64
        rw [algebra, e', BitVec.sub_self]
      omega
    have half := (Person.NestArith.srlw_half _ od even).2
    have b := rankBound (hbase _ hp) (k := (ρ.w 39).toNat) (p := (ρ.w 40).toNat + 1)
      (by omega) px
    rw [norm_B]
    simp only [afterPixel, pixel, pixels, baseRank, pair, total, pairs, channels,
      Tm.B_br, Tm.W_rop, Tm.W_rwop, Tm.W_var, Tm.W_lit, evalR, evalBr]
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat] at b
    simp only [BitVec.setWidth_eq] at b
    rw [BitVec.mul_comm (ρ.w 41) (ρ.w 39)] at b
    rw [BitVec.add_comm (ρ.w 40) (ρ.w 39 * ρ.w 41), BitVec.add_assoc]
    exact b

end Person.Fast.PairCellRightFrame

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

private def repackIndex : Nat := 8388608

private def nextChannelTest : Tm :=
  .br .blt (.rop .add (.rop .mul (.lit 2) (.var 39)) (.lit 2)) (.var 30)

private def repackedWord (m : Tm) : Tm :=
  let row := Tm.rop .add (.rop .add (.var 16) (.rop .mul (.lit 2) (.var 31)))
    (.rop .mul (.rop .mul (.lit 2) (.var 39)) (.var 31))
  .rop .add
    (.sh .slli (.ld .lb m (.rop .add row (.rop .add (.var 31) (.var repackIndex)))) 24)
    (.ld .lb m (.rop .add row (.var repackIndex)))

private def repackedAddress : Tm :=
  .rop .add (.rop .add (.var 2) (.lit 136)) (.rop .mul (.lit 8) (.var repackIndex))

private def mapGeometry (e : End) (J : MapSpec) (d : Nat) (head : Rel.Side) : Bool :=
  let inst := J.inst d head repackIndex
  Rel.base e.1.mem == .mvar (fb d) &&
    decide (fb d ≤ repackIndex) && !J.C.vars.contains repackIndex &&
    J.k != repackIndex && (e.2.1.contains (norm nextChannelTest, true)) &&
    norm (J.subT head J.base) == norm (.rop .add (.var 2) (.lit 136)) &&
    norm inst.bound == .var 31 && norm inst.addr == norm repackedAddress &&
    norm inst.val == norm (repackedWord head.mem) && head.mem.under repackIndex

private def mapFootprint (e : End) : Bool :=
  match mapRecs e.2.2 with
  | [] => scratchSpec.writesOk Lowered.isa dec e
  | [(J, d, head)] => mapGeometry e J d head
  | _ => false

def footprints : Bool :=
  !ends.isEmpty && ends.all fun e =>
    scratchStores e && dotEntryOk e && channelBinding e && mapFootprint e

set_option maxRecDepth 200000
set_option maxHeartbeats 6000000 in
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

theorem dotEntry_checked {e : End} (he : e ∈ ends) :
    dotEntryOk e = true := (footprint_at he).1.1.2

theorem dot_entry {e : End} (checked : dotEntryOk e = true) {ρ : Env} (path : e.2.1.Holds ρ) :
    ∃ J head, (Jmp.sum J, 0, head) ∈ e.2.2 ∧
      J.g = (certSpec.jumps[0]'(by decide)).g ∧ J.k = 32 ∧ J.a = 33 ∧ J.w32 = false ∧
      J.memOk head 136 1 = true ∧ J.N.W (J.bEnv head ρ) = ρ.w 42 ∧
      ∀ q ∈ dotInputs, (J.bEnv head ρ).w q.1 = q.2.W ρ := by
  obtain ⟨⟨jump, depth, head⟩, member, checked⟩ := List.any_eq_true.mp checked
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
theorem packed_from_end {e : End} (checked : dotEntryOk e = true) {ρ : Env} {f0 f1 : Nat → Int}
    (path : e.2.1.Holds ρ) (jumps : ∀ r ∈ e.2.2, r.1.Fact r.2.1 r.2.2 ρ)
    (stack : (ρ.w 2).toNat < 2 ^ 60) (depth : (ρ.w 42).toNat ≤ 32)
    (buffer : ∀ i < 8 * (ρ.w 42).toNat,
      loadVal .ld (ρ.m 1) (ρ.w 2 + BitVec.ofNat 64 (136 + 8 * i)) =
        BitVec.ofInt 64 (f1 i * 2 ^ 24 + f0 i))
    (input : ∀ i < 8 * (ρ.w 42).toNat,
      ((ρ.w 14 + ρ.w 40 * ρ.w 31 + BitVec.ofNat 64 i)).toNat < (ρ.w 2).toNat) :
    ρ.w (fb 0) = Person.ConvCmp.accR (ρ.w 42).toNat f0 f1
      (fun i => ((ρ.m 1) (ρ.w 14 + ρ.w 40 * ρ.w 31 + BitVec.ofNat 64 i)).toInt + 128) := by
  obtain ⟨J, head, member, g, k, a, wide, mem, count, pins⟩ := dot_entry checked path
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

private theorem cellWord (ρ : Env) (e : Fin 2) :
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
    have below e := Person.Fast.PairCellRightFrame.storeAddr_below_sp path e
    rcases member with rfl | rfl
    · have eq := cellWord ρ 0
      simp only [ite_true] at eq
      rw [eq]
      intro hit
      have h := below 0
      rw [hit, address] at h
      omega
    · have eq := cellWord ρ 1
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

private theorem below_output_separated {ρ : Env}
    (facts : Person.Fast.PairCellRightFrame.path.Holds ρ) {x : Word}
    (below : x.toNat < (ρ.w 29).toNat) :
    ¬ (zoneR (ρ.w Lowered.isa.sp) 0 136).mem x ∧ (∀ c ∈ cells, c.W ρ ≠ x) := by
  have head : Person.ConvNest.P0R.Holds ρ := by
    have sub : Person.ConvNest.P0R.all
        (fun q => Person.Fast.PairCellRightFrame.path.contains q) = true := by native_decide
    intro q hq
    exact facts q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  obtain ⟨_, _, _, _, _, _, _, _, outSp, sp⟩ := Person.ConvNest.headR head
  have ordered := Person.ConvNest.fact_of facts (show Tm.bnot (.br .bltu
      (.rop .add (.var 29) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30))) (.var 29)) ∈
      Person.Fast.PairCellRightFrame.cutFacts by native_decide)
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_var, Tm.W_rop, Tm.W_lit, evalBr,
    evalR, Bool.not_eq_true', BitVec.ult] at ordered
  have noWrap := Person.NestArith.nowrap (BitVec.le_def.mpr
    (Nat.le_of_not_gt (of_decide_eq_false ordered)))
  rw [(Person.ConvNest.offR head).2.2.1] at noWrap
  rw [Nat.mod_eq_of_lt noWrap] at outSp
  refine ⟨?_, ?_⟩
  · change ¬ (x - (ρ.w 2 - 0#64)).toNat < 136
    rw [BitVec.sub_zero, BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro c hc
    have shape : cells = [Person.ConvNest.c0R, Person.ConvNest.c1R] := by native_decide
    rw [shape] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · have eq := cellWord ρ 0
      simp only [ite_true] at eq
      rw [eq]
      intro h
      have lower := (Person.Fast.PairCellRightFrame.storeAddr_output_range facts 0).1
      rw [h] at lower
      omega
    · have eq := cellWord ρ 1
      simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false] at eq
      rw [eq]
      intro h
      have lower := (Person.Fast.PairCellRightFrame.storeAddr_output_range facts 1).1
      rw [h] at lower
      omega

private theorem filter_address_below {ρ : Env}
    (facts : Person.Fast.PairCellRightFrame.path.Holds ρ) {channel i : Word}
    (index : i.toNat < (ρ.w 31).toNat) (hc : channel.toNat < (ρ.w 30).toNat) :
    (ρ.w 16 + channel * ρ.w 31 + i).toNat < (ρ.w 29).toNat := by
  have hd := Person.ConvNest.fact_of facts (show Tm.bnot (.br .bltu (.lit 256) (.var 31)) ∈
    Person.Fast.PairCellRightFrame.cutFacts by native_decide)
  have hO := Person.ConvNest.fact_of facts (show Tm.bnot (.br .bltu (.lit 256) (.var 30)) ∈
    Person.Fast.PairCellRightFrame.cutFacts by native_decide)
  have lo := Person.ConvNest.fact_of facts (show Tm.bnot (.br .bltu
      (.rop .add (.var 16) (.rop .mul (.var 30) (.var 31))) (.var 16)) ∈
      Person.Fast.PairCellRightFrame.cutFacts by native_decide)
  have hi := Person.ConvNest.fact_of facts (show Tm.bnot (.br .bltu (.var 29)
      (.rop .add (.var 16) (.rop .mul (.var 30) (.var 31)))) ∈
      Person.Fast.PairCellRightFrame.cutFacts by native_decide)
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_var, Tm.W_rop, Tm.W_lit, evalBr, evalR,
    Bool.not_eq_true', BitVec.ult] at hd hO lo hi
  have hd' : (ρ.w 31).toNat ≤ 256 := Nat.le_of_not_gt (of_decide_eq_false hd)
  have hO' : (ρ.w 30).toNat ≤ 256 := Nat.le_of_not_gt (of_decide_eq_false hO)
  have size : (ρ.w 30 * ρ.w 31).toNat = (ρ.w 30).toNat * (ρ.w 31).toNat :=
    Person.NestArith.mulN' _ _ (Nat.lt_of_le_of_lt (Nat.mul_le_mul hO' hd') (by decide))
  obtain ⟨addr, below⟩ := Person.NestArith.below
    (BitVec.le_def.mpr (Nat.le_of_not_gt (of_decide_eq_false lo)))
    (BitVec.le_def.mpr (Nat.le_of_not_gt (of_decide_eq_false hi)))
    (k := channel.toNat * (ρ.w 31).toNat + i.toNat)
    (by rw [size]; exact Person.NestArith.rowR hc index)
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, ← BitVec.add_assoc] at addr
  rw [addr]
  exact below

open Person.ConvNest Person.ConvCmp in
/-- At the candidate cut, the recorded dot jump computes the packed fold
from the current buffer invariant and input bytes. -/
theorem packed_at_cut {e : End} (checked : dotEntryOk e = true) {ρ : Env}
    (headFacts : Person.Fast.PairCellRightFrame.path.Holds ρ)
    (path : e.2.1.Holds ρ) (jumps : ∀ r ∈ e.2.2, r.1.Fact r.2.1 r.2.2 ρ)
    (holds : bufferInv.Holds spec.C.mem ρ) {m : Word → Byte}
    (mem : ∀ a, a.toNat < (ρ.w 2).toNat → ρ.m 1 a = m a) :
    ρ.w (fb 0) = accR (ρ.w 42).toNat
      (fW m (ρ.w 16) (ρ.w 31).toNat (2 * (ρ.w 39).toNat))
      (fW m (ρ.w 16) (ρ.w 31).toNat (2 * (ρ.w 39).toNat + 1))
      (xIn m (ρ.w 14) (ρ.w 31).toNat (ρ.w 40).toNat) := by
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
  obtain ⟨pixel, pair, channel, _, dimensions, h, w, _, outputStack, stack⟩ := headR head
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
  have packed := packed_from_end checked path jumps stack n32 (packed_values holds depth) inputBelow
  rw [packed]
  unfold accR
  apply Person.NestVal.bsum_congr
  intro t ht
  apply Person.NestVal.bsum_congr
  intro j hj
  have index : 8 * t + j < 8 * (ρ.w 42).toNat := by omega
  have inAddr : ρ.w 14 + BitVec.ofNat 64 ((ρ.w 40).toNat * (ρ.w 31).toNat + (8 * t + j)) =
      ρ.w 14 + ρ.w 40 * ρ.w 31 + BitVec.ofNat 64 (8 * t + j) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.ofNat_toNat, ← BitVec.add_assoc]
    simp only [BitVec.setWidth_eq]
  have filter (b : Nat) (hb : b ≤ 1) :
      fW (ρ.m 1) (ρ.w 16) (ρ.w 31).toNat (2 * (ρ.w 39).toNat + b) (8 * t + j) =
        fW m (ρ.w 16) (ρ.w 31).toNat (2 * (ρ.w 39).toNat + b) (8 * t + j) := by
    unfold fW sb
    congr 1
    apply mem
    let c := BitVec.ofNat 64 (2 * (ρ.w 39).toNat + b)
    let i := BitVec.ofNat 64 (8 * t + j)
    have cNat : c.toNat = 2 * (ρ.w 39).toNat + b :=
      Nat.mod_eq_of_lt (by omega)
    have iNat : i.toNat = 8 * t + j :=
      Nat.mod_eq_of_lt (by omega)
    have below := filter_address_below headFacts
      (i := i) (channel := c) (by rw [iNat]; omega) (by rw [cNat]; omega)
    rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.add_assoc]
    change (ρ.w 16 + c * ρ.w 31 + i).toNat < (ρ.w 2).toNat
    exact Nat.lt_of_lt_of_le below (by omega)
  have f0 := filter 0 (by decide)
  rw [Nat.add_zero] at f0
  rw [f0, filter 1 (by decide)]
  unfold xIn sb
  rw [inAddr]
  dsimp only
  rw [mem _ (inputBelow _ index)]

open Person.ConvCmp in
/-- The packed result in the machine state represented by the explored cut. -/
theorem packed_at_state {e : End} (checked : dotEntryOk e = true) {ρ : Env} {v : State}
    {w0 : Nat → Word} (regs : ∀ i, i < 32 → ρ.w i = w0 i)
    (start : Rep (Lowered.machU Person.RqContract.u) Lowered.isa.ra ρ spec.start v)
    (headFacts : Person.Fast.PairCellRightFrame.path.Holds ρ)
    (path : e.2.1.Holds ρ) (jumps : ∀ r ∈ e.2.2, r.1.Fact r.2.1 r.2.2 ρ)
    (holds : ∀ B ∈ spec.bufs, B.Holds spec.C.mem ρ) :
    ρ.w (fb 0) = accR (ρ.w 42).toNat
      (fW v.mem (w0 16) (w0 31).toNat (2 * (ρ.w 39).toNat))
      (fW v.mem (w0 16) (w0 31).toNat (2 * (ρ.w 39).toNat + 1))
      (xIn v.mem (w0 14) (w0 31).toNat (ρ.w 40).toNat) := by
  rw [← regs 16 (by decide), ← regs 31 (by decide), ← regs 14 (by decide)]
  apply packed_at_cut checked headFacts path jumps (holds bufferInv (by change bufferInv ∈ [bufferInv]; simp))
  intro x below
  have h : Person.ConvNest.P0R.Holds ρ := by
    have sub : Person.ConvNest.P0R.all
        (fun q => Person.Fast.PairCellRightFrame.path.contains q) = true := by native_decide
    intro q hq
    exact headFacts q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  have stack := (Person.ConvNest.headR h).2.2.2.2.2.2.2.2.2
  have stackTerm : stackSt 2384 spec.start.mem = some 1 := by native_decide
  have startMem : v.mem = spec.start.mem.M ρ := start.2.2.2.2.1
  rw [startMem, stackSt_M below (by omega) stackTerm]

/-- The checked endpoint theorem covers scratch and the two output cells. -/
private def suffixWrites (ρ : Env) (x : Word) : Prop :=
  (zoneR (ρ.w Lowered.isa.sp) 0 136).mem x ∨ ∃ c ∈ cells, c.W ρ = x

private theorem outsideSuffix {ρ : Env} {x : Word}
    (safe : ¬ (zoneR (ρ.w Lowered.isa.sp) 0 136).mem x ∧ ∀ c ∈ cells, c.W ρ ≠ x) :
    ¬ suffixWrites ρ x := by
  rintro (scratch | ⟨c, hc, hit⟩)
  · exact safe.1 scratch
  · exact safe.2 c hc hit

private theorem suffixFrame {ρ : Env} {before after : Mem}
    (checked : ∀ x, ¬ (zoneR (ρ.w Lowered.isa.sp) 0 136).mem x →
      (∀ c ∈ cells, c.W ρ ≠ x) → after x = before x) :
    MemoryFrameOn (suffixWrites ρ) before after :=
  fun x outside => checked x (fun hit => outside (.inl hit))
    (fun c hc hit => outside (.inr ⟨c, hc, hit⟩))

private def packedWordAt (addr lo hi : Word) (mem : Mem) : Prop :=
  loadVal .ld mem addr = (loadVal .lb mem hi <<< 24) + loadVal .lb mem lo

private theorem transportPackedWord {ρ : Env} {before after : Mem} {addr lo hi : Word}
    (frame : MemoryFrameOn (suffixWrites ρ) before after)
    (word : ∀ j < 8, ¬ suffixWrites ρ (addr + BitVec.ofNat 64 j))
    (low : ¬ suffixWrites ρ lo) (high : ¬ suffixWrites ρ hi)
    (packed : packedWordAt addr lo hi before) :
    packedWordAt addr lo hi after := by
  let reads (x : Word) := (∃ j < 8, x = addr + BitVec.ofNat 64 j) ∨ x = lo ∨ x = hi
  have locality : ReadsOnlyOn reads (packedWordAt addr lo hi) := by
    intro m m' agree old
    have contents : loadVal .ld m' addr = loadVal .ld m addr :=
      NoCompiler.Rel.loadVal_congr .ld
        (Shared.readLE_congr (fun j hj => agree _ (.inl ⟨j, hj, rfl⟩)))
    have loByte := agree lo (.inr (.inl rfl))
    have hiByte := agree hi (.inr (.inr rfl))
    unfold packedWordAt at old ⊢
    simp only [Person.ConvNest.lb_val] at old ⊢
    rwa [contents, loByte, hiByte]
  refine MemoryFrameOn.transport (reads := reads) (writes := suffixWrites ρ)
    (before := before) (after := after) (P := packedWordAt addr lo hi) frame locality ?_ packed
  intro x hx
  rcases hx with (⟨j, hj, rfl⟩ | rfl | rfl)
  · exact word j hj
  · exact low
  · exact high

private theorem filterPairHigh (filter pair depth i : Word) :
    filter + (2#64 * pair) * depth + depth + i =
      filter + (2#64 * pair + 1#64) * depth + i := by
  simp [BitVec.add_mul, BitVec.add_assoc]

/-- The actual next cut preserves the packed invariant on a visit which
does not advance the channel pair. -/
theorem preserve_same_pair {e : End} (he : e ∈ ends) (noMap : mapRecs e.2.2 = [])
    {ρ : Env} (headFacts : Person.Fast.PairCellRightFrame.path.Holds ρ)
    (path : e.2.1.Holds ρ) (old : bufferInv.Holds spec.C.mem ρ) :
    bufferInv.Holds spec.C.mem
      (ρ.cutUsing (pin spec.C [] e.1 e.1) (spec.C.memories e.1 e.1)) := by
  let next := ρ.cutUsing (pin spec.C [] e.1 e.1) (spec.C.memories e.1 e.1)
  have keep (k : Nat) (h : k ∉ spec.C.vars) : next.w k = ρ.w k := by
    simp [next, Env.cutUsing, pin_none h]
  have sp := keep 2 (by decide)
  have filter := keep 16 (by decide)
  have depth := keep 31 (by decide)
  have channel := channel_without_map he noMap ρ
  have memory : next.m spec.C.mem = e.1.mem.M ρ := by
    rw [memE_M]
    rfl
  have head : Person.ConvNest.P0R.Holds ρ := by
    have sub : Person.ConvNest.P0R.all
        (fun q => Person.Fast.PairCellRightFrame.path.contains q) = true := by native_decide
    intro q hq
    exact headFacts q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  obtain ⟨_, hj, _, _, _, _, _, _, _, _⟩ := Person.ConvNest.headR head
  have dim := Person.ConvNest.fact_of headFacts (show Tm.bnot (.br .bltu (.lit 256) (.var 31)) ∈
      Person.Fast.PairCellRightFrame.cutFacts by native_decide)
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_var, Tm.W_lit, evalBr,
    Bool.not_eq_true', BitVec.ult] at dim
  have dimBound : (ρ.w 31).toNat ≤ 256 := Nat.le_of_not_gt (of_decide_eq_false dim)
  have frame : MemoryFrameOn (suffixWrites ρ) (ρ.m 1) (next.m spec.C.mem) :=
    suffixFrame fun _ scratch outputs => by
      rw [memory]
      exact frame_without_map he noMap path scratch outputs
  intro i hi
  have index : i.toNat < (ρ.w 31).toNat := by
    change i < next.w 31 at hi
    rw [depth] at hi
    exact BitVec.lt_def.mp hi
  have safeFilter (b : Nat) (hb : b ≤ 1) :
      ¬ suffixWrites ρ (ρ.w 16 + (2#64 * ρ.w 39 + BitVec.ofNat 64 b) * ρ.w 31 + i) := by
    apply outsideSuffix (below_output_separated headFacts (filter_address_below headFacts index ?_))
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    change ((2 * (ρ.w 39).toNat) % 2 ^ 64 + b % 2 ^ 64) % 2 ^ 64 < _
    rw [Nat.mod_eq_of_lt (by omega : 2 * (ρ.w 39).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have safeLow : ¬ suffixWrites ρ (ρ.w 16 + (2#64 * ρ.w 39) * ρ.w 31 + i) := by
    simpa only [BitVec.add_zero] using safeFilter 0 (by decide)
  have safeHigh : ¬ suffixWrites ρ (ρ.w 16 + (2#64 * ρ.w 39) * ρ.w 31 + ρ.w 31 + i) := by
    rw [filterPairHigh]
    exact safeFilter 1 (by decide)
  change packedWordAt (next.w 2 + 136#64 + 8 * i)
    (next.w 16 + (2#64 * next.w 39) * next.w 31 + i)
    (next.w 16 + (2#64 * next.w 39) * next.w 31 + next.w 31 + i) (next.m spec.C.mem)
  rw [sp, filter, channel, depth]
  exact transportPackedWord frame
    (fun j hj => outsideSuffix (packed_byte_separated headFacts
      (Nat.lt_of_lt_of_le index dimBound) hj)) safeLow safeHigh (old i (BitVec.lt_def.mpr index))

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

/-- Preserve the freshly packed words at a channel-pair transition. -/
theorem preserve_next_pair {e : End} (he : e ∈ ends) {J : MapSpec} {d : Nat} {head : Rel.Side}
    (oneMap : mapRecs e.2.2 = [(J, d, head)]) {ρ : Env}
    (facts : Person.Fast.PairCellRightFrame.path.Holds ρ) (path : e.2.1.Holds ρ)
    (stable : J.stable d head = true) (packed : J.Fact d head ρ) :
    bufferInv.Holds spec.C.mem
      (ρ.cutUsing (pin spec.C [] e.1 e.1) (spec.C.memories e.1 e.1)) := by
  have shape := (footprint_at he).2
  unfold mapFootprint at shape
  rw [oneMap] at shape
  simp only [mapGeometry, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true', bne_iff_ne, List.contains_iff_mem] at shape
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨arena, cv⟩, fresh⟩, counter⟩, advances⟩, base⟩, bound⟩, address⟩, value⟩, memIndex⟩ := shape
  let next := ρ.cutUsing (pin spec.C [] e.1 e.1) (spec.C.memories e.1 e.1)
  have keep (k : Nat) (h : k ∉ spec.C.vars) : next.w k = ρ.w k := by
    simp [next, Env.cutUsing, pin_none h]
  have sp := keep 2 (by decide)
  have filter := keep 16 (by decide)
  have depth := keep 31 (by decide)
  have channel : next.w 39 = ρ.w 39 + 1#64 := by
    have checked := (footprint_at he).1.2
    unfold channelBinding at checked
    rw [oneMap] at checked
    have pinEq : pin spec.C [] e.1 e.1 39 = some (.rop .add (.var 39) (.lit 1)) :=
      beq_iff_eq.mp checked
    simp [next, Env.cutUsing, pinEq, evalR]
  have memory : next.m spec.C.mem = e.1.mem.M ρ := by
    rw [memE_M]
    rfl
  have normEq (t u : Tm) (h : norm t = norm u) (env : Env) : t.W env = u.W env := by
    rw [← norm_W env t, ← norm_W env u, h]
  have boundEq (env : Env) : ((J.inst d head repackIndex).bound).W env = env.w 31 := by
    rw [← norm_W, bound, Tm.W_var]
  have baseEq : J.base.W (J.bEnv head ρ) = ρ.w 2 + 136#64 := by
    rw [← (J.stable_parts stable ρ).1]
    exact normEq _ _ base ρ
  have headR : Person.ConvNest.P0R.Holds ρ := by
    have sub : Person.ConvNest.P0R.all
        (fun q => Person.Fast.PairCellRightFrame.path.contains q) = true := by native_decide
    intro q hq
    exact facts q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  obtain ⟨_, hj, _, even, _, _, _, od, outSp, stack⟩ := Person.ConvNest.headR headR
  have limit := Person.ConvNest.fact_of facts (show Tm.bnot (.br .bltu (.lit 256) (.var 31)) ∈
    Person.Fast.PairCellRightFrame.cutFacts by native_decide)
  have ordered := Person.ConvNest.fact_of facts (show Tm.bnot (.br .bltu
      (.rop .add (.var 29) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30))) (.var 29)) ∈
      Person.Fast.PairCellRightFrame.cutFacts by native_decide)
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_var, Tm.W_rop, Tm.W_lit, evalBr, evalR,
    Bool.not_eq_true', BitVec.ult] at limit ordered
  have dim : (ρ.w 31).toNat ≤ 256 := Nat.le_of_not_gt (of_decide_eq_false limit)
  have noWrap := Person.NestArith.nowrap (BitVec.le_def.mpr
    (Nat.le_of_not_gt (of_decide_eq_false ordered)))
  rw [(Person.ConvNest.offR headR).2.2.1] at noWrap
  rw [Nat.mod_eq_of_lt noWrap] at outSp
  have guard := path _ advances
  change (norm nextChannelTest).B ρ = true at guard
  rw [norm_B] at guard
  simp only [nextChannelTest, Tm.B_br, Tm.W_rop, Tm.W_var, Tm.W_lit, evalBr, evalR,
    BitVec.slt_eq_decide, decide_eq_true_eq] at guard
  have pairNat : (2#64 * (ρ.w 39 + 1#64)).toNat = 2 * (ρ.w 39).toNat + 2 := by
    rw [BitVec.mul_add, BitVec.toNat_add, BitVec.toNat_mul]
    change ((2 * (ρ.w 39).toNat) % 2 ^ 64 + 2) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega : 2 * (ρ.w 39).toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have signed (a : Word) (small : a.toNat ≤ 256) : a.toInt = a.toNat := by
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega
  have two : 2#64 * (ρ.w 39 + 1#64) = 2#64 * ρ.w 39 + 2#64 := by
    simp [BitVec.mul_add]
  change (2#64 * ρ.w 39 + 2#64).toInt < (ρ.w 30).toInt at guard
  rw [← two] at guard
  rw [signed _ (by rw [pairNat]; omega), signed _ od] at guard
  have half := (Person.NestArith.srlw_half _ od even).2
  have channelBound (b : Nat) (hb : b ≤ 1) :
      (2#64 * (ρ.w 39 + 1#64) + BitVec.ofNat 64 b).toNat < (ρ.w 30).toNat := by
    rw [BitVec.toNat_add, pairNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := b) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have mapBelow (x : Word) (hx : x.toNat < (ρ.w 29).toNat) :
      ρ.m (fb d) x = head.mem.M ρ x := by
    rw [← (J.stable_parts stable ρ).2]
    apply packed.1.1
    have baseNat : (ρ.w 2 + 136#64).toNat = (ρ.w 2).toNat + 136 := by
      rw [BitVec.toNat_add]
      change ((ρ.w 2).toNat + 136) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    rw [baseEq, BitVec.toNat_sub, baseNat, Nat.mod_eq_of_lt (by omega)]
    have countEq := boundEq ρ
    change (J.subT head (.rop .sub J.N J.k0)).W ρ = ρ.w 31 at countEq
    rw [(J.stable_parts stable ρ).1] at countEq
    change J.NN (J.bEnv head ρ) = ρ.w 31 at countEq
    rw [countEq]
    omega
  intro i hi
  have index : i.toNat < (ρ.w 31).toNat := by
    change i < next.w 31 at hi
    rw [depth] at hi
    exact BitVec.lt_def.mp hi
  have fromMap := MapSpec.inst_ok stable cv (by simpa using fresh)
    (Ne.symm counter) packed i
  unfold BInst.Ok at fromMap
  rw [boundEq] at fromMap
  have eq := fromMap (by simpa [Env.setW, repackIndex] using index)
  have addr := normEq _ _ address (ρ.setW repackIndex i)
  have val := normEq _ _ value (ρ.setW repackIndex i)
  rw [addr, val] at eq
  have headMem := (setW_agree (ρ := ρ) (x := i) (Nat.le_refl repackIndex)).M head.mem memIndex
  simp only [repackedWord, Tm.W_rop, Tm.W_sh, Tm.W_ld] at eq
  rw [headMem] at eq
  simp only [repackedAddress, MapSpec.inst, Tm.W_rop,
    Tm.W_lit, Tm.W_var, evalR, evalSh, Env.setW, repackIndex, Nat.reduceEqDiff,
    ite_true, ite_false] at eq
  have frame : MemoryFrameOn (suffixWrites ρ) (ρ.m (fb d)) (next.m spec.C.mem) :=
    suffixFrame fun _ scratch outputs => by
      rw [memory]
      have same := ordinary_frame he path scratch outputs
      rw [arena, Tm.M_mvar] at same
      exact same
  have lowAddr :
      ρ.w 16 + 2#64 * ρ.w 31 + 2#64 * ρ.w 39 * ρ.w 31 + i =
        ρ.w 16 + (2#64 * (ρ.w 39 + 1#64)) * ρ.w 31 + i := by
    simp only [BitVec.mul_add, BitVec.mul_one, BitVec.add_mul]
    ac_rfl
  have highAddr :
      ρ.w 16 + 2#64 * ρ.w 31 + 2#64 * ρ.w 39 * ρ.w 31 + (ρ.w 31 + i) =
        ρ.w 16 + (2#64 * (ρ.w 39 + 1#64) + BitVec.ofNat 64 1) * ρ.w 31 + i := by
    simp only [BitVec.mul_add, BitVec.mul_one, BitVec.add_mul]
    change _ = ρ.w 16 + (2#64 * ρ.w 39 * ρ.w 31 + 2#64 * ρ.w 31 + 1#64 * ρ.w 31) + i
    rw [BitVec.one_mul]
    ac_rfl
  simp only [Person.ConvNest.lb_val] at eq
  change _ = (BitVec.signExtend 64
      (head.mem.M ρ (ρ.w 16 + 2#64 * ρ.w 31 + 2#64 * ρ.w 39 * ρ.w 31 + (ρ.w 31 + i))) <<< 24) +
    BitVec.signExtend 64
      (head.mem.M ρ (ρ.w 16 + 2#64 * ρ.w 31 + 2#64 * ρ.w 39 * ρ.w 31 + i)) at eq
  rw [lowAddr, highAddr] at eq
  have lowBelow := filter_address_below facts index (channelBound 0 (by decide))
  have highBelow := filter_address_below facts index (channelBound 1 (by decide))
  have lowBelow' : (ρ.w 16 + (2#64 * (ρ.w 39 + 1#64)) * ρ.w 31 + i).toNat <
      (ρ.w 29).toNat := by
    simpa only [BitVec.add_zero] using lowBelow
  have highBelow' : (ρ.w 16 + (2#64 * (ρ.w 39 + 1#64)) * ρ.w 31 + ρ.w 31 + i).toNat <
      (ρ.w 29).toNat := by
    rw [filterPairHigh]
    exact highBelow
  have freshWord : packedWordAt (ρ.w 2 + 136#64 + 8 * i)
      (ρ.w 16 + (2#64 * (ρ.w 39 + 1#64)) * ρ.w 31 + i)
      (ρ.w 16 + (2#64 * (ρ.w 39 + 1#64)) * ρ.w 31 + ρ.w 31 + i) (ρ.m (fb d)) := by
    unfold packedWordAt
    simp only [Person.ConvNest.lb_val]
    rw [mapBelow _ lowBelow', mapBelow _ highBelow', filterPairHigh]
    exact eq
  change packedWordAt (next.w 2 + 136#64 + 8 * i)
    (next.w 16 + (2#64 * next.w 39) * next.w 31 + i)
    (next.w 16 + (2#64 * next.w 39) * next.w 31 + next.w 31 + i) (next.m spec.C.mem)
  rw [sp, filter, depth, channel]
  exact transportPackedWord frame
    (fun j hj => outsideSuffix (packed_byte_separated facts (Nat.lt_of_lt_of_le index dim) hj))
    (outsideSuffix (below_output_separated facts lowBelow'))
    (outsideSuffix (below_output_separated facts highBelow')) freshWord

private theorem end_paths :
    ends.all (fun e => Person.Fast.PairCellRightFrame.path.all (e.2.1.contains ·)) = true := by
  native_decide

theorem buffer_after_end (e : End) (he : e ∈ ends) (B : BufInv) (hB : B ∈ spec.bufs)
    (ρ : Env) (hp : e.2.1.Holds ρ) (old : B.Holds spec.C.mem ρ)
    (maps : ∀ r ∈ mapRecs e.2.2, r.1.stable r.2.1 r.2.2 = true ∧ r.1.Fact r.2.1 r.2.2 ρ) :
    B.Holds spec.C.mem (ρ.cutUsing (pin spec.C [] e.1 e.1) (spec.C.memories e.1 e.1)) := by
  change B ∈ [bufferInv] at hB
  cases List.mem_singleton.mp hB
  have facts : Person.Fast.PairCellRightFrame.path.Holds ρ := by
    intro q hq
    exact hp q (List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp end_paths e he) q hq))
  cases recs : mapRecs e.2.2 with
  | nil => exact preserve_same_pair he recs facts hp old
  | cons r rs =>
    cases rs with
    | nil =>
      obtain ⟨J, d, head⟩ := r
      obtain ⟨stable, packed⟩ := maps (J, d, head) (by rw [recs]; simp)
      exact preserve_next_pair he recs facts hp stable packed
    | cons t ts =>
      have shape := (footprint_at he).2
      simp [mapFootprint, recs] at shape

private abbrev endBaseDec := decTabSub Person.Fast.PairCellRightFrame.boundRows dec
abbrev endDec := Person.NestDec.decS endBaseDec endBaseDec

theorem endDec_sound : DecSound endDec :=
  let h := decTabSub_sound Person.Fast.PairCellRightFrame.boundRows_sound dec_sound
  Person.NestDec.decS_sound h h

set_option maxHeartbeats 6000000 in
theorem checked_ends : ends.all (spec.endOkWith Lowered.isa endDec (fun _ _ => true)) = true := by
  native_decide

/-- Use the checked control-flow and rank facts together with semantic buffer
preservation. The candidate's symbolic exploration is shared by both. -/
theorem segment_of_frame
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
    have checks := checked_ends
    have buffer := buffer_after_end
    rw [explored] at checks buffer
    obtain ⟨v, m, hm, tail, steps, frame, seg, next⟩ :=
      spec_seg_at_with (Lowered.symU Person.RqContract.u) endDec_sound w0 N
        (fact := fun r => r.1.Fact r.2.1 r.2.2) (fun _ _ _ _ h => h)
        pre static checks
        (fun e he B hB _ _ _ _ _ _ ρ hp hH hm => buffer e he B hB ρ hp hH hm)
        (fun _ s _ _ ρ _ hw hu hret rep path walk =>
          go_sound (Lowered.symU Person.RqContract.u) dec_sound w0 calls _ _ _ _ _ outs
            accepted ρ s _ hw hu hret rep path (by simp [Spec.start, cutSide]) (by simp) walk)
        k u n sf inv hk run
    exact ⟨v, m, hm, tail, steps, frame, by simpa only [Spec.SegEnd, explored] using seg, next⟩

/-- The checked byte terms with the candidate's unconditional requant contract. -/
private def candidateRequant : Tm → Tm
  | .ite q a b => .ite q (candidateRequant a) (candidateRequant b)
  | .rop op a b => .rop op (candidateRequant a) (candidateRequant b)
  | .rwop op a b => .rwop op (candidateRequant a) (candidateRequant b)
  | .uf 0 a b c => .uf 110 a b c
  | t => t

def values : List Tm := Person.Fast.R.replayValues.map candidateRequant

set_option maxHeartbeats 6000000 in
theorem values_checked : spec.valAt dec values ends = true := by native_decide

/-- Interpret the unconditional value terms using the existing lane finish. -/
theorem values_finish (ρ : Env) (lane : Fin 2) :
    (values[lane.val]'(by exact lane.isLt)).W ρ =
      Person.Fast.finTU.W (Person.Fast.PairCellFinish.pairFinishEnv
        { ρ with u := fun k => ρ.u (if k = 0 then 110 else k) } lane.val) := by
  let candidate : Env := { ρ with u := fun k => ρ.u (if k = 0 then 110 else k) }
  have small := lane.isLt
  rcases (show lane.val = 0 ∨ lane.val = 1 by omega) with h | h
  · simp only [h]
    exact Person.Fast.PairCellFinish.even candidate
  · simp only [h]
    exact Person.Fast.PairCellFinish.odd candidate

open Person.Fast.PairCellFinish Person.RqContract in
/-- Refine the unconditional candidate value to the shared finish for a valid shift. -/
theorem values_finish_shared (T : Typed.TokEnv) (ρ : Env) (lane : Fin 2)
    (contract : ρ.u = u)
    (shift : (-31 : Int) ≤ (pairOperand ρ lane.val 12).toInt ∧
      (pairOperand ρ lane.val 12).toInt ≤ 31) :
    (values[lane.val]'(by exact lane.isLt)).W ρ =
      Person.Fast.finTU.W (pairFinishEnv ρ lane.val) := by
  have signed32 (x : BitVec 32) :
      -(2 ^ 31 : Int) ≤ (x.signExtend 64).toInt ∧ (x.signExtend 64).toInt < 2 ^ 31 := by
    rw [RqK.ti_sext]
    exact ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩
  have acc := signed32 (Person.ConvCmp.lane (ρ.w 1048576) lane.val)
  rw [← laneWord_eq ρ lane] at acc
  have bias : -(2 ^ 31 : Int) ≤ (evalRW .addw (pairOperand ρ lane.val 17)
      (pairLaneWord ρ lane.val)).toInt ∧
      (evalRW .addw (pairOperand ρ lane.val 17) (pairLaneWord ρ lane.val)).toInt < 2 ^ 31 := by
    rw [← sext32_add]
    exact signed32 ((pairOperand ρ lane.val 17 + pairLaneWord ρ lane.val).setWidth 32)
  have mult : -(2 ^ 31 : Int) ≤ (pairOperand ρ lane.val 11).toInt ∧
      (pairOperand ρ lane.val 11).toInt < 2 ^ 31 := by
    exact signed32 (BitVec.ofNat 32 (Shared.readLE (ρ.m 1)
      (ρ.w 11 + 8#64 * ρ.w 39 + BitVec.ofNat 64 (4 * lane.val)) 4))
  have agree (a : Word) (ha : -(2 ^ 31 : Int) ≤ a.toInt ∧ a.toInt < 2 ^ 31) :
      ρ.u 110 a (pairOperand ρ lane.val 11) (pairOperand ρ lane.val 12) =
        ρ.u 0 a (pairOperand ρ lane.val 11) (pairOperand ρ lane.val 12) := by
    rw [contract]
    exact rq_eq T ⟨ha.1, ha.2, mult.1, mult.2, shift.1, shift.2⟩
  rw [values_finish]
  simp only [Person.Fast.finTU, Tm.W, Tm.eval, V.B, V.W, pairFinishEnv, evalBr]
  have laneKeep : pairLaneWord { ρ with u := fun k => ρ.u (if k = 0 then 110 else k) } lane.val =
      pairLaneWord ρ lane.val := rfl
  have operandKeep (k : Nat) :
      pairOperand { ρ with u := fun j => ρ.u (if j = 0 then 110 else j) } lane.val k =
        pairOperand ρ lane.val k := rfl
  by_cases biasZero : ρ.w 17 = 0#64
  · simp [biasZero, laneKeep, operandKeep, agree _ acc]
  · simp [biasZero, laneKeep, operandKeep, agree _ bias]

private theorem shift_address_bounds {ρ : Env} {w0 : Nat → Word}
    (facts : Person.Fast.PairCellRightFrame.path.Holds ρ) (regs : ∀ k, k < 32 → ρ.w k = w0 k)
    {i j : Nat} (hi : i < (w0 30).toNat) (hj : j < 4) :
    let x := w0 12 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j
    x.toNat < (ρ.w 29).toNat ∧ x.toNat < (ρ.w 2).toNat ∧ (ρ.w 2).toNat < 2 ^ 60 := by
  let x := w0 12 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j
  have lo := Person.ConvNest.fact_of facts (show Tm.bnot (.br .bltu
      (.rop .add (.var 12) (.rop .mul (.lit 4) (.var 30))) (.var 12)) ∈ spec.C.facts by native_decide)
  have up := Person.ConvNest.fact_of facts (show Tm.bnot (.br .bltu (.var 29)
      (.rop .add (.var 12) (.rop .mul (.lit 4) (.var 30)))) ∈ spec.C.facts by native_decide)
  have od := Person.ConvNest.fact_of facts
    (show Tm.bnot (.br .bltu (.lit 256) (.var 30)) ∈ spec.C.facts by native_decide)
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_var, Tm.W_rop, Tm.W_lit, evalBr, evalR,
    Bool.not_eq_true', BitVec.ult] at lo up od
  have size : (4#64 * ρ.w 30).toNat = 4 * (ρ.w 30).toNat := by
    rw [BitVec.toNat_mul]
    change (4 * (ρ.w 30).toNat) % 2 ^ 64 = _
    have small : (ρ.w 30).toNat ≤ 256 := Nat.le_of_not_gt (of_decide_eq_false od)
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨addr, below⟩ := Person.NestArith.below
    (BitVec.le_def.mpr (Nat.le_of_not_gt (of_decide_eq_false lo)))
    (BitVec.le_def.mpr (Nat.le_of_not_gt (of_decide_eq_false up)))
    (k := 4 * i + j) (by change _ < (4#64 * ρ.w 30).toNat; rw [size, regs 30 (by decide)]; omega)
  have xBelow : x.toNat < (ρ.w 29).toNat := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, regs 12 (by decide)] at addr
    change (w0 12 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j).toNat < _
    rw [addr, ← regs 12 (by decide)]
    exact below
  have cut : Person.ConvNest.P0R.Holds ρ := by
    have sub : Person.ConvNest.P0R.all
        (fun q => Person.Fast.PairCellRightFrame.path.contains q) = true := by native_decide
    intro q hq
    exact facts q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  obtain ⟨_, _, _, _, _, _, _, _, outputStack, sp⟩ := Person.ConvNest.headR cut
  have order := Person.ConvNest.fact_of facts (show Tm.bnot (.br .bltu
      (.rop .add (.var 29) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30)))
      (.var 29)) ∈ spec.C.facts by native_decide)
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_var, Tm.W_rop, evalBr, evalR,
    Bool.not_eq_true', BitVec.ult] at order
  have noReverse := of_decide_eq_false order
  rw [BitVec.toNat_add, (Person.ConvNest.offR cut).2.2.1] at noReverse
  have xsp : x.toNat < (ρ.w 2).toNat := by
    have nowrap := Person.NestArith.nowrap (BitVec.le_def.mpr (Nat.le_of_not_gt (of_decide_eq_false order)))
    rw [(Person.ConvNest.offR cut).2.2.1] at nowrap
    rw [Nat.mod_eq_of_lt nowrap] at outputStack
    omega
  exact ⟨xBelow, xsp, sp⟩

open Person.Fast.PairCellFinish in
/-- The shift actually read by this lane equals the corresponding entry word. -/
theorem shift_operand_eq {ρ : Env} {w0 : Nat → Word} {v : State} {entry : Word → Byte}
    (facts : Person.Fast.PairCellRightFrame.path.Holds ρ)
    (regs : ∀ k, k < 32 → ρ.w k = w0 k)
    (start : Rep (Lowered.machU Person.RqContract.u) Lowered.isa.ra ρ spec.start v)
    (saved : ∀ i, i < (w0 30).toNat → ∀ j, j < 4 →
      v.mem (w0 12 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
        entry (w0 12 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j))
    (lane : Fin 2) :
    let i := 2 * (ρ.w 39).toNat + lane.val
    i < (w0 30).toNat ∧
      pairOperand ρ lane.val 12 = loadVal .lw entry (w0 12 + BitVec.ofNat 64 (4 * i)) := by
  let i := 2 * (ρ.w 39).toNat + lane.val
  have head : Person.ConvNest.P0R.Holds ρ := by
    have sub : Person.ConvNest.P0R.all
        (fun q => Person.Fast.PairCellRightFrame.path.contains q) = true := by native_decide
    intro q hq
    exact facts q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  obtain ⟨_, _, channel, _, _, _, _, _, _, stack⟩ := Person.ConvNest.headR head
  have laneBound := lane.isLt
  have hi : i < (w0 30).toNat := by rw [← regs 30 (by decide)]; dsimp [i]; omega
  refine ⟨hi, ?_⟩
  have addr : w0 12 + BitVec.ofNat 64 (4 * i) =
      ρ.w 12 + 8#64 * ρ.w 39 + BitVec.ofNat 64 (4 * lane.val) := by
    rw [← regs 12 (by decide)]
    simp only [i, Nat.mul_add, ← Nat.mul_assoc, BitVec.ofNat_add, BitVec.ofNat_mul,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.add_assoc]
    rw [show 4#64 * 2#64 = 8#64 by decide]
  unfold pairOperand
  rw [← addr]
  apply NoCompiler.Rel.loadVal_congr .lw
  apply Shared.readLE_congr
  intro j hj
  have below := (shift_address_bounds facts regs hi hj).2.1
  have stackTerm : stackSt 2384 spec.start.mem = some 1 := by native_decide
  have startMem : v.mem = spec.start.mem.M ρ := start.2.2.2.2.1
  have mem := stackSt_M below (by omega : (ρ.w 2).toNat + 2384 < 2 ^ 64) stackTerm
  rw [← mem, ← startMem]
  exact saved i hi j hj

/-- A candidate visit preserves the whole shift array, including the words
read by later channel pairs. -/
theorem shift_frame {w0 : Nat → Word} {N k : Nat} {u v : State}
    (seg : (spec.toSide (Lowered.machU Person.RqContract.u) Lowered.isa dec replayCode
      Person.ConvHot.Drc w0 N).Seg k u v) :
    ∀ i, i < (w0 30).toNat → ∀ j, j < 4 →
      v.mem (w0 12 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
        u.mem (w0 12 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) := by
  obtain ⟨_, frame, ⟨ρ, regs, _, start, facts, _⟩⟩ := seg
  intro i hi j hj
  let x := w0 12 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j
  obtain ⟨xBelow, xsp, sp⟩ := shift_address_bounds facts regs hi hj
  change x.toNat < (ρ.w 2).toNat at xsp
  obtain ⟨_, apart⟩ := below_output_separated facts xBelow
  apply frame x
  · intro member
    obtain ⟨a, ha, ax⟩ := List.mem_map.mp member
    have well : spec.cells.all (fun a => a.regsOk false) = true := by native_decide
    have ok := List.all_eq_true.mp well a ha
    apply apart (spec.sT dec a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
    rw [sT_W dec_sound facts, regs_of_rep start .var a ok, cell_cv a ok]
    exact ax
  · change ¬ (x - (w0 2 - BitVec.ofNat 64 0)).toNat < 2184
    rw [BitVec.sub_zero, ← regs 2 (by decide), BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega)]
    omega

end Person.Fast.PairCellRightSegment
