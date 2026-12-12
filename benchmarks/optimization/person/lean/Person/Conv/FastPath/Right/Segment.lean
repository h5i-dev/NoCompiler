import Person.Conv.FastPath.Right.SegmentPacked
open NoCompiler.ISA.RV64

/-! # R's explored segment between cuts

The checked ends with the semantic buffer invariant (`segment_of_frame`), the byte values with the
candidate's requant contract (`values_finish_shared`) and the shift array's frame (`shift_frame`). -/

namespace Person.Fast.PairCellRightSegment
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder
open NoCompiler.ISA.RV64.Rel.Replacement.Context (domSubAll_sub)
open Person.Conv.FastPath.Right.Check (certSpec)
open Person.Generated.Replay.Right (replayCode)
set_option maxRecDepth 200000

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
abbrev endDec := Person.Conv.FastPath.LoadDecision.decS endBaseDec endBaseDec

theorem endDec_sound : DecSound endDec :=
  let h := decTabSub_sound Person.Fast.PairCellRightFrame.boundRows_sound dec_sound
  Person.Conv.FastPath.LoadDecision.decS_sound h h

set_option maxHeartbeats 6000000 in
theorem checked_ends : ends.all (spec.endOkWith NoCompiler.ISA.RV64.Rel.Lowered.isa endDec (fun _ _ => true)) = true := by
  native_decide

/-- Use the checked control-flow and rank facts together with semantic buffer
preservation. The candidate's symbolic exploration is shared by both. -/
theorem segment_of_frame
    (w0 : Nat → Word) (N k : Nat) {u sf : State}
    (inv : spec.Inv (NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 N k u)
    (hk : k < N) {n : Nat}
    (run : Core.Run.N ((NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u).step replayCode)
      ((NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u).inD Person.ConvHot.Drc) n u sf) :
    ∃ u' m, m < n ∧ Core.Run.N ((NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u).step replayCode)
      ((NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u).inD Person.ConvHot.Drc) m u' sf ∧
      Core.Steps ((NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u).step replayCode)
        ((NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u).inD Person.ConvHot.Drc) u u' ∧
      (∀ x, x ∉ spec.addrs (NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u) u →
        ¬ spec.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → u'.mem x = u.mem x) ∧
      spec.SegEnd (NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u) NoCompiler.ISA.RV64.Rel.Lowered.isa dec replayCode Person.ConvHot.Drc w0 u u' ∧
      (k + 1 < N → spec.Inv (NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 N (k + 1) u') ∧
      (k + 1 = N → spec.Exit (NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 u') := by
  have nonempty := (Bool.and_eq_true_iff.mp footprints_checked).1
  have pre : spec.pre NoCompiler.ISA.RV64.Rel.Lowered.isa = true := by native_decide
  cases hr : spec.runs NoCompiler.ISA.RV64.Rel.Lowered.isa dec replayCode Person.ConvHot.Drc with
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
      spec_seg_at_with (NoCompiler.ISA.RV64.Rel.Lowered.symU Person.RqContract.u) endDec_sound w0 N
        (fact := fun r => r.1.Fact r.2.1 r.2.2) (fun _ _ _ _ h => h)
        pre static checks
        (fun e he B hB _ _ _ _ _ _ ρ hp hH hm => buffer e he B hB ρ hp hH hm)
        (fun _ s _ _ ρ _ hw hu hret rep path walk =>
          go_sound (NoCompiler.ISA.RV64.Rel.Lowered.symU Person.RqContract.u) dec_sound w0 calls _ _ _ _ _ outs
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

def values : List Tm := Person.Generated.Replay.Right.replayValues.map candidateRequant

set_option maxHeartbeats 6000000 in
theorem values_checked : spec.valAt dec values ends = true := by native_decide

/-- Interpret the unconditional value terms using the existing lane finish. -/
theorem values_finish (ρ : Env) (lane : Fin 2) :
    (values[lane.val]'(by exact lane.isLt)).W ρ =
      Person.Fast.finTU.W (Person.Conv.FastPath.PairCell.Finish.pairFinishEnv
        { ρ with u := fun k => ρ.u (if k = 0 then 110 else k) } lane.val) := by
  let candidate : Env := { ρ with u := fun k => ρ.u (if k = 0 then 110 else k) }
  have small := lane.isLt
  rcases (show lane.val = 0 ∨ lane.val = 1 by omega) with h | h
  · simp only [h]
    exact Person.Conv.FastPath.PairCell.Finish.even candidate
  · simp only [h]
    exact Person.Conv.FastPath.PairCell.Finish.odd candidate

open Person.Conv.FastPath.PairCell.Finish Person.RqContract in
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
  have acc := signed32 (Person.Conv.FastPath.Compare.lane (ρ.w 1048576) lane.val)
  rw [← laneWord_eq ρ lane] at acc
  have bias : -(2 ^ 31 : Int) ≤ (evalRW .addw (pairOperand ρ lane.val 17)
      (pairLaneWord ρ lane.val)).toInt ∧
      (evalRW .addw (pairOperand ρ lane.val 17) (pairLaneWord ρ lane.val)).toInt < 2 ^ 31 := by
    rw [← sext32_add]
    exact signed32 ((pairOperand ρ lane.val 17 + pairLaneWord ρ lane.val).setWidth 32)
  have mult : -(2 ^ 31 : Int) ≤ (pairOperand ρ lane.val 11).toInt ∧
      (pairOperand ρ lane.val 11).toInt < 2 ^ 31 := by
    exact signed32 (BitVec.ofNat 32 (Machine.readLE (ρ.m 1)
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

open Person.Conv.FastPath.PairCell.Finish in
/-- The shift actually read by this lane equals the corresponding entry word. -/
theorem shift_operand_eq {ρ : Env} {w0 : Nat → Word} {v : State} {entry : Word → Byte}
    (facts : Person.Fast.PairCellRightFrame.path.Holds ρ)
    (regs : ∀ k, k < 32 → ρ.w k = w0 k)
    (start : Rep (NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra ρ spec.start v)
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
  apply Machine.readLE_congr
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
    (seg : (spec.toSide (NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u) NoCompiler.ISA.RV64.Rel.Lowered.isa dec replayCode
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
