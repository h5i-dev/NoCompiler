import Person.Conv.FastPath.PairCell.DisjointFrame
import Person.Conv.FastPath.Right.OutputZoneRows
import Person.Conv.FastPath.PairCell.Basic
import Person.Conv.FastPath.Left.PairCellPins
import Person.Conv.FastPath.Left.CellValue
import Person.Conv.FastPath.PairCell.Finish
import Person.Conv.FastPath.Right.Segment
import Person.Generated.Replay.Certificate
import Person.Conv.FastPath.Summary
import Person.Conv.FastPath.Left.VisitTable
import Person.Conv.FastPath.Right.VisitTable
import Person.Conv.FastPath.Left.HeadWords
import Person.Conv.FastPath.Folds
import Person.Conv.FastPath.Reorder.Links
import NoCompiler.Rel.Reorder.Value
import NoCompiler.Rel.Summary.JumpValues
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! Connect checked end terms to the per-cell premise of the reorder rule.
The candidate suffix still has a hand-executed proof in `PairCell`; this
route reads the symbolic end directly. -/

namespace Person.Conv.FastPath.Reorder.PairCell

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen
open Person.Conv.FastPath.PairCell.Basic Person.ConvNest Person.Conv.FastPath.Reorder.Links Person.Conv.FastPath.Compare
open Person.Conv.FinalImage (cLc cRcF)
open Person.ConvHot (Drc)
open NoCompiler.ISA.RV64.Rel.Replacement.Context (stepOf)

abbrev originalCert := Person.Generated.Replay.Certificate.replayCert.R
abbrev cert : ReorderCert := { originalCert with
  left := Person.Conv.FastPath.Left.Check.certSpec
  right := Person.Conv.FastPath.Right.Check.certSpec }
abbrev mach := NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u

variable (dec : Path → Tm → Option Bool) (w0 : Nat → Word) (NL NR : Nat)

/-- Exact per-cell obligation for the final codes at the current cuts. -/
def CellAgreement (rightDec : Path → Tm → Option Bool) : Prop :=
  ∀ i j u u' v v' x,
    cert.left.Inv mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 NL i u →
    cert.right.Inv mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 NR j v →
    (cert.left.toSide mach NoCompiler.ISA.RV64.Rel.Lowered.isa dec cLc Drc w0 NL).Seg i u u' →
    (cert.right.toSide mach NoCompiler.ISA.RV64.Rel.Lowered.isa rightDec cRcF Drc w0 NR).Seg j v v' →
    x ∈ cert.left.addrs mach u → x ∈ cert.right.addrs mach v →
    (∀ y, ¬ (y - cert.out.W (env0 w0)).toNat < (cert.len.W (env0 w0)).toNat →
      ¬ cert.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 y → u.mem y = v.mem y) →
    u.mem x = v.mem x → u'.mem x = v'.mem x

/-- A checked value and the facts needed to interpret it at one visited cell.
The byte is taken at the end cut. -/
structure CheckedCell (S : Spec) (c : Code) (dec : Path → Tm → Option Bool)
    (vals : List Tm) (w0 : Nat → Word) (u u' : State) (x : Word) where
  addr : AExp
  value : Tm
  env : Env
  cell : (addr, value) ∈ S.cells.zip vals
  address : addr.eval (mach.reg u) u.mem (fun _ => 0) = x
  regs : ∀ i, i < 32 → env.w i = w0 i
  contract : env.u = mach.uf
  start : Rep mach NoCompiler.ISA.RV64.Rel.Lowered.isa.ra env S.start u
  facts : (factsPath S.C.facts).Holds env
  jumps : ∃ e ∈ S.endsJ NoCompiler.ISA.RV64.Rel.Lowered.isa dec c Drc,
    e.2.1.Holds env ∧ ∀ r ∈ e.2.2, r.1.Fact r.2.1 r.2.2 env
  buffers : ∀ B ∈ S.bufs, B.Holds S.C.mem env
  written : (value.W env).setWidth 8 = u'.mem x

private theorem checked_cell {valDec : Path → Tm → Option Bool} (sound : DecSound valDec)
    {S : Spec} {c : Code} {vals : List Tm}
    (pre : S.pre NoCompiler.ISA.RV64.Rel.Lowered.isa = true)
    (values : S.valAt valDec vals (S.endsJ NoCompiler.ISA.RV64.Rel.Lowered.isa dec c Drc) = true)
    {u u' : State} {x : Word}
    (seg : S.SegEnd mach NoCompiler.ISA.RV64.Rel.Lowered.isa dec c Drc w0 u u')
    (atCell : x ∈ S.addrs mach u) :
    Nonempty (CheckedCell S c dec vals w0 u u' x) := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp atCell
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have len : vals.length = S.cells.length := by
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp values).1
  have paired : (S.cells[i], vals[i]'(len ▸ hi)) ∈ S.cells.zip vals := by
    refine List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip, len, hi], ?_⟩
    rw [List.getElem_zip]
  obtain ⟨ρ, regs, contract, start, facts, jumps, buffers, written⟩ :=
    Spec.valAt_sound sound pre values seg paired
  refine ⟨⟨_, _, ρ, paired, rfl, regs, contract, start, facts, jumps, buffers, ?_⟩⟩
  rw [← written]
  simp [read8, NoCompiler.Machine.readLE]
  rfl

/-- Extract the checked left byte using the concrete final-code exploration. -/
theorem left_checked_cell {u u' : State} {x : Word}
    (seg : cert.left.SegEnd mach NoCompiler.ISA.RV64.Rel.Lowered.isa Person.Fast.PairCellLeft.checkedSegmentDec cLc Drc w0 u u')
    (member : x ∈ cert.left.addrs mach u) :
    Nonempty (CheckedCell cert.left cLc Person.Fast.PairCellLeft.checkedSegmentDec
      Person.Generated.Replay.Left.replayValues w0 u u' x) :=
  checked_cell Person.Fast.PairCellLeft.checkedSegmentDec w0 Person.Fast.PairCellLeft.valueDec_sound
    (by decide) Person.Fast.PairCellLeft.checked_values seg member

/-- The two checked candidate cells are the even and odd lane addresses in
certificate order. This identifies the selected lane from the end check. -/
private abbrev comparedRight (raw : Bool) : Spec :=
  if raw then Person.Fast.PairCellRightSegment.spec else cert.right

private theorem compared_cells (raw : Bool) : (comparedRight raw).cells = cert.right.cells := by
  cases raw <;> rfl

private theorem compared_head (raw : Bool) {ρ : Env}
    (h : (factsPath (comparedRight raw).C.facts).Holds ρ) : P0R.Holds ρ := by
  have sub : P0R.all (fun q => (factsPath (comparedRight raw).C.facts).contains q) = true := by
    cases raw <;> native_decide
  intro q hq
  exact h q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))

theorem candidate_cell_lane {raw : Bool} {vals : List Tm} {v v' : State} {x : Word}
    (r : CheckedCell (comparedRight raw) cRcF dec vals w0 v v' x) :
    ∃ e : Fin 2, cert.right.cells[e.val]? = some r.addr ∧
      ea v 23 (pairOffset e) = x := by
  have member := (List.of_mem_zip r.cell).1
  rw [compared_cells] at member
  change r.addr ∈
    [.add (.reg 23) (.mul (.lit 0xffffffffffffffff#64) (.lit 1)), .reg 23] at member
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with h | h
  · refine ⟨0, ?_, ?_⟩
    · rw [h]
      rfl
    · rw [← r.address, h]
      change v.reg 23 + ((-1 : BitVec 12).signExtend 64) =
        v.reg 23 + (0xffffffffffffffff#64 * 1)
      exact congrArg (v.reg 23 + ·) (by decide)
  · refine ⟨1, ?_, ?_⟩
    · rw [h]
      rfl
    · rw [← r.address, h]
      change v.reg 23 + 0 = v.reg 23
      simp

private theorem checked_address {S : Spec} {c : Code} {vals : List Tm}
    {u u' : State} {x : Word} (v : CheckedCell S c dec vals w0 u u' x)
    (ok : v.addr.regsOk false = true) :
    (S.sT Person.Conv.FastPath.Reorder.LevelDecision.decV v.addr).W v.env = x := by
  rw [sT_W Person.Conv.FastPath.Reorder.LevelDecision.decV_sound v.facts, regs_of_rep v.start _ _ ok,
    cell_cv (cv' := fun _ => 0) _ ok]
  exact v.address

/-- A common store address identifies the same pixel and the selected
channel in the actual left and right symbolic cut environments. -/
theorem matched_coordinates {raw : Bool} {rightDec : Path → Tm → Option Bool} {valsL valsR : List Tm} {u u' v v' : State} {x : Word}
    (l : CheckedCell cert.left cLc dec valsL w0 u u' x)
    (r : CheckedCell (comparedRight raw) cRcF rightDec valsR w0 v v' x) :
    ∃ e : Fin 2, cert.right.cells[e.val]? = some r.addr ∧
      l.env.w 35 = 2#64 * r.env.w 39 + BitVec.ofNat 64 e.val ∧
      (l.env.w 33).toNat * (w0 4).toNat + (l.env.w 34).toNat = (r.env.w 40).toNat ∧
      (r.env.w 40).toNat < (l.env.w 3).toNat * (l.env.w 4).toNat ∧
      2 * (r.env.w 39).toNat + 1 < (l.env.w 30).toNat := by
  have leftCell : l.addr = cert.left.cells.headD (.lit 0) := by
    have h := (List.of_mem_zip l.cell).1
    change l.addr ∈ [cert.left.cells.headD (.lit 0)] at h
    simpa using h
  have rightFacts := compared_head raw r.facts
  have leftHead : HeadW l.env := headW l.facts
  obtain ⟨pLt, jLt, pairLt, _, pixels, _, _, _, _, _⟩ := headR rightFacts
  have common (k : Nat) (hk : k < 32) : r.env.w k = l.env.w k :=
    (r.regs k hk).trans (l.regs k hk).symm
  have pixelBound : (r.env.w 40).toNat < (l.env.w 3).toNat * (l.env.w 4).toNat := by
    rw [pixels, common 3 (by decide), common 4 (by decide),
      toNat_mul_lt _ _ (by
        have hH : (l.env.w 3).toNat ≤ 128 := BitVec.le_def.mp leftHead.H
        have hW : (l.env.w 4).toNat ≤ 128 := BitVec.le_def.mp leftHead.W
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hH hW) (by decide))] at pLt
    exact pLt
  have addrL := checked_address dec w0 l (by rw [leftCell]; decide)
  rw [leftCell] at addrL
  change (csL.headD (.lit 0)).W l.env = x at addrL
  rw [csL_eq] at addrL
  obtain ⟨e, he, _⟩ := candidate_cell_lane (raw := raw) rightDec w0 r
  have addrR (k : Fin 2) (hk : cert.right.cells[k.val]? = some r.addr) :
      r.env.w 29 + r.env.w 40 * r.env.w 30 + (2#64 * r.env.w 39 + BitVec.ofNat 64 k.val) = x := by
    have eq : k = 0 ∨ k = 1 := by
      rcases k with ⟨n, hn⟩
      have h : n = 0 ∨ n = 1 := by omega
      rcases h with rfl | rfl <;> simp
    rcases eq with rfl | rfl
    · have h : r.addr = cert.right.cells.headD (.lit 0) := by
        exact (Option.some.inj hk).symm
      have a := checked_address rightDec w0 r (by rw [h]; decide)
      rw [h] at a
      have ts : (comparedRight raw).sT Person.Conv.FastPath.Reorder.LevelDecision.decV (cert.right.cells.headD (.lit 0)) = csR.headD (.lit 0) := by
        cases raw <;> native_decide
      rw [ts] at a
      change (csR.headD (.lit 0)).W r.env = x at a
      rw [csR_eq] at a
      simp only [List.headD, c0R, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR] at a
      refine Eq.trans ?_ a
      bv_omega
    · have h : r.addr = cert.right.cells[1] := by
        exact (Option.some.inj hk).symm
      have a := checked_address rightDec w0 r (by rw [h]; decide)
      rw [h] at a
      have ts : (comparedRight raw).sT Person.Conv.FastPath.Reorder.LevelDecision.decV cert.right.cells[1] = csR[1]'(by rw [csR_eq]; decide) := by
        cases raw <;> native_decide
      rw [ts] at a
      change (csR[1]'(by rw [csR_eq]; decide)).W r.env = x at a
      simp only [csR_eq, List.getElem_cons_succ, List.getElem_cons_zero, c1R,
        Tm.W_rop, Tm.W_var, Tm.W_lit, evalR] at a
      refine Eq.trans ?_ a
      bv_omega
  have haddr := addrR e he
  rw [common 29 (by decide), common 30 (by decide)] at haddr
  have laneBound : (2#64 * r.env.w 39 + BitVec.ofNat 64 e.val).toNat < (l.env.w 30).toNat := by
    rw [← common 30 (by decide), BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have hl := e.isLt
    simp only [BitVec.toNat_ofNat] at *
    omega
  have address :
      l.env.w 29 + ((l.env.w 32 * l.env.w 3 + l.env.w 33) * l.env.w 4 + l.env.w 34) *
        l.env.w 30 + l.env.w 35 =
      l.env.w 29 + r.env.w 40 * l.env.w 30 + (2#64 * r.env.w 39 + BitVec.ofNat 64 e.val) :=
    addrL.trans haddr.symm
  obtain ⟨channel, pixel⟩ := cell_match _ _ _ _ _ _ _ _ _ _ leftHead.b0
    (BitVec.lt_def.mp leftHead.y) (BitVec.lt_def.mp leftHead.x) (BitVec.lt_def.mp leftHead.oc)
    pixelBound laneBound (BitVec.le_def.mp leftHead.H) (BitVec.le_def.mp leftHead.W)
    (BitVec.le_def.mp leftHead.OD) address
  refine ⟨e, he, channel, ?_, pixelBound, ?_⟩
  · simpa only [l.regs 4 (by decide)] using pixel
  · simpa only [common 30 (by decide)] using pairLt

private theorem below_output_agree {vals : List Tm} {u u' v : State} {x : Word}
    (l : CheckedCell cert.left cLc dec vals w0 u u' x)
    (agree : ∀ y, ¬ (y - cert.out.W (env0 w0)).toNat < (cert.len.W (env0 w0)).toNat →
      ¬ cert.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 y → u.mem y = v.mem y)
    (y : Word) (hy : y.toNat < (l.env.w 29).toNat) : u.mem y = v.mem y := by
  have h : HeadW l.env := headW l.facts
  have e (k : Nat) (hk : k < 32) := l.regs k hk
  have noWrap := Person.NestArith.nowrap h.O1
  have outSp := BitVec.le_def.mp h.Osp
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt noWrap] at outSp
  obtain ⟨out, zone⟩ := Person.Conv.FastPath.Reorder.Links.outside y (l.env.w 29) (l.env.w 2)
    (l.env.w 3 * l.env.w 4 * l.env.w 30) hy outSp (BitVec.lt_def.mp h.sp)
  apply agree y
  · rw [e 29 (by decide), e 3 (by decide), e 4 (by decide), e 30 (by decide)] at out
    exact out
  · rw [e 2 (by decide)] at zone
    exact zone

/-- At the matched channel, the frame covers the multiplier, shift and bias
loads. The proof uses the array bounds already supplied by the left cut. -/
theorem requant_words_agree {vals : List Tm} {u u' v : State} {x : Word}
    (l : CheckedCell cert.left cLc dec vals w0 u u' x)
    (agree : ∀ y, ¬ (y - cert.out.W (env0 w0)).toNat < (cert.len.W (env0 w0)).toNat →
      ¬ cert.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 y → u.mem y = v.mem y) :
    ∀ k ∈ [11, 12, 17],
      loadVal .lw u.mem (w0 k + BitVec.ofNat 64 (4 * (l.env.w 35).toNat)) =
      loadVal .lw v.mem (w0 k + BitVec.ofNat 64 (4 * (l.env.w 35).toNat)) := by
  have h : HeadW l.env := headW l.facts
  have e (k : Nat) (hk : k < 32) := l.regs k hk
  have low := below_output_agree dec w0 l agree
  have words (B : Word) (hn : B ≤ B + 4 * l.env.w 30)
      (hb : B + 4 * l.env.w 30 ≤ l.env.w 29) :
      loadVal .lw u.mem (B + BitVec.ofNat 64 (4 * (l.env.w 35).toNat)) =
      loadVal .lw v.mem (B + BitVec.ofNat 64 (4 * (l.env.w 35).toNat)) := by
    apply Person.Conv.FastPath.Reorder.Links.lw_congr
    intro i hi
    apply low
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hoc := BitVec.lt_def.mp h.oc
    have hn4 : (4 * l.env.w 30).toNat = 4 * (l.env.w 30).toNat :=
      Person.Conv.FastPath.Reorder.Links.toNat_mul_lt _ _ (by
        have hOD : (l.env.w 30).toNat ≤ 256 := BitVec.le_def.mp h.OD
        change 4 * (l.env.w 30).toNat < 2 ^ 64
        omega)
    obtain ⟨addr, lt⟩ := Person.NestArith.below hn hb
      (k := 4 * (l.env.w 35).toNat + i) (by rw [hn4]; omega)
    rwa [addr]
  intro k hk
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · simpa only [e 11 (by decide)] using words _ h.MU1 h.MU2
  · simpa only [e 12 (by decide)] using words _ h.SH1 h.SH2
  · simpa only [e 17 (by decide)] using words _ h.BI1 h.BI2

/-- Interpret the checked original byte at its current pixel and channel. -/
theorem left_finish {u u' : State} {x : Word}
    (l : CheckedCell cert.left cLc Person.Fast.PairCellLeft.checkedSegmentDec
      Person.Generated.Replay.Left.replayValues w0 u u' x) :
    u'.mem x = Person.Fast.finU w0 u.mem (l.env.w 35).toNat
      (accL (l.env.w 31).toNat
        (fW u.mem (l.env.w 16) (l.env.w 31).toNat (l.env.w 35).toNat)
        (xIn u.mem (l.env.w 14) (l.env.w 31).toNat
          ((l.env.w 33).toNat * (l.env.w 4).toNat + (l.env.w 34).toNat))) := by
  have value : l.value = Person.Fast.vLU := by
    have h := (List.of_mem_zip l.cell).2
    change l.value ∈ [Person.Fast.vLU] at h
    exact List.mem_singleton.mp h
  obtain ⟨out, memOut, path, facts⟩ := l.jumps
  have checked := List.all_eq_true.mp Person.Fast.PairCellLeft.pins_checked out memOut
  have one := List.length_eq_one_iff.mp (beq_iff_eq.mp (Bool.and_eq_true_iff.mp checked).1)
  obtain ⟨⟨jump, depth, start⟩, eq⟩ := one
  have member : (jump, depth, start) ∈ out.2.2 := by rw [eq]; simp
  have checkJump := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 _ member
  have fact := facts _ member
  cases jump with
  | map _ => simp at checkJump
  | sum J =>
    simp only [Bool.and_eq_true, beq_iff_eq] at checkJump
    obtain ⟨⟨⟨⟨⟨⟨⟨pin, mem⟩, hd⟩, hg⟩, hN⟩, hk⟩, ha⟩, hw32⟩ := checkJump
    subst depth
    have h := headW l.facts
    have sp : (l.env.w 2).toNat < 2 ^ 60 := BitVec.lt_def.mp h.sp
    have outSp := BitVec.le_def.mp h.Osp
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Person.NestArith.nowrap h.O1)] at outSp
    have below {y : Word} (hy : y.toNat < (l.env.w 29).toNat) : y.toNat < (l.env.w 2).toNat := by
      omega
    have stack : stackSt 2384 cert.left.start.mem = some 1 := by native_decide
    have startMem : u.mem = cert.left.start.mem.M l.env := l.start.2.2.2.2.1
    have memEq (y : Word) (hy : y.toNat < (l.env.w 29).toNat) : l.env.m 1 y = u.mem y := by
      rw [startMem, stackSt_M (below hy) (by omega) stack]
    have dLow : 1 ≤ (l.env.w 31).toNat := by
      have d8 : 8 ≤ (l.env.w 31).toNat := BitVec.le_def.mp h.D8
      omega
    rw [← l.written, value]
    exact Person.Fast.valLU_core l.contract l.regs fact hg hN hk ha hw32
      (J.pinOk_w Person.Fast.PairCellLeft.pinDec_sound pin path)
      (fun _ hy => J.memOk_m mem hy (by omega)) memEq
      h.y h.x h.oc h.H h.W h.OD h.D dLow (by omega)
      h.IN1 h.IN2 h.FL1 h.FL2 h.MU1 h.MU2 h.SH1 h.SH2 h.BI1 h.BI2

theorem right_mem_outside_stack {raw : Bool} {dec : Path → Tm → Option Bool} {w0 : Nat → Word}
    {vals : List Tm} {u u' : State} {x y : Word}
    (r : CheckedCell (comparedRight raw) cRcF dec vals w0 u u' x)
    (outside : ¬ (⟨r.env.w 2, 2384⟩ : Region).mem y) :
    r.env.m 1 y = u.mem y := by
  have hold := compared_head raw r.facts
  have hsp := (Person.ConvNest.headR hold).2.2.2.2.2.2.2.2.2
  have noWrap : (r.env.w 2).toNat + 2384 < 2 ^ 64 := by omega
  have stack : stackSt 2384 (comparedRight raw).start.mem = some 1 := by cases raw <;> native_decide
  have mem : u.mem = (comparedRight raw).start.mem.M r.env := r.start.2.2.2.2.1
  rw [mem, Person.Conv.FastPath.PairCell.DisjointFrame.stackSt_mem_of_disjoint stack noWrap outside]
theorem right_operand_of_byte_frame {raw : Bool} {decL decR : Path → Tm → Option Bool} {w0 : Nat → Word}
    {valsL valsR : List Tm} {u u' v v' : State} {x : Word}
    (l : CheckedCell cert.left cLc decL valsL w0 u u' x)
    (r : CheckedCell (comparedRight raw) cRcF decR valsR w0 v v' x)
    (e : Fin 2) (channel : l.env.w 35 = 2#64 * r.env.w 39 + BitVec.ofNat 64 e.val)
    (k : Nat) (hk : k ∈ [11, 12, 17])
    (outside : ∀ i < 4,
      let y := w0 k + BitVec.ofNat 64 (4 * (l.env.w 35).toNat) + BitVec.ofNat 64 i
      ¬ (⟨r.env.w 2, 2384⟩ : Region).mem y) :
    Person.Conv.FastPath.PairCell.Finish.pairOperand r.env e.val k =
      loadVal .lw v.mem (w0 k + BitVec.ofNat 64 (4 * (l.env.w 35).toNat)) := by
  have hk32 : k < 32 := by simp at hk; omega
  have addr : w0 k + BitVec.ofNat 64 (4 * (l.env.w 35).toNat) =
      r.env.w k + 8#64 * r.env.w 39 + BitVec.ofNat 64 (4 * e.val) := by
    rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, channel, ← r.regs k hk32, BitVec.ofNat_mul]
    simp only [BitVec.setWidth_eq, BitVec.mul_add, ← BitVec.mul_assoc, BitVec.add_assoc]
    rfl
  unfold Person.Conv.FastPath.PairCell.Finish.pairOperand
  rw [← addr]
  apply Person.Conv.FastPath.Reorder.Links.lw_congr
  intro i hi
  exact right_mem_outside_stack (raw := raw) r (outside i hi)

theorem right_operand {raw : Bool} {decL decR : Path → Tm → Option Bool} {w0 : Nat → Word}
    {valsL valsR : List Tm} {u u' v v' : State} {x : Word}
    (l : CheckedCell cert.left cLc decL valsL w0 u u' x)
    (r : CheckedCell (comparedRight raw) cRcF decR valsR w0 v v' x)
    (e : Fin 2) (channel : l.env.w 35 = 2#64 * r.env.w 39 + BitVec.ofNat 64 e.val)
    (k : Nat) (hk : k ∈ [11, 12, 17]) :
    Person.Conv.FastPath.PairCell.Finish.pairOperand r.env e.val k =
      loadVal .lw v.mem (w0 k + BitVec.ofNat 64 (4 * (l.env.w 35).toNat)) := by
  have hk32 : k < 32 := by simp at hk; omega
  have h : Person.ConvNest.HeadW l.env := Person.ConvNest.headW l.facts
  have bound : l.env.w k ≤ l.env.w k + 4 * l.env.w 30 ∧
      l.env.w k + 4 * l.env.w 30 ≤ l.env.w 29 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨h.MU1, h.MU2⟩
    · exact ⟨h.SH1, h.SH2⟩
    · exact ⟨h.BI1, h.BI2⟩
  apply right_operand_of_byte_frame (raw := raw) l r e channel k hk
  intro i hi
  change ¬ (w0 k + BitVec.ofNat 64 (4 * (l.env.w 35).toNat) + BitVec.ofNat 64 i - r.env.w 2).toNat < 2384
  rw [← l.regs k hk32, BitVec.add_assoc, ← BitVec.ofNat_add,
    r.regs 2 (by decide), ← l.regs 2 (by decide)]
  have hoc := BitVec.lt_def.mp h.oc
  have od : (l.env.w 30).toNat ≤ 256 := BitVec.le_def.mp h.OD
  have scale : (4 * l.env.w 30).toNat = 4 * (l.env.w 30).toNat :=
    Person.Conv.FastPath.Reorder.Links.toNat_mul_lt _ _ (by change 4 * (l.env.w 30).toNat < 2 ^ 64; omega)
  obtain ⟨atNat, below⟩ := Person.NestArith.below bound.1 bound.2
    (k := 4 * (l.env.w 35).toNat + i) (by rw [scale]; omega)
  have lower := Nat.lt_of_lt_of_le below (BitVec.le_def.mp (BitVec.le_trans h.O1 h.Osp))
  have stack : (l.env.w 2).toNat < 2 ^ 60 := BitVec.lt_def.mp h.sp
  generalize hs : l.env.w 2 = sp at lower stack ⊢
  generalize he : l.env.w k + BitVec.ofNat 64 (4 * (l.env.w 35).toNat + i) = x at atNat ⊢
  rw [← atNat] at lower
  bv_omega

/-- Every input byte for the pixel and filter byte for an output channel
agrees between the two visit memories. Bounds are in the cut's coordinates. -/
theorem dot_inputs_agree {vals : List Tm} {u u' v : State} {x : Word}
    (l : CheckedCell cert.left cLc dec vals w0 u u' x)
    (agree : ∀ y, ¬ (y - cert.out.W (env0 w0)).toNat < (cert.len.W (env0 w0)).toNat →
      ¬ cert.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 y → u.mem y = v.mem y)
    {p oc : Nat}
    (pixel : p < (l.env.w 3).toNat * (l.env.w 4).toNat)
    (channel : oc < (l.env.w 30).toNat) :
    (∀ i < (l.env.w 31).toNat,
      Person.Conv.FastPath.Compare.xIn u.mem (w0 14) (l.env.w 31).toNat p i =
      Person.Conv.FastPath.Compare.xIn v.mem (w0 14) (l.env.w 31).toNat p i) ∧
    ∀ i < (l.env.w 31).toNat,
      Person.Conv.FastPath.Compare.fW u.mem (w0 16) (l.env.w 31).toNat oc i =
      Person.Conv.FastPath.Compare.fW v.mem (w0 16) (l.env.w 31).toNat oc i := by
  have h : HeadW l.env := headW l.facts
  have low := below_output_agree dec w0 l agree
  have offset_lt {j n i : Nat} (hj : j < n) (hi : i < (l.env.w 31).toNat) :
      j * (l.env.w 31).toNat + i < n * (l.env.w 31).toNat := by
    have hmul := Nat.mul_le_mul_right (l.env.w 31).toNat (show j + 1 ≤ n by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  constructor
  · intro i hi
    unfold Person.Conv.FastPath.Compare.xIn Person.Conv.FastPath.Compare.sb
    rw [← l.regs 14 (by decide)]
    obtain ⟨addr, lt⟩ := Person.NestArith.below h.IN1 h.IN2
      (k := p * (l.env.w 31).toNat + i) (by rw [prod3_small h.H h.W h.D]; exact offset_lt pixel hi)
    rw [low _ (by rwa [addr])]
  · intro i hi
    unfold Person.Conv.FastPath.Compare.fW Person.Conv.FastPath.Compare.sb
    rw [← l.regs 16 (by decide)]
    have size : (l.env.w 30 * l.env.w 31).toNat = (l.env.w 30).toNat * (l.env.w 31).toNat :=
      Person.Conv.FastPath.Reorder.Links.toNat_mul_lt _ _ (by
        have hOD : (l.env.w 30).toNat ≤ 256 := BitVec.le_def.mp h.OD
        have hD : (l.env.w 31).toNat ≤ 256 := BitVec.le_def.mp h.D
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hOD hD) (by decide))
    obtain ⟨addr, lt⟩ := Person.NestArith.below h.FL1 h.FL2
      (k := oc * (l.env.w 31).toNat + i) (by rw [size]; exact offset_lt channel hi)
    rw [low _ (by rwa [addr])]

/-- Reduce the cell obligation to comparing the terms certified at the
matched address. Neither an intermediate store state nor a suffix frame
for the selected address is needed. -/
theorem hcell_of_checked_values {rightDec valDecL valDecR : Path → Tm → Option Bool}
    (soundL : DecSound valDecL) (soundR : DecSound valDecR) {valsL valsR : List Tm}
    (valuesL : cert.left.valAt valDecL valsL
      (cert.left.endsJ NoCompiler.ISA.RV64.Rel.Lowered.isa dec cLc Drc) = true)
    (valuesR : cert.right.valAt valDecR valsR
      (cert.right.endsJ NoCompiler.ISA.RV64.Rel.Lowered.isa rightDec cRcF Drc) = true)
    (link : ∀ i j u u' v v' x,
      cert.left.Inv mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 NL i u →
      cert.right.Inv mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 NR j v →
      (∀ y, ¬ (y - cert.out.W (env0 w0)).toNat < (cert.len.W (env0 w0)).toNat →
        ¬ cert.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 y → u.mem y = v.mem y) →
      u.mem x = v.mem x →
      ∀ (l : CheckedCell cert.left cLc dec valsL w0 u u' x)
        (r : CheckedCell cert.right cRcF rightDec valsR w0 v v' x) (e : Fin 2),
        cert.right.cells[e.val]? = some r.addr →
        l.env.w 35 = 2#64 * r.env.w 39 + BitVec.ofNat 64 e.val →
        (l.env.w 33).toNat * (w0 4).toNat + (l.env.w 34).toNat = (r.env.w 40).toNat →
        (∀ k ∈ [11, 12, 17],
          loadVal .lw u.mem (w0 k + BitVec.ofNat 64 (4 * (l.env.w 35).toNat)) =
          loadVal .lw v.mem (w0 k + BitVec.ofNat 64 (4 * (l.env.w 35).toNat))) →
        (∀ k < (l.env.w 31).toNat,
          Person.Conv.FastPath.Compare.xIn u.mem (w0 14) (l.env.w 31).toNat (r.env.w 40).toNat k =
          Person.Conv.FastPath.Compare.xIn v.mem (w0 14) (l.env.w 31).toNat (r.env.w 40).toNat k) →
        (∀ b ≤ 1, ∀ k < (l.env.w 31).toNat,
          Person.Conv.FastPath.Compare.fW u.mem (w0 16) (l.env.w 31).toNat (2 * (r.env.w 39).toNat + b) k =
          Person.Conv.FastPath.Compare.fW v.mem (w0 16) (l.env.w 31).toNat (2 * (r.env.w 39).toNat + b) k) →
        (l.value.W l.env).setWidth 8 = (r.value.W r.env).setWidth 8) :
    CellAgreement dec w0 NL NR rightDec := by
  intro i j u u' v v' x invL invR segL segR atL atR agree old
  obtain ⟨l⟩ := checked_cell dec w0 soundL (by decide) valuesL segL.2.2 atL
  obtain ⟨r⟩ := checked_cell rightDec w0 soundR (by decide) valuesR segR.2.2 atR
  obtain ⟨e, lane, channel, pixel, pixelBound, pairBound⟩ := matched_coordinates (raw := false) dec w0 l r
  have input := (dot_inputs_agree dec w0 l agree pixelBound (by omega :
    2 * (r.env.w 39).toNat + 1 < (l.env.w 30).toNat)).1
  have filter b (hb : b ≤ 1) :=
    (dot_inputs_agree dec w0 l agree pixelBound (by omega :
      2 * (r.env.w 39).toNat + b < (l.env.w 30).toNat)).2
  exact l.written.symm.trans
    ((link i j u u' v v' x invL invR agree old l r e lane channel pixel
      (requant_words_agree dec w0 l agree) input filter).trans r.written)

/-- The candidate byte certified for the matched lane uses the shared finish. -/
theorem candidate_finish {rightDec : Path → Tm → Option Bool} {v v' : State} {x : Word}
    (r : CheckedCell cert.right cRcF rightDec Person.Generated.Replay.Right.replayValues w0 v v' x)
    (e : Fin 2) (lane : cert.right.cells[e.val]? = some r.addr) :
    (Person.Fast.finTU.W (Person.Conv.FastPath.PairCell.Finish.pairFinishEnv r.env e.val)).setWidth 8 =
      v'.mem x := by
  have er := e.isLt
  have laneIndex : e.val = 0 ∨ e.val = 1 := by omega
  have written := r.written
  have member := r.cell
  change (r.addr, r.value) ∈
    [(cert.right.cells[0], Person.Generated.Replay.Right.replayValues[0]),
     (cert.right.cells[1], Person.Generated.Replay.Right.replayValues[1])] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  have distinct : cert.right.cells[0]? ≠ cert.right.cells[1]? := by decide
  rcases laneIndex with h | h
  · rw [h] at lane ⊢
    rcases member with ⟨_, vEq⟩ | ⟨aEq, _⟩
    · rw [vEq] at written
      rw [← Person.Conv.FastPath.PairCell.Finish.even]
      exact written
    · exact False.elim (distinct (lane.trans (congrArg some aEq)))
  · rw [h] at lane ⊢
    rcases member with ⟨aEq, _⟩ | ⟨_, vEq⟩
    · exact False.elim (distinct ((congrArg some aEq).symm.trans lane.symm))
    · rw [vEq] at written
      rw [← Person.Conv.FastPath.PairCell.Finish.odd]
      exact written

/-- At a matched cell, only the packed lane remains to be compared with
the scalar accumulator. The checker supplies both actual written bytes. -/
private theorem cell_of_lane_with {raw : Bool} {valsR : List Tm} {rightDec : Path → Tm → Option Bool} {u u' v v' : State} {x : Word}
    (l : CheckedCell cert.left cLc Person.Fast.PairCellLeft.checkedSegmentDec
      Person.Generated.Replay.Left.replayValues w0 u u' x)
    (r : CheckedCell (comparedRight raw) cRcF rightDec valsR w0 v v' x)
    (e : Fin 2)
    (written : (Person.Fast.finTU.W (Person.Conv.FastPath.PairCell.Finish.pairFinishEnv r.env e.val)).setWidth 8 =
      v'.mem x)
    (channel : l.env.w 35 = 2#64 * r.env.w 39 + BitVec.ofNat 64 e.val)
    (params : ∀ k ∈ [11, 12, 17],
      loadVal .lw u.mem (w0 k + BitVec.ofNat 64 (4 * (l.env.w 35).toNat)) =
      loadVal .lw v.mem (w0 k + BitVec.ofNat 64 (4 * (l.env.w 35).toNat)))
    (lane : Person.Conv.FastPath.Compare.lane (r.env.w 1048576) e.val =
      accL (l.env.w 31).toNat
        (fW u.mem (l.env.w 16) (l.env.w 31).toNat (l.env.w 35).toNat)
        (xIn u.mem (l.env.w 14) (l.env.w 31).toNat
          ((l.env.w 33).toNat * (l.env.w 4).toNat + (l.env.w 34).toNat))) :
    u'.mem x = v'.mem x := by
  rw [left_finish w0 l, ← written]
  apply congrArg (fun a : Word => a.setWidth 8)
  symm
  refine Person.Fast.finTU_W (ρ := Person.Conv.FastPath.PairCell.Finish.pairFinishEnv r.env e.val)
    (w0 := w0) (m := u.mem) (oc := (l.env.w 35).toNat) r.contract ?_
  have p (k : Nat) (hk : k ∈ [11, 12, 17]) : Person.Conv.FastPath.PairCell.Finish.pairOperand r.env e.val k =
      (opT (l.env.w 35).toNat (w0 k)).W (mEnv u.mem) := by
    have addr : evalR .sh2add (BitVec.ofNat 64 (l.env.w 35).toNat) (w0 k) =
        w0 k + BitVec.ofNat 64 (4 * (l.env.w 35).toNat) := by
      simpa using sh2_word (l.env.w 35).toNat (w0 k) 0
    simp only [opT, Tm.W_ld, Tm.M_mvar, Tm.W_rop, Tm.W_lit, mEnv, addr]
    exact (right_operand (raw := raw) l r e channel k hk).trans (params k hk).symm
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r.regs 10 (by decide)
  · exact r.regs 13 (by decide)
  · exact r.regs 15 (by decide)
  · exact r.regs 17 (by decide)
  · exact (Person.Conv.FastPath.PairCell.Finish.laneWord_eq r.env e).trans (congrArg (·.signExtend 64) lane)
  · exact p 11 (by decide)
  · exact p 12 (by decide)
  · exact p 17 (by decide)

theorem cell_of_lane {rightDec : Path → Tm → Option Bool} {u u' v v' : State} {x : Word}
    (l : CheckedCell cert.left cLc Person.Fast.PairCellLeft.checkedSegmentDec
      Person.Generated.Replay.Left.replayValues w0 u u' x)
    (r : CheckedCell cert.right cRcF rightDec Person.Generated.Replay.Right.replayValues w0 v v' x)
    (e : Fin 2) (laneAddr : cert.right.cells[e.val]? = some r.addr)
    (channel : l.env.w 35 = 2#64 * r.env.w 39 + BitVec.ofNat 64 e.val)
    (params : ∀ k ∈ [11, 12, 17],
      loadVal .lw u.mem (w0 k + BitVec.ofNat 64 (4 * (l.env.w 35).toNat)) =
      loadVal .lw v.mem (w0 k + BitVec.ofNat 64 (4 * (l.env.w 35).toNat)))
    (lane : Person.Conv.FastPath.Compare.lane (r.env.w 1048576) e.val =
      accL (l.env.w 31).toNat
        (fW u.mem (l.env.w 16) (l.env.w 31).toNat (l.env.w 35).toNat)
        (xIn u.mem (l.env.w 14) (l.env.w 31).toNat
          ((l.env.w 33).toNat * (l.env.w 4).toNat + (l.env.w 34).toNat))) :
    u'.mem x = v'.mem x := by
  exact cell_of_lane_with (raw := false) w0 l r e (candidate_finish w0 r e laneAddr) channel params lane

/-- Compare the scalar and packed accumulators at a matched address using
the already-proved byte agreements for the input and the two filters. -/
theorem lane_of_packed {raw : Bool} {valsR : List Tm} {rightDec : Path → Tm → Option Bool} {u u' v v' : State} {x : Word}
    (l : CheckedCell cert.left cLc Person.Fast.PairCellLeft.checkedSegmentDec
      Person.Generated.Replay.Left.replayValues w0 u u' x)
    (r : CheckedCell (comparedRight raw) cRcF rightDec valsR w0 v v' x)
    (e : Fin 2) (channel : l.env.w 35 = 2#64 * r.env.w 39 + BitVec.ofNat 64 e.val)
    (pixel : (l.env.w 33).toNat * (w0 4).toNat + (l.env.w 34).toNat = (r.env.w 40).toNat)
    (input : ∀ k < (l.env.w 31).toNat,
      xIn u.mem (w0 14) (l.env.w 31).toNat (r.env.w 40).toNat k =
      xIn v.mem (w0 14) (l.env.w 31).toNat (r.env.w 40).toNat k)
    (filter : ∀ b ≤ 1, ∀ k < (l.env.w 31).toNat,
      fW u.mem (w0 16) (l.env.w 31).toNat (2 * (r.env.w 39).toNat + b) k =
      fW v.mem (w0 16) (l.env.w 31).toNat (2 * (r.env.w 39).toNat + b) k)
    (depth : (l.env.w 31).toNat = 8 * (r.env.w 42).toNat)
    (packed : r.env.w 1048576 =
      accR (r.env.w 42).toNat
        (fW v.mem (w0 16) (l.env.w 31).toNat (2 * (r.env.w 39).toNat))
        (fW v.mem (w0 16) (l.env.w 31).toNat (2 * (r.env.w 39).toNat + 1))
        (xIn v.mem (w0 14) (l.env.w 31).toNat (r.env.w 40).toNat)) :
    lane (r.env.w 1048576) e.val =
      accL (l.env.w 31).toNat
        (fW u.mem (l.env.w 16) (l.env.w 31).toNat (l.env.w 35).toNat)
        (xIn u.mem (l.env.w 14) (l.env.w 31).toNat
          ((l.env.w 33).toNat * (l.env.w 4).toNat + (l.env.w 34).toNat)) := by
  have heads := compared_head raw r.facts
  have j := (headR heads).2.1
  have eBound := e.isLt
  have ch : (l.env.w 35).toNat = 2 * (r.env.w 39).toNat + e.val := by
    rw [channel, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    change ((2 * (r.env.w 39).toNat) % 2 ^ 64 + e.val % 2 ^ 64) % 2 ^ 64 = _
    simp [Nat.mod_eq_of_lt (show 2 * (r.env.w 39).toNat < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show e.val < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 2 * (r.env.w 39).toNat + e.val < 2 ^ 64 by omega)]
  let f (b : Nat) := fW v.mem (w0 16) (l.env.w 31).toNat (2 * (r.env.w 39).toNat + b)
  let inputs := xIn v.mem (w0 14) (l.env.w 31).toNat (r.env.w 40).toNat
  have d : 8 * (r.env.w 42).toNat ≤ 256 := by
    rw [← depth]
    exact BitVec.le_def.mp (headW l.facts).D
  have hf : ∀ k < 8 * (r.env.w 42).toNat, -128 ≤ f 0 k ∧ f 0 k ≤ 127 :=
    fun _ _ => sb_range _ _
  have hx : ∀ k < 8 * (r.env.w 42).toNat, 0 ≤ inputs k ∧ inputs k ≤ 255 := by
    intro k _
    unfold inputs xIn
    have h := sb_range v.mem (w0 14 +
      BitVec.ofNat 64 ((r.env.w 40).toNat * (l.env.w 31).toNat + k))
    omega
  have cmp : lane (r.env.w 1048576) e.val = accL (l.env.w 31).toNat (f e.val) inputs := by
    obtain ⟨low, high⟩ := cmp_lanes _ d (f 0) (f 1) inputs hf hx
    rw [packed]
    change lane (accR (r.env.w 42).toNat (f 0) (f 1) inputs) e.val = _
    rw [← depth] at low high
    rcases (show e.val = 0 ∨ e.val = 1 by omega) with h | h
    · rw [h]; exact low
    · rw [h]; exact high
  rw [cmp, ch, l.regs 16 (by decide), l.regs 14 (by decide), l.regs 4 (by decide), pixel]
  apply Person.Conv.FastPath.Folds.bsum_congr
  intro k hk
  rw [input k hk, filter e.val (by omega) k hk]

/-- The remaining value obligation for the checked candidate segment. -/
def PackedResult (rightDec : Path → Tm → Option Bool) : Prop :=
  ∀ {v v' x}, (r : CheckedCell cert.right cRcF rightDec Person.Generated.Replay.Right.replayValues w0 v v' x) →
    r.env.w 1048576 =
      accR (r.env.w 42).toNat
        (fW v.mem (w0 16) (w0 31).toNat (2 * (r.env.w 39).toNat))
        (fW v.mem (w0 16) (w0 31).toNat (2 * (r.env.w 39).toNat + 1))
        (xIn v.mem (w0 14) (w0 31).toNat (r.env.w 40).toNat)

abbrev sharedRightDec := decN cert.right.decX

set_option maxHeartbeats 0 in
private theorem shared_dot_entries :
    (cert.right.endsJ NoCompiler.ISA.RV64.Rel.Lowered.isa sharedRightDec cRcF Drc).all
      Person.Fast.PairCellRightSegment.dotEntryOk = true := by
  native_decide

theorem packed_result : PackedResult w0 sharedRightDec := by
  intro v v' x r
  obtain ⟨e, member, path, jumps⟩ := r.jumps
  have checked := List.all_eq_true.mp shared_dot_entries e member
  have head : Person.Fast.PairCellRightFrame.path.Holds r.env := by
    have sub : Person.Fast.PairCellRightFrame.path.all
        ((factsPath cert.right.C.facts).contains ·) = true := by native_decide
    intro q hq
    exact r.facts q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  exact Person.Fast.PairCellRightSegment.packed_at_state
    checked r.regs r.start head path jumps r.buffers

theorem hcell_of_packed {rightDec : Path → Tm → Option Bool}
    (sound : DecSound rightDec)
    (values : cert.right.valAt rightDec Person.Generated.Replay.Right.replayValues
      (cert.right.endsJ NoCompiler.ISA.RV64.Rel.Lowered.isa rightDec cRcF Drc) = true)
    (packed : PackedResult w0 rightDec) :
    CellAgreement Person.Fast.PairCellLeft.checkedSegmentDec w0 NL NR rightDec := by
  refine hcell_of_checked_values Person.Fast.PairCellLeft.checkedSegmentDec w0 NL NR
    Person.Fast.PairCellLeft.valueDec_sound sound Person.Fast.PairCellLeft.checked_values values ?_
  intro _ _ _ _ _ _ _ _ _ _ _ l r e addr channel pixel params input filter
  have hDepth := fact_of r.facts (show Tm.br .beq (.var 31) (.rop .mul (.lit 8) (.var 42)) ∈
      cert.right.C.facts by native_decide)
  have hBound := fact_of r.facts (show Tm.bnot (.br .bltu (.lit 32) (.var 42)) ∈
      cert.right.C.facts by native_decide)
  simp only [Tm.B_br, Tm.W_rop, Tm.W_lit, Tm.W_var, evalR, evalBr, beq_iff_eq] at hDepth
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_lit, Tm.W_var, evalBr, BitVec.ult,
    Bool.not_eq_true'] at hBound
  have depth : (l.env.w 31).toNat = 8 * (r.env.w 42).toNat := by
    rw [l.regs 31 (by decide), ← r.regs 31 (by decide), hDepth, BitVec.toNat_mul]
    change (8 * (r.env.w 42).toNat) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by have h : ¬ 32 < (r.env.w 42).toNat := of_decide_eq_false hBound; omega)
  have laneEq := lane_of_packed (raw := false) w0 l r e channel pixel input filter depth
    (by rw [l.regs 31 (by decide)]; exact packed r)
  exact l.written.trans ((cell_of_lane w0 l r e addr channel params laneEq).trans r.written.symm)

set_option maxHeartbeats 0 in
theorem shared_hcell :
    CellAgreement Person.Fast.PairCellLeft.checkedSegmentDec w0 NL NR sharedRightDec := by
  apply hcell_of_packed w0 NL NR (decN_sound cert.right.decX_sound)
  · native_decide
  · exact packed_result w0

/-- The existing sound visit table also checks the current left cut. -/
theorem left_visit :
    cert.left.visitOk NoCompiler.ISA.RV64.Rel.Lowered.isa (decTab Person.ConvNest.tabL Person.Conv.FastPath.Reorder.LevelDecision.decV)
      cert.out cert.len cert.lim = true :=
  Person.ConvNest.hvL_tab

theorem left_visit_sound : DecSound (decTab Person.ConvNest.tabL Person.Conv.FastPath.Reorder.LevelDecision.decV) :=
  decTab_sound Person.ConvNest.tabL_ok Person.Conv.FastPath.Reorder.LevelDecision.decV_sound

/-- Use the nonoverlap rows for right-cell frame checks and retain the
existing decision rows for the other visit obligations. -/
theorem right_visit :
    cert.right.visitOk NoCompiler.ISA.RV64.Rel.Lowered.isa Person.Conv.FastPath.Right.OutputZoneRows.visitDec
      cert.out cert.len cert.lim = true := by
  native_decide

theorem right_visit_sound : DecSound Person.Conv.FastPath.Right.OutputZoneRows.visitDec :=
  Person.Conv.FastPath.Right.OutputZoneRows.visitDec_sound

open Person.Fast.PairCellRightSegment in
theorem right_frame_ok {v : State}
    (inv : spec.Inv mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 NR 0 v) :
    (spec.toSide mach NoCompiler.ISA.RV64.Rel.Lowered.isa Person.Fast.PairCellRightSegment.dec cRcF Drc w0 NR).Ok
      (cert.out.W (env0 w0)) (cert.len.W (env0 w0)).toNat (spec.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0) := by
  have visit : spec.visitOk NoCompiler.ISA.RV64.Rel.Lowered.isa
      Person.Conv.FastPath.Right.OutputZoneRows.visitDec cert.out cert.len cert.lim = true := by
    native_decide
  apply spec_ok_at (NoCompiler.ISA.RV64.Rel.Lowered.symU Person.RqContract.u) right_visit_sound
    (by native_decide) visit w0 NR inv
  intro k u n sf head rank run
  obtain ⟨v, m, hm, tail, steps, frame, model, next, done⟩ :=
    segment_of_frame w0 NR k head rank run
  exact ⟨v, m, hm, tail, steps, ⟨steps, frame, model⟩, next, done⟩

open Person.Fast.PairCellRightSegment in
/-- Carry the entry shift bytes through the candidate's visits. -/
def rightSide (v0 : State) : Reorder.Side State Byte :=
  let base := spec.toSide mach NoCompiler.ISA.RV64.Rel.Lowered.isa Person.Fast.PairCellRightSegment.dec cRcF Drc w0 NR
  { base with Inv := fun k v => base.Inv k v ∧
      (∀ i, i < (w0 30).toNat → ∀ j, j < 4 →
        v.mem (w0 12 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
          v0.mem (w0 12 + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j)) }

open Person.Fast.PairCellRightSegment in
theorem right_side_ok {v0 : State} (inv : spec.Inv mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 NR 0 v0) :
    (rightSide w0 NR v0).Ok
      (cert.out.W (env0 w0)) (cert.len.W (env0 w0)).toNat (spec.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0) := by
  have ok := right_frame_ok w0 NR inv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ok.count⟩
  · intro k u n sf hu hk run
    obtain ⟨v, m, hm, tail, steps, seg, next, done⟩ := ok.seg_step k u n sf hu.1 hk run
    refine ⟨v, m, hm, tail, steps, seg, ?_, done⟩
    intro rank
    exact ⟨next rank, fun i hi j hj => (shift_frame seg i hi j hj).trans (hu.2 i hi j hj)⟩
  · exact fun k u v hu => ok.writes k u v hu.1
  · exact fun k u hu => ok.nodup k u hu.1
  · exact fun k u hu => ok.length k u hu.1
  · exact fun i j u v hij hu hv => ok.inj i j u v hij hu.1 hv.1
  · exact fun k u hu => ok.inside k u hu.1
  · exact fun k u hu => ok.notZ k u hu.1

open Person.Fast.PairCellRightSegment in
theorem candidate_cell {v v' : State} {x : Word}
    (seg : spec.SegEnd mach NoCompiler.ISA.RV64.Rel.Lowered.isa Person.Fast.PairCellRightSegment.dec cRcF Drc w0 v v')
    (member : x ∈ spec.addrs mach v) :
    ∃ r : CheckedCell spec cRcF Person.Fast.PairCellRightSegment.dec values w0 v v' x,
      r.env.w (fb 0) = accR (r.env.w 42).toNat
        (fW v.mem (w0 16) (w0 31).toNat (2 * (r.env.w 39).toNat))
        (fW v.mem (w0 16) (w0 31).toNat (2 * (r.env.w 39).toNat + 1))
        (xIn v.mem (w0 14) (w0 31).toNat (r.env.w 40).toNat) := by
  obtain ⟨r⟩ := checked_cell Person.Fast.PairCellRightSegment.dec w0 dec_sound
    (by native_decide) values_checked seg member
  obtain ⟨e, he, path, jumps⟩ := r.jumps
  exact ⟨r, packed_at_state (dotEntry_checked he) r.regs r.start r.facts path jumps r.buffers⟩

open Person.Fast.PairCellRightSegment Person.Conv.FastPath.PairCell.Finish in
theorem candidate_written (T : Typed.TokEnv) {v0 v v' : State} {j : Nat} {x : Word}
    (r : CheckedCell spec cRcF Person.Fast.PairCellRightSegment.dec values w0 v v' x)
    (inv : (rightSide w0 NR v0).Inv j v)
    (valid : ∀ i, i < (w0 30).toNat →
      let shift := loadVal .lw v0.mem (w0 12 + BitVec.ofNat 64 (4 * i))
      (-31 : Int) ≤ shift.toInt ∧ shift.toInt ≤ 31)
    (lane : Fin 2) (atLane : spec.cells[lane.val]? = some r.addr) :
    (Person.Fast.finTU.W (pairFinishEnv r.env lane.val)).setWidth 8 = v'.mem x := by
  obtain ⟨hi, shiftEq⟩ := shift_operand_eq r.facts r.regs r.start inv.2 lane
  have range : (-31 : Int) ≤ (pairOperand r.env lane.val 12).toInt ∧
      (pairOperand r.env lane.val 12).toInt ≤ 31 := by
    rw [shiftEq]
    exact valid _ hi
  have eq := values_finish_shared T r.env lane r.contract range
  rw [← eq]
  have selected : r.value = values[lane.val]'(by exact lane.isLt) := by
    have member := r.cell
    change (r.addr, r.value) ∈ [(spec.cells[0], values[0]), (spec.cells[1], values[1])] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    have distinct : spec.cells[0]? ≠ spec.cells[1]? := by decide
    have bound := lane.isLt
    rcases (show lane.val = 0 ∨ lane.val = 1 by omega) with h | h
    · simp only [h] at atLane ⊢
      rcases member with ⟨_, hv⟩ | ⟨ha, _⟩
      · exact hv
      · exact False.elim (distinct (atLane.trans (congrArg some ha)))
    · simp only [h] at atLane ⊢
      rcases member with ⟨ha, _⟩ | ⟨_, hv⟩
      · exact False.elim (distinct ((congrArg some ha).symm.trans atLane.symm))
      · exact hv
  rw [← selected]
  exact r.written

open Person.Fast.PairCellRightSegment in
theorem hcell_candidate (T : Typed.TokEnv) (v0 : State)
    (valid : ∀ i, i < (w0 30).toNat →
      let shift := loadVal .lw v0.mem (w0 12 + BitVec.ofNat 64 (4 * i))
      (-31 : Int) ≤ shift.toInt ∧ shift.toInt ≤ 31) :
    let L := cert.left.toSide mach NoCompiler.ISA.RV64.Rel.Lowered.isa Person.Fast.PairCellLeft.checkedSegmentDec cLc Drc w0 NL
    let R := rightSide w0 NR v0
    ∀ i j u u' v v' x, L.Inv i u → R.Inv j v → L.Seg i u u' → R.Seg j v v' →
      x ∈ L.addrs u → x ∈ R.addrs v →
      (∀ y, ¬ (y - cert.out.W (env0 w0)).toNat < (cert.len.W (env0 w0)).toNat →
        ¬ cert.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 y → u.mem y = v.mem y) →
      u.mem x = v.mem x → u'.mem x = v'.mem x := by
  intro L R i j u u' v v' x _ invR segL segR atL atR agree _
  obtain ⟨l⟩ := left_checked_cell w0 segL.2.2 atL
  obtain ⟨r, packed⟩ := candidate_cell w0 segR.2.2 atR
  obtain ⟨e, addr, channel, pixel, pixelBound, pairBound⟩ :=
    matched_coordinates (raw := true) Person.Fast.PairCellLeft.checkedSegmentDec w0 l r
  have input := (dot_inputs_agree Person.Fast.PairCellLeft.checkedSegmentDec w0 l agree
    pixelBound pairBound).1
  have filter b (hb : b ≤ 1) :=
    (dot_inputs_agree Person.Fast.PairCellLeft.checkedSegmentDec w0 l agree pixelBound
      (by omega : 2 * (r.env.w 39).toNat + b < (l.env.w 30).toNat)).2
  have hDepth := fact_of r.facts (show Tm.br .beq (.var 31) (.rop .mul (.lit 8) (.var 42)) ∈
      spec.C.facts by native_decide)
  have hBound := fact_of r.facts (show Tm.bnot (.br .bltu (.lit 32) (.var 42)) ∈
      spec.C.facts by native_decide)
  simp only [Tm.B_br, Tm.W_rop, Tm.W_lit, Tm.W_var, evalR, evalBr, beq_iff_eq] at hDepth
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_lit, Tm.W_var, evalBr, BitVec.ult,
    Bool.not_eq_true'] at hBound
  have depth : (l.env.w 31).toNat = 8 * (r.env.w 42).toNat := by
    rw [l.regs 31 (by decide), ← r.regs 31 (by decide), hDepth, BitVec.toNat_mul]
    change (8 * (r.env.w 42).toNat) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by have h : ¬ 32 < (r.env.w 42).toNat := of_decide_eq_false hBound; omega)
  have laneEq := lane_of_packed (raw := true) w0 l r e channel pixel input filter depth
    (by rw [l.regs 31 (by decide)]; exact packed)
  exact cell_of_lane_with (raw := true) w0 l r e
    (candidate_written w0 NR T r invR valid e addr) channel
    (requant_words_agree Person.Fast.PairCellLeft.checkedSegmentDec w0 l agree) laneEq

open Person.Fast.PairCellRightSegment in
/-- Compose both checked sides using the shift range at the candidate's first cut. -/
theorem nest_of_hcell (T : Typed.TokEnv) {u0 v0 sfL sfR : State}
    (hNL : 0 < NL) (hNR : 0 < NR)
    (invL : originalCert.left.Inv mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 NL 0 u0)
    (invR : spec.Inv mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 NR 0 v0)
    (valid : ∀ i, i < (w0 30).toNat →
      let shift := loadVal .lw v0.mem (w0 12 + BitVec.ofNat 64 (4 * i))
      (-31 : Int) ≤ shift.toInt ∧ shift.toInt ≤ 31)
    (agree : ∀ x, ¬ originalCert.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → u0.mem x = v0.mem x)
    (runL : Core.Run (stepOf cLc) (inDom Drc) u0 sfL)
    (runR : Core.Run (stepOf cRcF) (inDom Drc) v0 sfR) :
    ∃ uE vE, Core.Steps (stepOf cLc) (inDom Drc) u0 uE ∧
      Core.Steps (stepOf cRcF) (inDom Drc) v0 vE ∧
      Core.Run (stepOf cLc) (inDom Drc) uE sfL ∧ Core.Run (stepOf cRcF) (inDom Drc) vE sfR ∧
      originalCert.left.Exit mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 uE ∧ originalCert.right.Exit mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 vE ∧
      (∀ x, ¬ originalCert.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → uE.mem x = vE.mem x) ∧
      (∀ x, ¬ Person.Conv.FastPath.Summary.InOut originalCert w0 x →
        ¬ originalCert.left.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → uE.mem x = u0.mem x) ∧
      (∀ x, ¬ Person.Conv.FastPath.Summary.InOut originalCert w0 x →
        ¬ spec.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → vE.mem x = v0.mem x) := by
  obtain ⟨_, runL⟩ := runL.toN
  obtain ⟨_, runR⟩ := runR.toN
  have callsL : CallsOk mach NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (cert.left.cfg NoCompiler.ISA.RV64.Rel.Lowered.isa cLc Drc) := by
    intro C hc
    change C ∈ [Person.RqContract.callL] at hc
    cases List.mem_singleton.mp hc
    exact Person.Conv.FinalImage.callL
  have okL := spec_ok2 (NoCompiler.ISA.RV64.Rel.Lowered.symU Person.RqContract.u)
    Person.Fast.PairCellLeft.checkedSegmentDec_sound left_visit_sound
    Person.Fast.PairCellLeft.check callsL left_visit w0 NL invL
  have okR := right_side_ok w0 NR invR
  have zone : spec.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 = cert.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 := by rfl
  rw [zone] at okR
  obtain ⟨uE, vE, exitL, exitR, stepsL, stepsR, same, ⟨_, _, tailL⟩, ⟨_, _, tailR⟩,
    liftL, liftR⟩ :=
    reorder_sound (cert.left.toSide mach NoCompiler.ISA.RV64.Rel.Lowered.isa Person.Fast.PairCellLeft.checkedSegmentDec cLc Drc w0 NL)
      (rightSide w0 NR v0) okL okR hNL hNR
      invL ⟨invR, fun _ _ _ _ => rfl⟩ runL runR agree (hcell_candidate w0 NL NR T v0 valid)
  refine ⟨uE, vE, stepsL, stepsR, Core.Run.ofN tailL, Core.Run.ofN tailR, exitL, exitR, same, ?_, ?_⟩
  · refine liftL (fun a b => ∀ x, ¬ Person.Conv.FastPath.Summary.InOut cert w0 x →
        ¬ cert.left.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → b.mem x = a.mem x)
      (fun _ _ _ _ => rfl) (fun _ _ _ hab hbc x hx hw => (hbc x hx hw).trans (hab x hx hw)) ?_
    intro k u u' inv seg x hx hw
    exact seg.2.1 x (fun member => hx (okL.inside k u inv x member)) hw
  · refine liftR (fun a b => ∀ x, ¬ Person.Conv.FastPath.Summary.InOut cert w0 x →
        ¬ spec.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → b.mem x = a.mem x)
      (fun _ _ _ _ => rfl) (fun _ _ _ hab hbc x hx hw => (hbc x hx hw).trans (hab x hx hw)) ?_
    intro k u u' inv seg x hx hw
    exact seg.2.1 x (fun member => hx (okR.inside k u inv x member)) hw

end Person.Conv.FastPath.Reorder.PairCell
