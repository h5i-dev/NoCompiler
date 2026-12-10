import Person.Fast.SumLData
import Person.Nest.HeadW
import Person.Nest.HvalLFacts
import Person.Nest.FalCell
import NoCompiler.Rel.Reorder.Summary

/-! # sumL: the original's summary over requant's contract

`Reorder.sum_of_checked_values` at L's checked spec on the machine whose `uf` is requant's contract
`uq`: the checks are `SumLData`'s; the `formula` (each visit writes its cell's closed form
`FAL finU D8L`) is `ConvNest.hvalL_of`'s argument with the finish over the contract (`valLU_core`). -/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Person.Fast.L
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.ConvReorder Person.ConvCmp
open Person.ConvNest

abbrev MU := Lowered.machU Person.Fast.uq

theorem eC : certSpec.C = SL.C := by decide +kernel
theorem eStart : certSpec.start = SL.start := by decide +kernel
theorem eCells : certSpec.cells = SL.cells := by decide +kernel
theorem eWz : certSpec.wz = SL.wz ∧ certSpec.wzh = SL.wzh := by decide +kernel
theorem eOut : Person.ConvCert.replayCert.R.out = RC.out := by decide +kernel
theorem eLen : Person.ConvCert.replayCert.R.len = RC.len := by decide +kernel

theorem formulaL : ∀ w0 N u k a ρ addr v, certSpec.Inv MU Lowered.isa w0 N 0 u →
    certSpec.Inv MU Lowered.isa w0 N k a →
    (∀ x, ¬ (x - Person.ConvCert.replayCert.R.out.W (env0 w0)).toNat <
        (Person.ConvCert.replayCert.R.len.W (env0 w0)).toNat →
      ¬ certSpec.WZ Lowered.isa w0 x → MU.mem a x = MU.mem u x) →
    (addr, v) ∈ certSpec.cells.zip replayValues →
    (∀ i, i < 32 → ρ.w i = w0 i) → ρ.u = MU.uf → Rep MU Lowered.isa.ra ρ certSpec.start a →
    (factsPath certSpec.C.facts).Holds ρ →
    (∃ e ∈ certSpec.endsJ Lowered.isa dX replayCode Person.ConvHot.Drc, e.2.1.Holds ρ ∧
      ∀ j ∈ e.2.2, j.1.Fact j.2.1 j.2.2 ρ) →
    (∀ B ∈ certSpec.bufs, B.Holds certSpec.C.mem ρ) →
    (v.W ρ).setWidth 8 = Person.ConvPlug.FAL Person.Fast.finU D8L w0 (MU.mem u)
      (addr.eval (MU.reg a) (MU.mem a) fun _ => 0) := by
  intro w0 N u0 k u ρ a v _ _ hm0 hz hw hu hrep hF hpath _
  rw [eOut, eLen] at hm0
  rw [eStart] at hrep
  rw [eC] at hF
  obtain ⟨e, he, hP, hJ⟩ := hpath
  have hcl : SL.cells = [a] ∧ v = Person.Fast.vLU := by
    have h := hz
    rw [eCells, values_eq] at h
    obtain ⟨a', ha'⟩ := List.length_eq_one_iff.1 hclL
    rw [ha'] at h ⊢
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  obtain ⟨hcl, rfl⟩ := hcl
  have W := headW hF
  -- the jump
  have hpe := List.all_eq_true.1 pinsC_ok e he
  simp only [Bool.and_eq_true, beq_iff_eq] at hpe
  obtain ⟨hlen1, hrs'⟩ := hpe
  have hrs := List.all_eq_true.1 hrs'
  obtain ⟨r, hr⟩ : ∃ r, e.2.2 = [r] := List.length_eq_one_iff.1 hlen1
  have hrm : r ∈ e.2.2 := by rw [hr]; simp
  have hrc := hrs r hrm
  have hFr := hJ r hrm
  obtain ⟨j, d, oA⟩ := r
  cases j with
  | map _ => simp at hrc
  | sum J =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hrc
    obtain ⟨⟨⟨⟨⟨⟨⟨hpo, hmo⟩, hd⟩, hg⟩, hN⟩, hk⟩, ha'⟩, hw32⟩ := hrc
    subst hd
    have hpin := J.pinOk_w dX_sound hpo hP
    have hspN := BitVec.lt_def.1 W.sp
    simp only [BitVec.toNat_ofNat] at hspN
    have hOW := NestArith.nowrap W.O1
    have hOsp := BitVec.le_def.1 W.Osp
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hOW] at hOsp
    have hmJ : ∀ x : Word, x.toNat < (ρ.w 2).toNat → (J.bEnv oA ρ).m 1 x = ρ.m 1 x :=
      fun x hx => J.memOk_m hmo hx (by omega)
    have hm : ∀ x : Word, x.toNat < (ρ.w 29).toNat → ρ.m 1 x = MU.mem u0 x := by
      intro y hy
      have e1 : MU.mem u = SL.start.mem.M ρ := hrep.2.2.2.2.1
      rw [← stackSt_M (by omega) (by omega) hstL, ← e1]
      apply hm0
      · rw [houtL, hlenL, ← hw 29 (by omega), ← hw 3 (by omega), ← hw 4 (by omega), ← hw 30 (by omega)]
        exact (Person.NestVal.Person.NestVal.outside y (ρ.w 29) (ρ.w 2) _ 2384 hy (by omega) (by omega)).1
      · unfold Spec.WZ zoneR Shared.Region.mem
        have : certSpec.wz = 0 ∧ certSpec.wzh ≤ 2384 := by rw [eWz.1, eWz.2]; exact hzL
        rw [this.1, show w0 Lowered.isa.sp = ρ.w 2 from (hw 2 (by omega)).symm]
        simp only [BitVec.sub_zero, Nat.zero_add]
        have := (Person.NestVal.Person.NestVal.outside y (ρ.w 29) (ρ.w 2) _ 2384 hy (by omega) (by omega)).2
        omega
    have core := Person.Fast.valLU_core (w0 := w0) (m := MU.mem u0) hu hw hFr hg hN hk ha' hw32 hpin hmJ hm
      W.y W.x W.oc W.H W.W W.OD W.D (by have := BitVec.le_def.1 W.D8; simp at this; omega) (by omega)
      W.IN1 W.IN2 W.FL1 W.FL2 W.MU1 W.MU2 W.SH1 W.SH2 W.BI1 W.BI2
    -- the cell's address
    have hcell : a.eval (MU.reg u) (MU.mem u) (fun _ => 0) = ρ.w 29 + BitVec.ofNat 64
        (((ρ.w 33).toNat * (ρ.w 4).toNat + (ρ.w 34).toNat) * (ρ.w 30).toNat + (ρ.w 35).toNat) := by
      have hck' := checkC
      have hcl' := (check_parts hck').1 a (by rw [eCells, hcl]; simp)
      rw [cell_cv (cv := fun v => (Tm.var v).W ρ) a hcl', ← regs_of_rep hrep _ a hcl',
        ← sT_W Person.LevelDec.decV_sound hF]
      have : csL = [SL.sT Person.LevelDec.decV a] := by unfold csL; rw [hcl]; rfl
      rw [csL_eq] at this
      rw [← (List.cons.inj this).1]
      simp only [Tm.W_rop, Tm.W_var, evalR]
      rw [cell_word _ _ _ _ _ _ _ _ W.b0]
    rw [core, hcell]
    have hD8 : 8 * D8L w0 = (ρ.w 31).toNat := by
      have h7 := W.D7
      unfold D8L; rw [← hw 31 (by omega)]
      have : (ρ.w 31).toNat % 8 = 0 := by
        have := congrArg BitVec.toNat h7
        rw [BitVec.toNat_and, show (7#64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
        simpa using this
      omega
    have hoc' := BitVec.lt_def.1 W.oc
    have hy' := BitVec.lt_def.1 W.y; have hx' := BitVec.lt_def.1 W.x
    have hH' := BitVec.le_def.1 W.H; have hW' := BitVec.le_def.1 W.W; have hOD' := BitVec.le_def.1 W.OD
    simp only [BitVec.toNat_ofNat] at hH' hW' hOD'
    have hsz := NestArith.rm_nat hy' hx' hoc'
    have hb := NestArith.hwod (H := (ρ.w 3).toNat) (W := (ρ.w 4).toNat) (OD := (ρ.w 30).toNat) (by omega) (by omega) (by omega)
    rw [hw 29 (by omega), hw 30 (by omega), Person.ConvNest.FAL_cell Person.Fast.finU D8L w0 (MU.mem u0) (houtL w0)
      (by rw [← hw 30 (by omega)]; exact hoc') (by rw [← hw 30 (by omega)]; omega), hD8,
      hw 16 (by omega), hw 14 (by omega), hw 31 (by omega)]

/-- **sumL**: L's summary over requant's contract. -/
theorem sumL : SideSum MU Lowered.isa certSpec replayCode Person.ConvHot.Drc
    Person.ConvCert.replayCert.R.out Person.ConvCert.replayCert.R.len
    (Person.ConvPlug.FAL Person.Fast.finU D8L) :=
  sum_of_checked_values (Lowered.symU Person.Fast.uq) dX_sound dX_sound checkC callsC visitC valuesC _ formulaL

end Person.Fast.L
