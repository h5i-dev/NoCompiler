import Person.Nest.HeadW
import Person.Nest.HvalLFacts
import Person.Nest.CoreL
import Person.Nest.FalCell
import Person.Nest.PinLDef
import NoCompiler.Rel.Reorder.Value

/-! **hvalL**: at each visit, L writes its cell's closed form `FAL finL D8L`, given the loop's check,
its value check (`vL` at every end), the sum jump's check (`pinsL`) and the head memory's shape. -/
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.ConvReorder Person.ConvCmp


theorem dL_sound : DecSound dL :=
  Person.NestDec.decS_sound (decAug_sound tabL_ok (decWx_sound decFast_sound))
    (decAug_sound tabL_ok (decWx_sound Person.LevelDec.decV_sound))

theorem read8_byte (m : Word → Byte) (x : Word) : (read8 m x).setWidth 8 = m x := by
  show (BitVec.ofNat 64 ((m x).toNat + 256 * 0)).setWidth 8 = m x
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (m x).isLt]

theorem cell_word (O b y x oc H W OD : Word) (hb : b = 0) :
    O + ((b * H + y) * W + x) * OD + oc =
      O + BitVec.ofNat 64 ((y.toNat * W.toNat + x.toNat) * OD.toNat + oc.toNat) := by
  subst hb
  simp [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.add_assoc]

theorem hvalL_of {dc : Path → Tm → Option Bool} (hdc : DecSound dc)
    (hck : SL.check Lowered.isa dc Person.ConvCodes.cLc Person.ConvHotGen.Elf.Drc = true)
    (hv : SL.valOk Lowered.isa dc [vL] Person.ConvCodes.cLc Person.ConvHotGen.Elf.Drc = true)
    (hp : pinsWith dc = true) (hst : stackSt 2384 SL.start.mem = some 1)
    (hz : SL.wz = 0 ∧ SL.wzh ≤ 2384) (hcl1 : SL.cells.length = 1)
    (hout : ∀ w0, RC.out.W (env0 w0) = w0 29)
    (hlen : ∀ w0, RC.len.W (env0 w0) = w0 3 * w0 4 * w0 30) :
    ∀ w0 N u0 k u u', BCI.R.left.Inv (M := Lowered.mach) Lowered.isa w0 N 0 u0 →
      BCI.R.left.Inv (M := Lowered.mach) Lowered.isa w0 N k u →
      (SL.toSide Lowered.mach Lowered.isa dc Person.ConvCodes.cLc Person.ConvHotGen.Elf.Drc w0 N).Seg k u u' →
      (∀ y, ¬ (y - RC.out.W (env0 w0)).toNat < (RC.len.W (env0 w0)).toNat →
        ¬ BCI.R.left.WZ Lowered.isa w0 y → u.mem y = u0.mem y) →
      ∀ x ∈ BCI.R.left.addrs Lowered.mach u, u'.mem x = Person.ConvPlug.FAL finL D8L w0 u0.mem x := by
  intro w0 N u0 k u u' _ _ hseg hm0 x hx
  obtain ⟨-, -, hse⟩ := hseg
  obtain ⟨a, hcl⟩ := List.length_eq_one_iff.1 hcl1
  have hxa : x = a.eval (Lowered.mach.reg u) (Lowered.mach.mem u) fun _ => 0 := by
    have : BCI.R.left.addrs Lowered.mach u = SL.addrs Lowered.mach u := rfl
    rw [this] at hx
    unfold Spec.addrs at hx; rw [hcl] at hx
    simpa using hx
  obtain ⟨ρ, hw, -, hrep, hF, ⟨e, he, hP, hJ⟩, -, hread⟩ :=
    Spec.val_sound (M := Lowered.mach) hdc hck hv hse (a := a) (v := vL) (by rw [hcl]; simp)
  have W := headW hF
  -- the jump
  have hpe := List.all_eq_true.1 hp e he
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
    have hpin := J.pinOk_w hdc hpo hP
    have hspN := BitVec.lt_def.1 W.sp
    simp only [BitVec.toNat_ofNat] at hspN
    have hOW := NestArith.nowrap W.O1
    have hOsp := BitVec.le_def.1 W.Osp
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hOW] at hOsp
    have hmJ : ∀ x : Word, x.toNat < (ρ.w 2).toNat → (J.bEnv oA ρ).m 1 x = ρ.m 1 x :=
      fun x hx => J.memOk_m hmo hx (by omega)
    have hm : ∀ x : Word, x.toNat < (ρ.w 29).toNat → ρ.m 1 x = u0.mem x := by
      intro y hy
      have e1 : Lowered.mach.mem u = SL.start.mem.M ρ := hrep.2.2.2.2.1
      rw [← stackSt_M (by omega) (by omega) hst, ← e1]
      apply hm0
      · rw [hout, hlen, ← hw 29 (by omega), ← hw 3 (by omega), ← hw 4 (by omega), ← hw 30 (by omega)]
        exact (Person.NestVal.Person.NestVal.outside y (ρ.w 29) (ρ.w 2) _ 2384 hy (by omega) (by omega)).1
      · unfold Spec.WZ zoneR Shared.Region.mem
        have : BCI.R.left.wz = 0 ∧ BCI.R.left.wzh ≤ 2384 := hz
        rw [this.1, show w0 Lowered.isa.sp = ρ.w 2 from (hw 2 (by omega)).symm]
        simp only [BitVec.sub_zero, Nat.zero_add]
        have := (Person.NestVal.Person.NestVal.outside y (ρ.w 29) (ρ.w 2) _ 2384 hy (by omega) (by omega)).2
        omega
    have core := valL_core (w0 := w0) (m := u0.mem) hw hFr hg hN hk ha' hw32 hpin hmJ hm W.y W.x W.oc W.H W.W
      W.OD W.D (by have := BitVec.le_def.1 W.D8; simp at this; omega) (by omega) W.IN1 W.IN2 W.FL1 W.FL2
      W.MU1 W.MU2 W.SH1 W.SH2 W.BI1 W.BI2
    -- the cell's address
    have hcell : x = ρ.w 29 + BitVec.ofNat 64 (((ρ.w 33).toNat * (ρ.w 4).toNat + (ρ.w 34).toNat) *
        (ρ.w 30).toNat + (ρ.w 35).toNat) := by
      rw [hxa]
      have hcl' := (check_parts hck).1 a (by rw [hcl]; simp)
      rw [← cell_cv (cv := fun v => (Tm.var v).W ρ) a hcl', ← regs_of_rep hrep _ a hcl',
        ← sT_W Person.LevelDec.decV_sound hF]
      have : csL = [SL.sT Person.LevelDec.decV a] := by unfold csL; rw [hcl]; rfl
      rw [csL_eq] at this
      rw [← (List.cons.inj this).1]
      simp only [Tm.W_rop, Tm.W_var, evalR]
      rw [cell_word _ _ _ _ _ _ _ _ W.b0]
    have hr2 : Lowered.mach.mem u' x = (vL.W ρ).setWidth 8 := by rw [hxa, ← hread, read8_byte]
    show Lowered.mach.mem u' x = _
    rw [hr2, core, hcell]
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
    rw [hw 29 (by omega), hw 30 (by omega), Person.ConvNest.FAL_cell finL D8L w0 u0.mem (hout w0)
      (by rw [← hw 30 (by omega)]; exact hoc') (by rw [← hw 30 (by omega)]; omega), hD8,
      hw 16 (by omega), hw 14 (by omega), hw 31 (by omega)]

end Person.ConvNest
