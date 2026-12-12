import NoCompiler.Rel.Reorder.BlockExit

/-!
# A reorder block, sound

`Block.sound`: from a general checker cut whose sides pass the block's start check, both runs
reach the nests' exits (strictly shorter), where the block's exit cut holds under a valuation that
keeps the entry registers, the uninterpreted functions and every memory name but the block's.
-/

namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Machine

section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool)

/-- A side's prelude, checked. -/
def Spec.preOkB (S : Spec) (z zh : Nat) (c : Img) (D : DomT) : Option Spec → Bool
  | none => true
  | some P => (S.asPre P).check I dec c D && S.headC0.wf && S.C.pcLo == some S.h &&
      S.rank.regsOk true && S.N.regsOk true &&
      decide (P.wz ≤ z ∧ P.wzh ≤ zh ∧ z + zh < 2 ^ 64 ∧ P.wz ≤ S.wz ∧ P.wzh ≤ S.wzh ∧
        S.wz + S.wzh < 2 ^ 64)

/-- No side of the block applies callee contracts: the block rule has none to assume. -/
def Block.noCalls (B : Block) : Bool :=
  B.R.left.ccs.isEmpty && B.R.right.ccs.isEmpty &&
    (B.preL.all fun P => P.ccs.isEmpty) && (B.preR.all fun P => P.ccs.isEmpty)

/-- Everything the block checks besides the start at its cut. -/
def Block.ok (B : Block) (cL : Img) (DL : DomT) (cR : Img) (DR : DomT) : Bool :=
  B.noCalls && B.R.check I dec cL DL cR DR &&
    B.R.left.preOkB I dec B.R.left.zone B.R.left.zoneHi cL DL B.preL &&
    B.R.right.preOkB I dec B.R.left.zone B.R.left.zoneHi cR DR B.preR &&
    match B.R.left.exitC, B.R.right.exitC with
    | some EL, some ER => B.exitOk I.ra I.sp EL ER
    | _, _ => false

end

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}

theorem preOkB_sound {S : Spec} {z zh : Nat} {c : Img} {D : DomT} {pre : Option Spec}
    (h : S.preOkB I dec z zh c D pre = true) : S.PreOk I dec z zh c D (pre.map S.asPre) := by
  cases pre with
  | none => trivial
  | some P =>
    simp only [Spec.preOkB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hck, hwf⟩, hpc⟩, hrk⟩, hNk⟩, h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨hck, rfl, rfl, rfl, hwf, hpc, hrk, hNk, h1, h2, h3, h4, h5, h6⟩

theorem Block.noCalls_sound {B : Block} (h : B.noCalls = true) {cL : Img} {DL : DomT} {cR : Img}
    {DR : DomT} :
    (Gen.CallsOk M I.ra (B.R.left.cfg I cL DL) ∧ Gen.CallsOk M I.ra (B.R.right.cfg I cR DR)) ∧
    (∀ P, B.preL.map B.R.left.asPre = some P → Gen.CallsOk M I.ra (P.cfg I cL DL)) ∧
    (∀ P, B.preR.map B.R.right.asPre = some P → Gen.CallsOk M I.ra (P.cfg I cR DR)) := by
  simp only [Block.noCalls, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨hl, hr⟩, hpl⟩, hpr⟩ := h
  refine ⟨⟨Gen.callsOk_nil hl, Gen.callsOk_nil hr⟩, fun P hP => ?_, fun P hP => ?_⟩
  · obtain ⟨P0, h0, rfl⟩ := Option.map_eq_some_iff.1 hP
    have h' : P0.ccs = [] := by rw [h0] at hpl; simpa using hpl
    exact Gen.callsOk_nil h'
  · obtain ⟨P0, h0, rfl⟩ := Option.map_eq_some_iff.1 hP
    have h' : P0.ccs = [] := by rw [h0] at hpr; simpa using hpr
    exact Gen.callsOk_nil h'

/-- A kept word at the start, its bytes outside the side's write zone and the out region: the
    exit memory holds it too. -/
theorem keep_exit {mu mE : Mem} {a v : Word} (hv : readLE mu a 8 = v.toNat)
    (hfr : ∀ x, (x - a).toNat < 8 → mE x = mu x) : writeLE mE a v.toNat 8 = mE := by
  have hr : readLE mE a 8 = v.toNat := by
    rw [← hv]
    exact Machine.readLE_congr fun i hi => hfr _ (by
      rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi)
  funext x
  by_cases hx : (x - a).toNat < 8
  · rw [← hr]; exact Rel.writeLE_readLE mE mE 8 a x (by omega) hx
  · exact writeLE_other _ _ _ _ _ (by omega)

/-- **A reorder block, sound.** -/
theorem Block.sound (hI : Sym M I) (hdec : DecSound dec) {B : Block} {cL cR : Img} {DL DR : DomT}
    (hok : B.ok I dec cL DL cR DR = true) (hlk : B.R.LinksOk I)
    {σL σR : Rel.Side} {P : Path} (hent : B.entryOk I dec σL σR P = true)
    {ρ : Env} {uL uR sfL sfR : M.S} {nL nR : Nat}
    (hL : Rep M I.ra ρ σL uL) (hR : Rep M I.ra ρ σR uR) (hP : P.Holds ρ)
    (hret : M.retOk (ρ.w I.ra)) (huf : ρ.u = M.uf)
    (runL : Core.Run.N (M.step cL) (M.inD DL) nL uL sfL)
    (runR : Core.Run.N (M.step cR) (M.inD DR) nR uR sfR) :
    ∃ EL ER, B.R.left.exitC = some EL ∧ B.R.right.exitC = some ER ∧
      ∃ uE vE ρ5 mL mR, mL < nL ∧ mR < nR ∧
        Core.Run.N (M.step cL) (M.inD DL) mL uE sfL ∧ Core.Run.N (M.step cR) (M.inD DR) mR vE sfR ∧
        Core.Steps (M.step cL) (M.inD DL) uL uE ∧ Core.Steps (M.step cR) (M.inD DR) uR vE ∧
        CutHolds (M := M) I.ra (B.exitCut I.ra I.sp EL ER) ρ5 (ρ5.w I.ra) uE vE ∧
        (∀ i, i < 32 → ρ5.w i = ρ.w i) ∧ ρ5.u = ρ.u ∧
        (∀ j, j ≠ B.mX → j ≠ (B.entryC I.ra).mem → ρ5.m j = ρ.m j) := by
  unfold Block.ok at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hnc, hrc⟩, hpL⟩, hpR⟩, hx⟩ := hok
  obtain ⟨hc0, hpc0⟩ := Block.noCalls_sound (M := M) (I := I) hnc (cL := cL) (DL := DL) (cR := cR) (DR := DR)
  split at hx
  · rename_i EL ER hEL hER
    have hent' := hent
    unfold Block.entryOk at hent'
    simp only [Bool.and_eq_true, List.all_eq_true] at hent'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, hbp⟩, hop⟩, hlp⟩, hkL⟩, hkR⟩, -⟩ := hent'
    obtain ⟨ρ4, h32, hu4, hm4, sL, sR, h0, hmL, hmR, hfs⟩ :=
      Block.entry_sound hI hdec hent hL hR hP hret huf
    let w0 := blockW I.ra B.bind ρ4
    obtain ⟨uE, vE, hXL, hXR, stL, stR, hrel, ⟨mL, hmL', rL⟩, ⟨mR, hmR', rR⟩, frL, frR⟩ :=
      ReorderCert.soundPre hI hdec hrc hlk hc0 hpc0.1 hpc0.2 (preOkB_sound hpL) (preOkB_sound hpR) w0 sL sR runL runR h0
    have huf4 : ρ4.u = M.uf := hu4.trans huf
    -- the kept words
    have hw0 : ∀ i, i < 32 → (ρ4.cutUsing (renθ I.ra B.bind [] 0) fun _ => none).w i =
        (env0 w0).w i := fun i hi => renθ_w ρ4 hi
    have outW : ∀ t, Tm.pure 32 t = true → (rn (renθ I.ra B.bind [] 0) t).W ρ4 = t.W (env0 w0) :=
      fun t ht => by unfold Tm.W; rw [rn_eval renθ_isWT]; exact congrArg V.W (pure_eval hw0 t ht)
    have hspT : (B.spT I.ra I.sp).W ρ4 = w0 I.sp := by
      have hne : I.sp ≠ I.ra := by
        have := hx; unfold Block.exitOk at this
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
        exact fun e => this.1.1.1.1.1.2 e.symm
      unfold Block.spT
      simp only [renθ, hI.sp_lt, if_true, hne, if_false, Option.getD_some]
      show _ = blockW I.ra B.bind ρ4 I.sp
      unfold blockW; rw [if_neg hne]
    have kfacts : ∀ f ∈ B.keepFacts I.ra (B.R.left.startCut B.preL) (B.R.right.startCut B.preR),
        f.B ρ4 = true := fun f hf => hfs f (List.mem_append_right _ hf)
    have outside : ∀ k ∈ B.keepL ++ B.keepR, ∀ x, (x - k.1.W ρ4).toNat < 8 →
        ¬ (x - B.R.out.W (env0 w0)).toNat < (B.R.len.W (env0 w0)).toNat := by
      intro k hk x hx'
      have f1 := kfacts (NLemma.leT (rn (renθ I.ra B.bind [] 0) B.R.len)
        (.rop .sub k.1 (rn (renθ I.ra B.bind [] 0) B.R.out)))
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, hk, List.mem_cons_self ..⟩))
      have f2 := kfacts (NLemma.leT (.lit 8) (.rop .sub (rn (renθ I.ra B.bind [] 0) B.R.out) k.1))
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨k, hk,
          List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩))
      rw [NLemma.leT_B, decide_eq_true_eq] at f1 f2
      have e1 : (Tm.rop .sub k.1 (rn (renθ I.ra B.bind [] 0) B.R.out)).W ρ4 =
          k.1.W ρ4 - B.R.out.W (env0 w0) := by
        show k.1.W ρ4 - (rn (renθ I.ra B.bind [] 0) B.R.out).W ρ4 = _; rw [outW _ hop]
      have e2 : (Tm.rop .sub (rn (renθ I.ra B.bind [] 0) B.R.out) k.1).W ρ4 =
          B.R.out.W (env0 w0) - k.1.W ρ4 := by
        show (rn (renθ I.ra B.bind [] 0) B.R.out).W ρ4 - k.1.W ρ4 = _; rw [outW _ hop]
      rw [e1, outW _ hlp] at f1
      rw [e2] at f2
      have e8 : (Tm.lit 8).W ρ4 = 8 := rfl
      rw [e8] at f2
      generalize k.1.W ρ4 = a at *
      generalize B.R.out.W (env0 w0) = o at *
      generalize (B.R.len.W (env0 w0)).toNat = l at *
      simp at f2
      bv_omega
    have hval : ∀ (k : Tm × Tm) (m : Tm) (u : M.S), M.mem u = m.M ρ4 →
        (eqT (.ld (ldOfWidth 8) m k.1) k.2).B ρ4 = true →
        readLE (M.mem u) (k.1.W ρ4) 8 = (k.2.W ρ4).toNat := by
      intro k m u hm hf
      rw [eqT_B, beq_iff_eq] at hf
      have : (Tm.ld (ldOfWidth 8) m k.1).W ρ4 = BitVec.ofNat 64 (readLE (M.mem u) (k.1.W ρ4) 8) := by
        rw [hm]; rfl
      rw [this] at hf
      rw [← hf, BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (readLE_lt _ _ 8)).symm
    have hkL' : ∀ k ∈ B.keepL, writeLE (M.mem uE) (k.1.W ρ4) (k.2.W ρ4).toNat 8 = M.mem uE := by
      intro k hk
      have hf := kfacts _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨k, hk, rfl⟩)))
      refine keep_exit (hval k _ uL hmL hf) fun x hx' => frL x
        (outside k (List.mem_append_left _ hk) x hx') fun hz => ?_
      have ho := hkL k hk
      have := outZoneT_sound ho.2 ρ4 hx'
      rw [hspT] at this; exact this hz
    have hkR' : ∀ k ∈ B.keepR, writeLE (M.mem vE) (k.1.W ρ4) (k.2.W ρ4).toNat 8 = M.mem vE := by
      intro k hk
      have hf := kfacts _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨k, hk, rfl⟩)))
      refine keep_exit (hval k _ uR hmR hf) fun x hx' => frR x
        (outside k (List.mem_append_right _ hk) x hx') fun hz => ?_
      have ho := hkR k hk
      have := outZoneT_sound ho.2 ρ4 hx'
      rw [hspT] at this; exact this hz
    have hkp : ∀ k ∈ B.keepL ++ B.keepR, Tm.pure 32 k.1 = true ∧ Tm.pure 32 k.2 = true := by
      intro k hk
      rcases List.mem_append.1 hk with hk | hk
      · exact (hkL k hk).1
      · exact (hkR k hk).1
    have exL := hXL.2.2 EL hEL
    have exR := hXR.2.2 ER hER
    obtain ⟨ρ5, hc5, h5w, h5u, h5m⟩ := exit_holds hI hx (fun b hb => hbp b hb) hkp
      huf4 (by obtain ⟨ρE, a, b, c, -⟩ := exL; exact ⟨ρE, a, b, c⟩)
      (by obtain ⟨ρE, a, b, c, -⟩ := exR; exact ⟨ρE, a, b, c⟩) hrel hkL' hkR'
    exact ⟨EL, ER, hEL, hER, uE, vE, ρ5, mL, mR, hmL', hmR', rL, rR, stL, stR, hc5,
      fun i hi => (h5w i hi).trans (h32 i hi), h5u.trans hu4,
      fun j h1 h2 => (h5m j h1).trans (hm4 j h2)⟩
  · cases hx

end

end NoCompiler.Rel.Reorder
