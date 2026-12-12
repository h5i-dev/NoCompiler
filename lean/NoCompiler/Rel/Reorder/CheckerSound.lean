import NoCompiler.Rel.Reorder.Checker

/-! Soundness of one reorder side's check (`Spec.check`): `go_sound`, `spec_seg`. -/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}
  {S : Spec}

theorem regs_of_rep {ρ : Env} {σ : Rel.Side} {u : M.S} (h : Rep M I.ra ρ σ u) (cvT : Nat → Tm)
    (e : AExp) {b : Bool} (he : e.regsOk b = true) :
    (e.toTm σ cvT).W ρ = e.eval (M.reg u) (M.mem u) (fun v => (cvT v).W ρ) := by
  rw [AExp.toTm_W, ← h.2.2.2.2.1]
  exact AExp.eval_congr e he (fun r hr => h.get hr) fun _ => rfl

/-- A cell's value does not depend on the cut variables. -/
theorem cell_cv {g : Nat → Word} {m : Word → Byte} {cv cv' : Nat → Word} (e : AExp)
    (he : e.regsOk false = true) : e.eval g m cv = e.eval g m cv' :=
  AExp.eval_congr e he (fun _ _ => rfl) (fun h => by cases h)

theorem sT_W (hdec : DecSound dec) {ρ : Env} (hP : (factsPath S.C.facts).Holds ρ) (e : AExp) :
    (S.sT dec e).W ρ = (e.toTm S.start .var).W ρ :=
  simpP_W hdec hP _

/-- The cut variables after re-establishing the cut at an end are the end-side terms' values. -/
theorem cutUsing_w (ρ : Env) (o : Rel.Side) (μ : Nat → Option Tm) (v : Nat) :
    (ρ.cutUsing (pin S.C [] o o) μ).w v = (S.cvE o v).W ρ := by
  simp only [Env.cutUsing, Spec.cvE]
  split <;> rename_i h <;> simp [h] <;> rfl

theorem cutHolds_agree {ra : Nat} {C : Cut} {ρ ρ' : Env} {raw : Word} {uL uR : M.S} {k : Nat}
    (h : CutHolds (M := M) ra C ρ raw uL uR) (hag : Agree k ρ ρ')
    (hrL : C.regsL.all (fun q => q.2.under k) = true)
    (hrR : C.regsR.all (fun q => q.2.under k) = true)
    (hmL : C.memL.under k = true) (hmR : C.memR.under k = true)
    (hf : C.facts.all (·.under k) = true) : CutHolds (M := M) ra C ρ' raw uL uR := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun q hq => ?_, fun q hq => ?_, ?_, ?_, fun f hf' => ?_⟩
  · rw [hag.W _ (List.all_eq_true.1 hrL q hq)]; exact h7 q hq
  · rw [hag.W _ (List.all_eq_true.1 hrR q hq)]; exact h8 q hq
  · rw [hag.M _ hmL]; exact h9
  · rw [hag.M _ hmR]; exact h10
  · rw [hag.B _ (List.all_eq_true.1 hf f hf')]; exact h11 f hf'

theorem findJ_h {p : Word} {J : Jmp} (h : S.findJ p = some J) : J.h = p := by
  unfold Spec.findJ at h
  split at h
  · rename_i J' hJ'
    cases h
    have := List.find?_some hJ'
    simp only [beq_iff_eq] at this
    exact this
  · obtain ⟨J', hJ', rfl⟩ := Option.map_eq_some_iff.1 h
    have := List.find?_some hJ'
    simp only [beq_iff_eq] at this
    exact this

/-- Stores that are `storeOk`, at a byte outside the zone and the cells: the memory below them. -/
theorem storeOk_M (hdec : DecSound dec) {z zh : Nat} {cells : List Tm} {P : Path} {ρ : Env}
    {t : Tm} (hs : (stores t).all (fun p => storeOk I dec z zh cells P p.1 p.2) = true)
    (hP : P.Holds ρ) {x : Word} (hz : ¬ (zoneR (ρ.w I.sp) z zh).mem x)
    (hc : ∀ c ∈ cells, c.W ρ ≠ x) : t.M ρ x = (Rel.base t).M ρ x := by
  rw [M_of_not_stores ρ x _ ?_]
  intro p hp
  have hok := List.all_eq_true.1 hs p hp
  refine Nat.le_of_not_lt fun hlt => ?_
  unfold storeOk at hok
  rcases Bool.or_eq_true_iff.1 hok with hzn | hall
  · exact hz (inZoneH_sound I ρ hzn hlt)
  · have hi := List.all_eq_true.1 hall _ (List.mem_range.2 hlt)
    obtain ⟨c, hcm, hd⟩ := List.any_eq_true.1 hi
    have hb := hdec ρ P _ true (by simpa using hd) hP
    rw [eqT_B] at hb
    have hcx : c.W ρ = x := by
      have e := (beq_iff_eq.1 hb).symm
      rw [e]
      show evalR .add (p.1.W ρ) (BitVec.ofNat 64 (x - p.1.W ρ).toNat) = x
      simp only [evalR, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    exact hc c hcm hcx

/-- **Writes, sound.** At an end whose path holds and whose jumps' facts hold, a byte outside the
    zone and the cells holds what the start memory below its stores holds. -/
theorem Spec.writesOk_sound (hdec : DecSound dec) {o : Rel.Side × Path × List JRec}
    (hw : S.writesOk I dec o = true) {ρ : Env} (hP : o.2.1.Holds ρ)
    (hF : ∀ J d head, (.map J, d, head) ∈ o.2.2 → J.stable d head = true ∧ J.Fact d head ρ)
    {x : Word}
    (hz : ¬ (zoneR (ρ.w I.sp) S.wz S.wzh).mem x)
    (hc : ∀ c ∈ S.cells.map (S.sT dec), c.W ρ ≠ x) :
    o.1.mem.M ρ x = (Rel.base S.start.mem).M ρ x := by
  unfold Spec.writesOk at hw
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hw
  obtain ⟨hs, hb⟩ := hw
  rw [storeOk_M hdec hs hP hz hc]
  rcases hb with hb | ⟨⟨J, d, oA⟩, hr, hm⟩
  · rw [hb]
  cases J with
  | sum _ => simp at hm
  | map J =>
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨⟨hbm, hbA⟩, hsA⟩, hbz⟩ := hm
  obtain ⟨hst, ⟨hM1, -⟩, hBd⟩ := hF J d oA hr
  have hst' := hst
  unfold MapSpec.stable at hst'
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true] at hst'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpins, -⟩, hbM⟩, hkeep⟩, hmr⟩, hbC⟩, hbR⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hst'
  have hθ : ∀ i t, pin J.C [] oA oA i = some t → isWT t = true := fun i t h => by
    by_cases hi : i ∈ J.C.vars
    · have := hpins i hi; rw [h] at this; simp only [Bool.and_eq_true] at this; exact this.2
    · rw [pin_none hi] at h; cases h
  have hμ := cutMemories_isM (C := J.C) (σL := oA) (σR := oA) hbM (by simp [hmr])
  let ρb := J.bEnv oA ρ
  have hsub : ∀ t, (J.subT oA t).W ρ = t.W ρb := fun t => by
    show ((substUsing _ _ t).eval ρ).W = _
    rw [substUsing_eval' ρ hθ hμ]; rfl
  have hCm : ρb.m J.C.mem = oA.mem.M ρ := by
    simp only [ρb, MapSpec.bEnv, Env.cutUsing, Cut.memories, hmr, hkeep, Cut.base, hbC, hbR]
    simp
  -- the buffer is in the zone, so `x` is outside it
  have hout : 8 * (J.NN ρb).toNat ≤ (x - J.base.W ρb).toNat := by
    refine Nat.le_of_not_lt fun hlt => hz ?_
    unfold Spec.bufZone at hbz
    split at hbz
    · rename_i k hk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbz
      obtain ⟨⟨hkz, hzz⟩, hd⟩ := hbz
      have hk' := LinW.const?_eval ρ hk
      simp only [LinW.eval_sub, lin_eval, Tm.W_var] at hk'
      rw [hsub] at hk'
      have h8 := hdec ρ o.2.1 _ true hd hP
      have hm8 : (Tm.rop .mul (.lit 8) (J.subT oA (.rop .sub J.N J.k0))).W ρ = 8 * J.NN ρb := by
        show evalR .mul 8 ((J.subT oA (.rop .sub J.N J.k0)).W ρ) = _
        rw [hsub]; rfl
      have hBd' : (J.base.W ρb).toNat + 8 * (J.NN ρb).toNat < 2 ^ 64 := hBd
      have h8N : (8 * J.NN ρb).toNat = 8 * (J.NN ρb).toNat := by
        rw [BitVec.toNat_mul]; simp; omega
      have hl : (Tm.lit (BitVec.ofNat 64 (S.wzh - k.toNat))).W ρ =
          BitVec.ofNat 64 (S.wzh - k.toNat) := rfl
      rw [Tm.B_bnot, show ∀ A B : Tm, Tm.br .bltu A B = NLemma.ltT A B from fun _ _ => rfl,
        NLemma.ltT_B, hm8, hl] at h8
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at h8
      have h8' := h8
      rw [h8N, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h8'
      unfold zoneR Machine.Region.mem
      simp only
      have hz64 : (BitVec.ofNat 64 S.wz).toNat = S.wz := by simp; omega
      generalize J.base.W ρb = b at hk' hlt
      generalize (J.NN ρb).toNat = nn at hlt h8'
      bv_omega
    · cases hbz
  rw [hbm]
  show ρ.m (fb d) x = _
  rw [hM1 x hout, hCm, storeOk_M hdec hsA hP hz hc, hbA]

/-- Replay the checker with a semantic fact supplied at each checked jump. -/
theorem go_sound_with (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT} (w0 : Nat → Word)
    (hcc : CallsOk M I.ra (S.cfg I c D)) {sf : M.S}
    (fact : JRec → Env → Prop)
    (scope : Env → Prop) (before : List JRec → JRec → Path → Bool)
    (after : JRec → Path → Path)
    (keepScope : ∀ d {ρ ρ'}, Agree (fb d) ρ ρ' → scope ρ → scope ρ')
    (after_sound : ∀ (r : JRec) {P ρ}, scope ρ → fact r ρ →
      P.Holds ρ → (after r P).Holds ρ)
    (transport : ∀ (r : JRec) {ρ ρ'}, r.1.stable r.2.1 r.2.2 = true →
      Agree (fb r.2.1 + 1) ρ ρ' → fact r ρ → fact r ρ')
    (jump : ∀ {J : Jmp} {d o P ρ u m} {rs : List JRec},
      S.findJ J.h = some J → J.jumpOk I dec c D d o P = true →
      before rs (J, d, o) P = true → o.pc = some J.h →
      (∀ i, i < 32 → ρ.w i = w0 i) → ρ.u = M.uf → M.retOk (ρ.w I.ra) →
      Rep M I.ra ρ o u → P.Holds ρ → (∀ r ∈ rs, fact r ρ) →
      Core.Run.N (M.step c) (M.inD D) m u sf →
      ∃ uE n, n < m ∧ Core.Run.N (M.step c) (M.inD D) n uE sf ∧
        Core.Steps (M.step c) (M.inD D) u uE ∧ ∃ ρ' : Env, Agree (fb d) ρ ρ' ∧
        Rep M I.ra ρ' (J.cont d o) uE ∧ (J.contPath d o P).Holds ρ' ∧ fact (J, d, o) ρ') :
    ∀ n d rs σ P outs, S.goWith I dec c D before after n d rs σ P = some outs →
    ∀ (ρ : Env) (s : M.S) (m0 : Nat), (∀ i, i < 32 → ρ.w i = w0 i) → ρ.u = M.uf →
      M.retOk (ρ.w I.ra) → Rep M I.ra ρ σ s → P.Holds ρ → σ.pc.isSome → scope ρ →
      (∀ r ∈ rs, r.2.1 < d ∧ r.1.stable r.2.1 r.2.2 = true ∧ fact r ρ) →
      Core.Run.N (M.step c) (M.inD D) m0 s sf →
      ∃ e ∈ outs, ∃ u2 m ρ', m < m0 ∧ Core.Run.N (M.step c) (M.inD D) m u2 sf ∧
        Core.Steps (M.step c) (M.inD D) s u2 ∧ Agree (fb d) ρ ρ' ∧ e.2.1.Holds ρ' ∧
        Rep M I.ra ρ' e.1 u2 ∧ ∀ r ∈ e.2.2, fact r ρ' := by
  intro n
  induction n with
  | zero => intro d rs σ P outs h; simp [Spec.goWith] at h
  | succ n ih =>
    intro d rs σ P outs h ρ s m0 hw hu hret hrep hP hsome hscope hrs hrun
    unfold Spec.goWith at h
    split at h
    · cases h
    rename_i outs0 hexp
    obtain ⟨o, ho, hpo, u, m, hr, hru, hm, hst⟩ :=
      explore_sound hI (S.cfg I c D) rfl (decBits_sound (decLem_sound S.decX_sound))
        (resolveP_ld (decLem_sound S.decX_sound)) hcc hret hu S.fuel [] σ (S.seedPath d P) outs0
        hexp s m0 hrep (S.seedPath_holds hP) hsome hrun
    obtain ⟨a, ha, hsub⟩ := optJoin_sub h _ (List.mem_map_of_mem ho)
    split at ha
    · rename_i J hJ
      split at ha
      · rename_i hjok
        obtain ⟨checkedJump, checkedModel⟩ := Bool.and_eq_true_iff.mp hjok
        have hpc : o.1.pc = some J.h := by
          obtain ⟨p, hp, hf⟩ := Option.bind_eq_some_iff.1 hJ
          rw [hp, findJ_h hf]
        have declared : S.findJ J.h = some J := by
          simpa only [hpc, Option.bind_some] using hJ
        obtain ⟨uE, m', hm', hrunE, hstE, ρ1, hag1, hrep1, hpath1, hfact1⟩ :=
          jump declared checkedJump checkedModel hpc hw hu hret hr hpo
            (fun r hmem => (hrs r hmem).2.2) hru
        have h32 : ∀ i, i < 32 → i < fb d := fun i hi => by unfold fb; omega
        have hw1 : ∀ i, i < 32 → ρ1.w i = w0 i := fun i hi => by rw [hag1.w i (h32 i hi)]; exact hw i hi
        have hret1 : M.retOk (ρ1.w I.ra) := by rw [hag1.w _ (h32 _ hI.ra_lt)]; exact hret
        have hrs1 : ∀ r ∈ rs ++ [(J, d, o.1)], r.2.1 < d + 1 ∧ r.1.stable r.2.1 r.2.2 = true ∧
            fact r ρ1 := by
          intro r hr'
          rcases List.mem_append.1 hr' with hr' | hr'
          · obtain ⟨hd, hs, hf⟩ := hrs r hr'
            exact ⟨by omega, hs, transport r hs (hag1.mono (Nat.le_of_lt (fb_mono hd))) hf⟩
          · simp only [List.mem_singleton] at hr'; subst hr'
            exact ⟨by simp, Jmp.jumpOk_stable checkedJump, hfact1⟩
        have scope1 := keepScope d hag1 hscope
        let extra := after (J, d, o.1) (J.contPath d o.1 o.2)
        have path1 : (if extra.isEmpty then J.contPath d o.1 o.2
            else J.contPath d o.1 o.2 ++ extra).Holds ρ1 := by
          split
          · exact hpath1
          · intro q member
            rcases List.mem_append.mp member with old | added
            · exact hpath1 q old
            · exact after_sound (J, d, o.1) scope1 hfact1 hpath1 q added
        obtain ⟨e, he, u2, m2, ρ2, hm2, hrun2, hst2, hag2, hP2, hrep2, hF2⟩ :=
          ih (d + 1) _ _ _ a ha ρ1 uE m' hw1 (hag1.u.trans hu) hret1 hrep1 path1
            (Jmp.cont_pc J d o.1) scope1 hrs1 hrunE
        have hdd : fb d ≤ fb (d + 1) := Nat.le_of_lt (Nat.lt_of_succ_lt (fb_mono (Nat.lt_succ_self d)))
        exact ⟨e, hsub e he, u2, m2, ρ2, by omega, hrun2, hst.trans (hstE.trans hst2),
          hag1.trans hag2 hdd, hP2, hrep2, hF2⟩
      · cases ha
    · simp only [Option.some.injEq] at ha
      subst ha
      exact ⟨(o.1, o.2, rs), hsub _ (List.mem_singleton_self _), u, m, ρ, hm, hru, hst,
        Agree.refl _ _, hpo, hr, fun r hr' => (hrs r hr').2.2⟩

/-- **The exploration with jumps, sound.** From a state the start represents, under a valuation
    where the path holds and the jumps behind have their folds, the run reaches a state an end
    represents, under a valuation that agrees below `fb d` and gives the jumps on the way. -/
theorem go_sound (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT} (w0 : Nat → Word)
    (hcc : CallsOk M I.ra (S.cfg I c D)) {sf : M.S} : ∀ n d rs σ P outs, S.go I dec c D n d rs σ P = some outs →
    ∀ (ρ : Env) (s : M.S) (m0 : Nat), (∀ i, i < 32 → ρ.w i = w0 i) → ρ.u = M.uf →
      M.retOk (ρ.w I.ra) → Rep M I.ra ρ σ s → P.Holds ρ → σ.pc.isSome →
      (∀ r ∈ rs, r.2.1 < d ∧ r.1.stable r.2.1 r.2.2 = true ∧ r.1.Fact r.2.1 r.2.2 ρ) →
      Core.Run.N (M.step c) (M.inD D) m0 s sf →
      ∃ e ∈ outs, ∃ u2 m ρ', m < m0 ∧ Core.Run.N (M.step c) (M.inD D) m u2 sf ∧
        Core.Steps (M.step c) (M.inD D) s u2 ∧ Agree (fb d) ρ ρ' ∧ e.2.1.Holds ρ' ∧
        Rep M I.ra ρ' e.1 u2 ∧ ∀ r ∈ e.2.2, r.1.Fact r.2.1 r.2.2 ρ' := by
  intro n d rs σ P outs accept ρ s m0 hw hu hret hrep hP hsome hrs hrun
  exact go_sound_with hI hdec w0 hcc (fun r => r.1.Fact r.2.1 r.2.2) (fun _ => True)
    (fun _ _ _ => true) (fun _ _ => [])
    (fun _ {_ _} _ _ => trivial) (fun _ {_ _} _ _ _ _ h => nomatch h)
    (fun r {_ _} hs hag hf => r.1.fact_congr hs hag hf)
    (fun _ hj _ hpc hw hu hret hrep hP _ hrun =>
      Jmp.jump_sound hI hdec hj hpc w0 hw hu hret hrep hP hrun)
    n d rs σ P outs accept ρ s m0 hw hu hret hrep hP hsome trivial hrs hrun

/-- Form a checked segment from the explored ends and the locally checked loop invariants. -/
theorem spec_seg_at_with (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT}
    (w0 : Nat → Word) (N : Nat) {outs : List (Rel.Side × Path × List JRec)}
    {fact : JRec → Env → Prop}
    (mapFact : ∀ J d head ρ, fact (.map J, d, head) ρ → J.stable d head = true ∧ J.Fact d head ρ)
    (hpre : S.pre I = true) (hstat : S.static = true)
    {bufCheck : BufInv → Rel.Side × Path × List JRec → Bool}
    (hex : outs.all (S.endOkWith I dec bufCheck) = true)
    (bufSound : ∀ e ∈ outs, ∀ B ∈ S.bufs, bufCheck B e = true →
      S.C.memRight = none → 32 ≤ B.cv → B.cv ∉ S.C.vars →
      Tm.within S.C.vars S.C.mem B.base = true → Tm.within S.C.vars S.C.mem B.N = true →
      ∀ ρ : Env, e.2.1.Holds ρ → B.Holds S.C.mem ρ →
      (∀ r ∈ mapRecs e.2.2, r.1.stable r.2.1 r.2.2 = true ∧ r.1.Fact r.2.1 r.2.2 ρ) →
      B.Holds S.C.mem (ρ.cutUsing (pin S.C [] e.1 e.1) (S.C.memories e.1 e.1)))
    (walk : ∀ k u n sf (ρ : Env), S.Inv M I w0 N k u →
      (∀ i, i < 32 → ρ.w i = w0 i) → ρ.u = M.uf → M.retOk (ρ.w I.ra) →
      Rep M I.ra ρ S.start u → (factsPath S.C.facts).Holds ρ →
      Core.Run.N (M.step c) (M.inD D) n u sf →
      ∃ e ∈ outs, ∃ u2 m ρ', m < n ∧ Core.Run.N (M.step c) (M.inD D) m u2 sf ∧
        Core.Steps (M.step c) (M.inD D) u u2 ∧ Agree (fb 0) ρ ρ' ∧ e.2.1.Holds ρ' ∧
        Rep M I.ra ρ' e.1 u2 ∧ ∀ r ∈ e.2.2, fact r ρ') :
    ∀ k u n sf, S.Inv M I w0 N k u → k < N → Core.Run.N (M.step c) (M.inD D) n u sf →
      ∃ u' m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m u' sf ∧
        Core.Steps (M.step c) (M.inD D) u u' ∧
        (∀ x, x ∉ S.addrs M u → ¬ S.WZ I w0 x → M.mem u' x = M.mem u x) ∧
        S.SegEndAt M I outs fact w0 u u' ∧
        (k + 1 < N → S.Inv M I w0 N (k + 1) u') ∧ (k + 1 = N → S.Exit M I w0 u') := by
  intro k u n sf hinv hkN hrun
  unfold Spec.pre at hpre
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, ne_eq,
    List.all_eq_true] at hpre
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, hretL⟩, hpcR⟩, _⟩, _⟩, hmemR⟩, _⟩, _⟩, hrk⟩, hNk⟩,
    hcells⟩, _⟩, hzst⟩ := hpre
  simp only [Spec.static, Bool.and_eq_true] at hstat
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hrLB⟩, hrRB⟩, hmLB⟩, hmRB⟩, hfB⟩, hrkB⟩, hNB⟩, _⟩, _⟩ := hstat
  have savedInv := hinv
  obtain ⟨ρ, hc, hret, huf, hw, hk, hN, hB⟩ := hinv
  have hpcLo : S.C.pcLo = some S.h := by simp [Cut.pcLo, hretL, Spec.h]
  have hrep : Rep M I.ra (startEnv (M := M) ρ u u) S.start u := by
    have := (cutSide_rep (M := M) hwf hc rfl).1
    rw [hpcLo] at this; exact this
  let ρs := startEnv (M := M) ρ u u
  have hfactsOf : ∀ ρ0 : Env, CutHolds (M := M) I.ra S.C ρ0 (ρ0.w I.ra) u u →
      (factsPath S.C.facts).Holds (startEnv (M := M) ρ0 u u) := fun ρ0 hc0 => by
    refine factsPath_holds fun f hf => ?_
    have hn : noHv f = true := by
      simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true] at hwf
      exact hwf.1.1.1.1.2 f hf
    have := hc0.2.2.2.2.2.2.2.2.2.2 f hf
    show (f.eval (startEnv (M := M) ρ0 u u)).B = true
    rw [show startEnv (M := M) ρ0 u u =
      { ρ0 with h := fun side r => if side then Gen.regN (M := M) u r else Gen.regN (M := M) u r }
      from rfl, noHv_eval _ f hn]
    exact this
  have hfacts : (factsPath S.C.facts).Holds ρs := hfactsOf ρ hc
  have h32 : ∀ i, i < 32 → i < fb 0 := fun i hi => by unfold fb; omega
  obtain ⟨e, he, u2, m, ⟨xw, xh, xm, xu⟩, hm, hrun2, hsteps, hag, hpo, hr2, hModel⟩ :=
    walk k u n sf ρs savedInv hw huf hret hrep hfacts hrun
  let ρx : Env := ⟨xw, xh, xm, xu⟩
  have hF : ∀ J d head, (.map J, d, head) ∈ e.2.2 → J.stable d head = true ∧ J.Fact d head ρx :=
    fun J d head hr => mapFact J d head ρx (hModel _ hr)
  -- the end valuation also represents the head's cut at `u`
  let ρ'' : Env := ⟨xw, ρ.h, xm, xu⟩
  have hag'' : Agree (fb 0) ρ ρ'' := ⟨fun i hi => hag.w i hi, rfl, hag.m, hag.u⟩
  have hra'' : ρ''.w I.ra = ρ.w I.ra := hag''.w _ (h32 _ hI.ra_lt)
  have hc'' : CutHolds (M := M) I.ra S.C ρ'' (ρ''.w I.ra) u u := by
    rw [hra'']; exact cutHolds_agree hc hag'' hrLB hrRB hmLB hmRB hfB
  have hstart : startEnv (M := M) ρ'' u u = ρx := by
    have hh : xh = ρs.h := hag.h
    show startEnv (M := M) ρ'' u u = ⟨xw, xh, xm, xu⟩
    rw [hh]; rfl
  have hrepx : Rep M I.ra ρx S.start u := by
    have := (cutSide_rep (M := M) hwf hc'' rfl).1
    rw [hpcLo, hstart] at this; exact this
  have hfactsx : (factsPath S.C.facts).Holds ρx := by rw [← hstart]; exact hfactsOf ρ'' hc''
  have hwx : ∀ i, i < 32 → ρx.w i = w0 i := fun i hi => by
    rw [show ρx.w i = ρs.w i from hag.w i (h32 i hi)]; exact hw i hi
  have hux : ρx.u = M.uf := hag.u.trans huf
  have hrax : ρx.w I.ra = ρ.w I.ra := hag.w _ (h32 _ hI.ra_lt)
  have hend := List.all_eq_true.1 hex e he
  unfold Spec.endOkWith at hend
  simp only [Bool.and_eq_true] at hend
  obtain ⟨⟨hwr, hbs⟩, hcase⟩ := hend
  have hbs' : ∀ B ∈ S.bufs, (fb 0 ≤ B.cv ∧ B.cv ∉ S.C.vars) ∧
      Tm.within S.C.vars S.C.mem B.base = true ∧ Tm.within S.C.vars S.C.mem B.N = true ∧
      Tm.within (B.cv :: S.C.vars) S.C.mem B.h = true ∧ (∀ v ∈ S.C.vars, v < fb 0) ∧
      S.C.mem < fb 0 := fun B hBm => by
    have := List.all_eq_true.1 hbs B hBm
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at this
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := this
    exact ⟨⟨h1, fun hm' => absurd ((List.contains_iff_mem.2 hm').symm.trans h2) (by decide)⟩,
      h3, h4, h5, h6, h7⟩
  have hBx : ∀ B ∈ S.bufs, B.Holds S.C.mem ρx := fun B hBm => by
    obtain ⟨-, hb, hNb, hh, hvs, hmv⟩ := hbs' B hBm
    exact BufInv.holds_agree hb hNb hh (fun i hi => hag''.w i (by
        rcases hi with hi | hi
        · exact h32 i hi
        · exact hvs i hi)) (hag''.m _ hmv) hag''.u (hB B hBm)
  refine ⟨u2, m, hm, hrun2, hsteps, ?_, ⟨ρx, hwx, hux, hrepx, hfactsx, e, he, hpo, hr2, hModel,
    hBx⟩, ?_⟩
  · -- writes
    intro x hx hz
    have hsp : ρx.w I.sp = w0 I.sp := hwx I.sp hI.sp_lt
    rw [hr2.2.2.2.2.1, hrepx.2.2.2.2.1]
    rw [S.writesOk_sound hdec hwr hpo hF (by rw [hsp]; exact hz) (fun ct hct e' => ?_)]
    · refine (M_of_not_stores ρx x _ fun p hp => Nat.le_of_not_lt fun hlt => hz ?_).symm
      show (zoneR (w0 I.sp) S.wz S.wzh).mem x
      rw [← hsp]; exact inZoneH_sound I ρx (hzst p hp) hlt
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hct
      apply hx
      rw [sT_W hdec hfactsx, regs_of_rep hrepx _ a (hcells a ha), cell_cv a (hcells a ha)] at e'
      exact List.mem_map.2 ⟨a, ha, e'⟩
  -- the rank, N and the cut at the end
  have dB : ∀ t, dec e.2.1 t = some true → t.B ρx = true := fun t h => hdec ρx e.2.1 t true h hpo
  have evS : ∀ a : AExp, a.regsOk true = true → a.cvBelow (fb 0) = true →
      (S.sT dec a).W ρx = a.eval (M.reg u) (M.mem u) ρ.w := fun a ha hb => by
    rw [sT_W hdec hfactsx, regs_of_rep hrepx _ a ha]
    exact AExp.eval_cvBelow (fun v hv => hag.w v hv) a hb
  have evE : ∀ a : AExp, a.regsOk true = true →
      (S.eT e.1 a).W ρx = a.eval (M.reg u2) (M.mem u2) (fun v => (S.cvE e.1 v).W ρx) :=
    fun a ha => regs_of_rep hr2 _ a ha
  have hN64 : N < 2 ^ 64 := hN ▸ (S.N.eval (M.reg u) (M.mem u) ρ.w).isLt
  have succNat : ∀ a : Word, a.toNat = k → (a + 1).toNat = k + 1 := fun a ha => by
    rw [BitVec.toNat_add, ha]; simp; omega
  have plusOne : dec e.2.1 (eqT (.rop .add (S.sT dec S.rank) (.lit 1)) (S.sT dec S.N)) = some true →
      k + 1 = N := fun h => by
    have := dB _ h
    rw [eqT_B, beq_iff_eq] at this
    change evalR .add ((S.sT dec S.rank).W ρx) 1 = _ at this
    rw [evS _ hrk hrkB, evS _ hNk hNB] at this
    simp only [evalR] at this
    rw [← hN, ← this, succNat _ hk]
  split at hcase
  · rename_i p hp
    split at hcase
    · rename_i hph
      simp only [beq_iff_eq] at hph
      subst hph
      simp only [Bool.and_eq_true, beq_iff_eq] at hcase
      obtain ⟨⟨⟨⟨hcut, hr1⟩, hlt1⟩, hNe⟩, hbE⟩ := hcase
      -- rank' = k + 1 < N, N' = N
      let ρ' := ρx.cutUsing (pin S.C [] e.1 e.1) (S.C.memories e.1 e.1)
      have hw' : ρ'.w = fun v => (S.cvE e.1 v).W ρx := funext fun v => cutUsing_w ρx e.1 _ v
      have hrank : (S.rank.eval (M.reg u2) (M.mem u2) ρ'.w).toNat = k + 1 := by
        have := dB _ hr1
        rw [eqT_B, beq_iff_eq, evE _ hrk] at this
        change _ = evalR .add ((S.sT dec S.rank).W ρx) 1 at this
        rw [evS _ hrk hrkB] at this; simp only [evalR] at this
        rw [hw', this, succNat _ hk]
      have hlt : k + 1 < N := by
        have := dB _ hlt1
        rw [show Tm.br .bltu (S.eT e.1 S.rank) (S.sT dec S.N) =
          NLemma.ltT (S.eT e.1 S.rank) (S.sT dec S.N) from rfl, NLemma.ltT_B, evE _ hrk,
          evS _ hNk hNB, ← hw', hrank, hN] at this
        simpa using this
      have hNn : (S.N.eval (M.reg u2) (M.mem u2) ρ'.w).toNat = N := by
        have := dB _ hNe
        rw [eqT_B, beq_iff_eq, evE _ hNk, evS _ hNk hNB] at this
        rw [hw', this, hN]
      refine ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
      have hvars : ∀ i, i < 32 → i ∉ S.C.vars := fun i hi hm => by
        simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
        have := hwf.1.1.1.1.1.1.1 i hm; omega
      have hpL : e.1.pc = S.C.pcLo := by rw [hp, hpcLo]
      have hpR : e.1.pc = some S.C.pcR := by rw [hp, hpcR]; rfl
      have hch := checkCut_sound hI hdec hcut hr2 hr2 hpL hpR hpo
      have ew : ∀ i, i < 32 → ρ'.w i = ρ.w i := fun i hi => by
        simp only [ρ', Env.cutUsing, pin_none (hvars i hi)]
        exact hag.w i (h32 i hi)
      have era := ew I.ra hI.ra_lt
      refine ⟨ρ', ?_, ?_, ?_, ?_, hrank, hNn, fun B hBm => ?_⟩
      rotate_left 4
      · obtain ⟨⟨h0, hnv⟩, hb, hNb, -, -, -⟩ := hbs' B hBm
        refine bufSound e he B hBm (List.all_eq_true.1 hbE B hBm) hmemR
          (Nat.le_trans (by unfold fb; omega) h0) hnv hb hNb ρx hpo (hBx B hBm) fun r hr => ?_
        exact hF _ _ _ (mem_mapRecs hr)
      · rw [era, ← hrax]; exact hch
      · rw [era]; exact hret
      · show ρx.u = _; exact hux
      · intro i hi; rw [ew i hi]; exact hw i hi
    · split at hcase
      · rename_i hpe
        simp only [beq_iff_eq] at hpe
        subst hpe
        simp only [Bool.and_eq_true, beq_iff_eq] at hcase
        obtain ⟨hcase, hxc⟩ := hcase
        have hkN' := plusOne hcase
        refine ⟨fun h => absurd hkN' (by omega), fun _ => ⟨?_, hr2.2.1, ?_⟩⟩
        · have := hr2.1; rw [hp] at this; exact this
        · intro C hC
          simp only [hC, Bool.and_eq_true, beq_iff_eq] at hxc
          obtain ⟨⟨⟨⟨⟨hwfC, hcutC⟩, hpLo⟩, hpRC⟩, hmrC⟩, hbufsC⟩ := hxc
          have hvarsC : ∀ i, i < 32 → i ∉ C.vars := fun i hi hm => by
            simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwfC
            have := hwfC.1.1.1.1.1.1.1 i hm; omega
          have hch := checkCut_sound hI hdec hcutC hr2 hr2 (by rw [hp, hpLo]) (by rw [hp, hpRC]) hpo
          have ew : ∀ i, i < 32 → (ρx.cutUsing (pin C [] e.1 e.1) (C.memories e.1 e.1)).w i =
              ρx.w i := fun i hi => by
            simp only [Env.cutUsing, pin_none (hvarsC i hi)]
          refine ⟨ρx.cutUsing (pin C [] e.1 e.1) (C.memories e.1 e.1), ?_, hux,
            fun i hi => (ew i hi).trans (hwx i hi), fun B hBm => ?_⟩
          · rw [ew _ hI.ra_lt]; exact hch
          · have hB1 := List.all_eq_true.1 hbufsC B hBm
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hB1
            obtain ⟨⟨⟨⟨hcv, hnv⟩, hb⟩, hN⟩, hpre⟩ := hB1
            exact BufInv.preOk_sound hdec hpre hmrC hcv
              (fun hm => by simp at hnv; exact hnv hm) hb hN hpo
              fun r hr => hF _ _ _ (mem_mapRecs hr)
      · cases hcase
  · cases hcase

/-- Use the default symbolic buffer end check to form a segment. -/
theorem spec_seg_at (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT}
    (w0 : Nat → Word) (N : Nat) {outs : List (Rel.Side × Path × List JRec)}
    {fact : JRec → Env → Prop}
    (mapFact : ∀ J d head ρ, fact (.map J, d, head) ρ → J.stable d head = true ∧ J.Fact d head ρ)
    (hpre : S.pre I = true) (hstat : S.static = true)
    (hex : outs.all (S.endOk I dec) = true)
    (walk : ∀ k u n sf (ρ : Env), S.Inv M I w0 N k u →
      (∀ i, i < 32 → ρ.w i = w0 i) → ρ.u = M.uf → M.retOk (ρ.w I.ra) →
      Rep M I.ra ρ S.start u → (factsPath S.C.facts).Holds ρ →
      Core.Run.N (M.step c) (M.inD D) n u sf →
      ∃ e ∈ outs, ∃ u2 m ρ', m < n ∧ Core.Run.N (M.step c) (M.inD D) m u2 sf ∧
        Core.Steps (M.step c) (M.inD D) u u2 ∧ Agree (fb 0) ρ ρ' ∧ e.2.1.Holds ρ' ∧
        Rep M I.ra ρ' e.1 u2 ∧ ∀ r ∈ e.2.2, fact r ρ') :
    ∀ k u n sf, S.Inv M I w0 N k u → k < N → Core.Run.N (M.step c) (M.inD D) n u sf →
      ∃ u' m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m u' sf ∧
        Core.Steps (M.step c) (M.inD D) u u' ∧
        (∀ x, x ∉ S.addrs M u → ¬ S.WZ I w0 x → M.mem u' x = M.mem u x) ∧
        S.SegEndAt M I outs fact w0 u u' ∧
        (k + 1 < N → S.Inv M I w0 N (k + 1) u') ∧ (k + 1 = N → S.Exit M I w0 u') := by
  refine spec_seg_at_with hI hdec w0 N mapFact hpre hstat hex ?_ walk
  intro e _ B _ checked hmr hcv hnv hb hN ρ path holds maps
  exact BufInv.endOk_sound hdec checked hmr hcv hnv hb hN path holds maps

/-- **One side from its check**: the segment steps and the writes of `Side.Ok`. -/
theorem spec_seg (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT}
    (hck : S.check I dec c D = true) (hcc : CallsOk M I.ra (S.cfg I c D))
    (w0 : Nat → Word) (N : Nat) :
    ∀ k u n sf, S.Inv M I w0 N k u → k < N → Core.Run.N (M.step c) (M.inD D) n u sf →
      ∃ u' m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m u' sf ∧
        Core.Steps (M.step c) (M.inD D) u u' ∧
        (∀ x, x ∉ S.addrs M u → ¬ S.WZ I w0 x → M.mem u' x = M.mem u x) ∧
        S.SegEnd M I dec c D w0 u u' ∧
        (k + 1 < N → S.Inv M I w0 N (k + 1) u') ∧ (k + 1 = N → S.Exit M I w0 u') := by
  obtain ⟨hpre, he⟩ := Bool.and_eq_true_iff.mp hck
  cases hr : S.runs I dec c D with
  | none => simp only [hr] at he; cases he
  | some outs =>
    simp only [hr] at he
    have accepted := hr
    unfold Spec.runs at accepted
    split at accepted
    case isFalse => cases accepted
    rename_i hstat
    have ends : S.endsJ I dec c D = outs := by simp [Spec.endsJ, hr]
    intro k u n sf inv lt run
    obtain ⟨u', m, hm, hrun, hsteps, hframe, hseg, hnext⟩ :=
      spec_seg_at hI hdec w0 N (fact := fun r => r.1.Fact r.2.1 r.2.2)
        (fun _ _ _ _ h => h) hpre hstat he
        (fun _ u n sf ρ _ hw hu hr hrep hp hrun =>
          go_sound hI hdec w0 hcc _ _ _ _ _ outs accepted ρ u n hw hu hr hrep hp
            (by simp [Spec.start, cutSide]) (by simp) hrun)
        k u n sf inv lt run
    exact ⟨u', m, hm, hrun, hsteps, hframe, by simpa only [Spec.SegEnd, ends] using hseg, hnext⟩

end
end NoCompiler.Rel.Reorder
