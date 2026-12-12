import NoCompiler.Rel.Reorder.Visit

/-!
`spec_ok_at` for a side whose invariant is strengthened by a predicate `P` on the visit
state (e.g. a return-address alignment that the cut does not pin). The visit geometry is
the spec's; only the segments must preserve `P`.
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {S : Spec}

/-- The side with the invariant strengthened by `P`. -/
def Spec.toSideAtP (c : Img) (D : DomT) (w0 : Nat → Word) (N : Nat)
    (model : M.S → M.S → Prop) (P : M.S → Prop) : Side M.S Byte :=
  { S.toSideAt M I c D w0 N model with Inv := fun k u => S.Inv M I w0 N k u ∧ P u }

theorem spec_ok_atP (hI : Sym M I) {dec : Path → Tm → Option Bool} (hdec : DecSound dec)
    {c : Img} {D : DomT} {outT lenT : Tm} {lim : Nat} {model : M.S → M.S → Prop}
    {P : M.S → Prop}
    (hpre : S.pre I = true) (hv : S.visitOk I dec outT lenT lim = true)
    (w0 : Nat → Word) (N : Nat) {u0 : M.S} (h0 : S.Inv M I w0 N 0 u0)
    (segments : ∀ k u n sf, S.Inv M I w0 N k u → P u → k < N →
      Core.Run.N (M.step c) (M.inD D) n u sf →
      ∃ u' m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m u' sf ∧
        Core.Steps (M.step c) (M.inD D) u u' ∧
        (S.toSideAt M I c D w0 N model).Seg k u u' ∧
        (k + 1 < N → S.Inv M I w0 N (k + 1) u' ∧ P u') ∧ (k + 1 = N → S.Exit M I w0 u')) :
    (S.toSideAtP (M := M) (I := I) c D w0 N model P).Ok
      (outT.W (env0 w0)) (lenT.W (env0 w0)).toNat (S.Z I w0) := by
  unfold Spec.pre at hpre
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
  have hwf : S.C.wf = true := hpre.1.1.1.1.1.1.1.1.1.1.1.1
  have hretL : S.C.retL = false := hpre.1.1.1.1.1.1.1.1.1.1.1.2
  have hcells : ∀ a ∈ S.cells, a.regsOk false = true := by
    have := hpre.1.1.2; simpa [List.all_eq_true] using this
  have hNk : S.N.regsOk true = true := hpre.1.1.1.2
  unfold Spec.visitOk at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlim, hpo⟩, hpl⟩, hz64⟩, hk0⟩, hk64⟩, hprA⟩, hpcs⟩, hpairs⟩, hin⟩,
    hnz⟩, hcnt⟩, hNb⟩, hinj⟩, hwz1, hwz2⟩ := hv
  -- what one visit gives
  have visit : ∀ {N' k : Nat} {u : M.S}, S.Inv M I w0 N' k u → ∃ ρ : Env,
      (∀ t, decN dec (factsPath S.C.facts) t = some true → t.B (startEnv (M := M) ρ u u) = true) ∧
      (∀ t, decN dec (factsPath S.C.facts) t = some false → t.B (startEnv (M := M) ρ u u) = false) ∧
      (∀ a ∈ S.cells, (S.sT dec a).W (startEnv (M := M) ρ u u) = a.eval (M.reg u) (M.mem u) fun _ => 0) ∧
      (S.sT dec S.N).W (startEnv (M := M) ρ u u) = S.N.eval (M.reg u) (M.mem u) ρ.w ∧
      outT.W (startEnv (M := M) ρ u u) = outT.W (env0 w0) ∧
      lenT.W (startEnv (M := M) ρ u u) = lenT.W (env0 w0) ∧
      (Tm.var I.sp).W (startEnv (M := M) ρ u u) = w0 I.sp ∧
      (S.N.eval (M.reg u) (M.mem u) ρ.w).toNat = N' := by
    intro N' k u h
    obtain ⟨ρ, hrep, hP0, _, hw, _, hN'⟩ := inv_start hwf hretL h
    have he : ∀ e : AExp, ∀ b, e.regsOk b = true → (S.sT dec e).W (startEnv (M := M) ρ u u) =
        e.eval (M.reg u) (M.mem u) ρ.w := fun e b he => by
      rw [sT_W hdec hP0, regs_of_rep hrep _ e he]; rfl
    exact ⟨ρ, fun t h => decN_sound hdec _ _ t true h hP0, fun t h => decN_sound hdec _ _ t false h hP0,
      fun a ha => (he a _ (hcells a ha)).trans (cell_cv a (hcells a ha)), he _ _ hNk,
      pure_W (fun i hi => hw i hi) hpo,
      pure_W (fun i hi => hw i hi) hpl, hw I.sp hI.sp_lt, hN'⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k u n sf hinv lt run; exact segments k u n sf hinv.1 hinv.2 lt run
  · intro k u u' _ hseg x hx hz
    exact hseg.2.1 x hx fun hw => hz (zoneR_mono hwz1 hwz2 hz64 hw)
  · -- the cells of a visit are pairwise different
    intro k u hinv
    obtain ⟨ρ, _, dF, hcv, _⟩ := visit hinv.1
    refine List.pairwise_iff_getElem.2 fun i j hi hj hij e => ?_
    simp only [Spec.toSideAtP, Spec.toSideAt, Spec.addrs, List.length_map] at hi hj e
    simp only [List.getElem_map] at e
    have hp : (i, j) ∈ pairs S.cells.length := by
      simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
      exact ⟨j, hj, i, hij, rfl, rfl⟩
    have := hpairs _ hp
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.map_some, Option.bind_some, Option.getD_some, beq_iff_eq] at this
    have hb := dF _ this
    rw [eqT_B, hcv _ (List.getElem_mem hi), hcv _ (List.getElem_mem hj), e] at hb
    simp at hb
  · intro k u _; simp [Spec.toSideAtP, Spec.toSideAt, Spec.addrs]
  · -- injectivity across visits: two copies of the cut in one valuation
    intro i j u v hij hu hv x hxu hxv
    obtain ⟨ρa, hrepa, hPa, hfa, hwa, hka, _⟩ := inv_start hwf hretL hu.1
    obtain ⟨ρb, hrepb, hPb, hfb, hwb, hkb, _⟩ := inv_start hwf hretL hv.1
    let ρst : Env := { ρa with w := fun n => if lim ≤ n then ρb.w (n - lim) else ρa.w n }
    have hA : ∀ n, n < lim → ρst.w n = (startEnv (M := M) ρa u u).w n := fun n hn => by
      simp [ρst, startEnv, show ¬ lim ≤ n by omega]
    have hA' : ∀ n, n < lim → ρst.w n = ρa.w n := fun n hn => by
      simp [ρst, show ¬ lim ≤ n by omega]
    have hB : ∀ n, n < lim → (Env.unshift lim ρst).w n = (startEnv (M := M) ρb v v).w n := fun n hn => by
      by_cases h32 : 32 ≤ n
      · simp [Env.unshift, ρst, startEnv, h32]
      · simp [Env.unshift, ρst, startEnv, h32, show ¬ lim ≤ n by omega, hwa n (by omega),
          hwb n (by omega)]
    have hB' : ∀ n, n < lim → (Env.unshift lim ρst).w n = ρb.w n := fun n hn => by
      rw [hB n hn]; rfl
    have shW : ∀ t, Tm.pure lim t = true →
        (Tm.shift lim t).W ρst = t.W (startEnv (M := M) ρb v v) := fun t ht => by
      unfold Tm.W; rw [shift_eval lim ρst t ht, pure_eval hB t ht]
    have evA : ∀ e : AExp, ∀ b, e.regsOk b = true → Tm.pure lim (S.sT dec e) = true →
        (S.sT dec e).W ρst = e.eval (M.reg u) (M.mem u) ρa.w := fun e b he hp => by
      rw [pure_W hA hp, sT_W hdec hPa, regs_of_rep hrepa _ e he]; rfl
    have evB : ∀ e : AExp, ∀ b, e.regsOk b = true → Tm.pure lim (S.sT dec e) = true →
        (Tm.shift lim (S.sT dec e)).W ρst = e.eval (M.reg v) (M.mem v) ρb.w := fun e b he hp => by
      rw [shW _ hp, sT_W hdec hPb, regs_of_rep hrepb _ e he]; rfl
    have hrk : S.rank.regsOk true = true := hpre.1.1.1.1.2
    have hP2 : Path.Holds ρst
        (factsPath (S.C.facts.filter (Tm.pure lim)) ++
          factsPath ((S.C.facts.filter (Tm.pure lim)).map (Tm.shift lim)) ++
          [(eqT (S.sT dec S.rank) (Tm.shift lim (S.sT dec S.rank)), false)]) := by
      refine Path.holds_append (Path.holds_append ?_ ?_) ?_
      · refine factsPath_holds fun f hf => ?_
        obtain ⟨hf1, hf2⟩ := List.mem_filter.1 hf
        rw [pure_B hA' (by simpa using hf2)]; exact hfa f hf1
      · refine factsPath_holds fun f' hf' => ?_
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
        obtain ⟨hf1, hf2⟩ := List.mem_filter.1 hf
        have hp : Tm.pure lim f = true := by simpa using hf2
        unfold Tm.B; rw [shift_eval lim ρst f hp, pure_eval hB' f hp]
        exact hfb f hf1
      · intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        show (eqT _ _).B ρst = false
        rw [eqT_B, evA _ _ hrk hprA, evB _ _ hrk hprA]
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro e; apply hij; rw [← hka, ← hkb, e]
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hxu
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hxv
    have hpa := hpcs _ (List.mem_map.2 ⟨a, ha, rfl⟩)
    have hpb := hpcs _ (List.mem_map.2 ⟨b, hb, rfl⟩)
    have hq := hinj _ (List.mem_map.2 ⟨a, ha, rfl⟩) _ (List.mem_map.2 ⟨b, hb, rfl⟩)
    have hfalse := decN_sound hdec ρst _ _ false hq hP2
    rw [eqT_B, evA _ _ (hcells a ha) hpa, evB _ _ (hcells b hb) hpb,
      cell_cv a (hcells a ha) (cv := ρa.w) (cv' := fun _ => 0),
      cell_cv b (hcells b hb) (cv := ρb.w) (cv' := fun _ => 0), e] at hfalse
    simp at hfalse
  · -- inside the out region
    intro k u hinv x hx
    obtain ⟨ρ, dT, _, hcv, _, hout, hlen, _⟩ := visit hinv.1
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have := dT _ (hin _ (List.mem_map.2 ⟨a, ha, rfl⟩))
    rw [NLemma.ltT_B] at this
    change decide ((evalR .sub ((S.sT dec a).W _) (outT.W _)).toNat < _) = true at this
    rw [hcv a ha, hout, hlen] at this
    exact of_decide_eq_true this
  · -- outside the zone
    intro k u hinv x hx hz
    obtain ⟨ρ, dT, _, hcv, _, _, _, hsp, _⟩ := visit hinv.1
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have hz0 := hnz _ (List.mem_map.2 ⟨a, ha, rfl⟩)
    simp only [Bool.or_eq_true, beq_iff_eq] at hz0
    rcases hz0 with hz0 | hz0
    · unfold Spec.Z zoneR Machine.Region.mem at hz; rw [hz0] at hz; simp at hz
    have := dT _ hz0
    rw [NLemma.leT_B] at this
    change decide ((BitVec.ofNat 64 (S.zone + S.zoneHi)).toNat ≤ (evalR .sub ((S.sT dec a).W _)
      (evalR .sub ((Tm.var I.sp).W _) (BitVec.ofNat 64 S.zone))).toNat) = true at this
    rw [hcv a ha, hsp] at this
    have hz64' : S.zone < 2 ^ 64 := by omega
    simp only [evalR, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz64] at this
    unfold Spec.Z zoneR Machine.Region.mem at hz
    simp only at hz
    omega
  · -- the count, from the first visit
    obtain ⟨ρ, dT, _, _, hNv, _, hlen, _, hN⟩ := visit h0
    have e := dT _ hcnt
    rw [eqT_B, beq_iff_eq] at e
    change evalR .mul ((S.sT dec S.N).W _) (BitVec.ofNat 64 S.cells.length) = _ at e
    rcases (by simpa only [Bool.or_eq_true, beq_iff_eq] using hNb :
        S.cells.length = 1 ∨ _) with hk1 | hNb
    · show N * S.cells.length = _
      rw [hNv, hlen] at e
      rw [← e, ← hN, hk1]; simp [evalR]
    have b := dT _ hNb
    rw [NLemma.leT_B] at b
    change decide (((S.sT dec S.N).W _).toNat ≤ (BitVec.ofNat 64 ((2 ^ 64 - 1) / S.cells.length)).toNat) = true at b
    rw [hNv] at e b
    rw [hlen] at e
    simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at b
    show N * S.cells.length = _
    rw [← e, ← hN]
    simp only [evalR, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
    have h1 : (2 ^ 64 - 1) / S.cells.length % 2 ^ 64 = (2 ^ 64 - 1) / S.cells.length :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))
    rw [h1] at b
    have h2 := Nat.mul_le_of_le_div _ _ _ b
    rw [Nat.mod_eq_of_lt (by omega)]




/-- The cells of every visit lie in the out region (no segment needed). -/
theorem spec_inside_at (hI : Sym M I) {dec : Path → Tm → Option Bool} (hdec : DecSound dec)
    {outT lenT : Tm} {lim : Nat}
    (hpre : S.pre I = true) (hv : S.visitOk I dec outT lenT lim = true)
    (w0 : Nat → Word) {N k : Nat} {u : M.S} (hinv : S.Inv M I w0 N k u) :
    ∀ x ∈ S.addrs M u, (x - outT.W (env0 w0)).toNat < (lenT.W (env0 w0)).toNat := by
  unfold Spec.pre at hpre
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
  have hwf : S.C.wf = true := hpre.1.1.1.1.1.1.1.1.1.1.1.1
  have hretL : S.C.retL = false := hpre.1.1.1.1.1.1.1.1.1.1.1.2
  have hcells : ∀ a ∈ S.cells, a.regsOk false = true := by
    have := hpre.1.1.2; simpa [List.all_eq_true] using this
  have hNk : S.N.regsOk true = true := hpre.1.1.1.2
  unfold Spec.visitOk at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlim, hpo⟩, hpl⟩, hz64⟩, hk0⟩, hk64⟩, hprA⟩, hpcs⟩, hpairs⟩, hin⟩,
    hnz⟩, hcnt⟩, hNb⟩, hinj⟩, hwz1, hwz2⟩ := hv
  -- what one visit gives
  have visit : ∀ {N' k : Nat} {u : M.S}, S.Inv M I w0 N' k u → ∃ ρ : Env,
      (∀ t, decN dec (factsPath S.C.facts) t = some true → t.B (startEnv (M := M) ρ u u) = true) ∧
      (∀ t, decN dec (factsPath S.C.facts) t = some false → t.B (startEnv (M := M) ρ u u) = false) ∧
      (∀ a ∈ S.cells, (S.sT dec a).W (startEnv (M := M) ρ u u) = a.eval (M.reg u) (M.mem u) fun _ => 0) ∧
      (S.sT dec S.N).W (startEnv (M := M) ρ u u) = S.N.eval (M.reg u) (M.mem u) ρ.w ∧
      outT.W (startEnv (M := M) ρ u u) = outT.W (env0 w0) ∧
      lenT.W (startEnv (M := M) ρ u u) = lenT.W (env0 w0) ∧
      (Tm.var I.sp).W (startEnv (M := M) ρ u u) = w0 I.sp ∧
      (S.N.eval (M.reg u) (M.mem u) ρ.w).toNat = N' := by
    intro N' k u h
    obtain ⟨ρ, hrep, hP0, _, hw, _, hN'⟩ := inv_start hwf hretL h
    have he : ∀ e : AExp, ∀ b, e.regsOk b = true → (S.sT dec e).W (startEnv (M := M) ρ u u) =
        e.eval (M.reg u) (M.mem u) ρ.w := fun e b he => by
      rw [sT_W hdec hP0, regs_of_rep hrep _ e he]; rfl
    exact ⟨ρ, fun t h => decN_sound hdec _ _ t true h hP0, fun t h => decN_sound hdec _ _ t false h hP0,
      fun a ha => (he a _ (hcells a ha)).trans (cell_cv a (hcells a ha)), he _ _ hNk,
      pure_W (fun i hi => hw i hi) hpo,
      pure_W (fun i hi => hw i hi) hpl, hw I.sp hI.sp_lt, hN'⟩
  intro x hx
  obtain ⟨ρ, dT, _, hcv, _, hout, hlen, _⟩ := visit hinv
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  have := dT _ (hin _ (List.mem_map.2 ⟨a, ha, rfl⟩))
  rw [NLemma.ltT_B] at this
  change decide ((evalR .sub ((S.sT dec a).W _) (outT.W _)).toNat < _) = true at this
  rw [hcv a ha, hout, hlen] at this
  exact of_decide_eq_true this

end

end NoCompiler.Rel.Reorder
