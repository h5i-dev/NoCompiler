import NoCompiler.Rel.Reorder.GenSide
import NoCompiler.Rel.Reorder.Copy

/-!
The per-visit queries of the reorder rule, all `dec` queries under the head cut's facts: the
cells are pairwise different, inside `[out, out + len)` (`out`, `len`: terms over the entry
registers), outside the zone, `N·k = len`; and, over two copies of the cut (`Tm.shift`), visits
of different ranks have different cells. With `spec_seg` they give `Side.Ok` (`spec_ok`).
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen

section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool) (S : Spec)

def neT (a b : Tm) : Tm := .bnot (eqT a b)

/-- Pairs `(i, j)`, `i < j < n`. -/
def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun j => (List.range j).map fun i => (i, j)

def Spec.visitOk (outT lenT : Tm) (lim : Nat) : Bool :=
  let P0 := factsPath S.C.facts
  let cs := S.cells.map (S.sT dec)
  let k := S.cells.length
  let rA := S.sT dec S.rank
  let pf := S.C.facts.filter (Tm.pure lim)
  let P2 := factsPath pf ++ factsPath (pf.map (Tm.shift lim)) ++ [(eqT rA (Tm.shift lim rA), false)]
  decide (32 ≤ lim) && Tm.pure 32 outT && Tm.pure 32 lenT && decide (S.zone + S.zoneHi < 2 ^ 64) &&
    decide (0 < k) && decide (k < 2 ^ 64) && Tm.pure lim rA && cs.all (Tm.pure lim) &&
    (pairs k).all (fun p => (cs[p.1]?.bind fun a => cs[p.2]?.map fun b =>
      decN dec P0 (eqT a b) == some false).getD false) &&
    cs.all (fun c => decN dec P0 (NLemma.ltT (.rop .sub c outT) lenT) == some true) &&
    cs.all (fun c => S.zone + S.zoneHi == 0 ||
      decN dec P0 (NLemma.leT (.lit (BitVec.ofNat 64 (S.zone + S.zoneHi)))
      (.rop .sub c (.rop .sub (.var I.sp) (.lit (BitVec.ofNat 64 S.zone))))) == some true) &&
    decN dec P0 (eqT (.rop .mul (S.sT dec S.N) (.lit (BitVec.ofNat 64 k))) lenT) == some true &&
    (k == 1 || decN dec P0 (NLemma.leT (S.sT dec S.N) (.lit (BitVec.ofNat 64 ((2 ^ 64 - 1) / k)))) == some true) &&
    cs.all (fun a => cs.all fun b => decN dec P2 (eqT a (Tm.shift lim b)) == some false) &&
    decide (S.wz ≤ S.zone ∧ S.wzh ≤ S.zoneHi)

end

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}
  {S : Spec}

/-- A valuation with only the entry registers. -/
def env0 (w0 : Nat → Word) : Env := ⟨w0, fun _ _ => 0, fun _ _ => 0, fun _ _ _ _ => 0⟩

theorem Path.holds_append {ρ : Env} {P Q : Path} (hP : P.Holds ρ) (hQ : Q.Holds ρ) :
    (P ++ Q).Holds ρ := by
  intro q hq
  rcases List.mem_append.1 hq with h | h
  · exact hP q h
  · exact hQ q h

/-- A head visit, as the explorations see it. -/
theorem inv_start (hwf : S.C.wf = true) (hretL : S.C.retL = false) {w0 : Nat → Word} {N k : Nat}
    {u : M.S} (h : S.Inv M I w0 N k u) :
    ∃ ρ : Env, Rep M I.ra (startEnv (M := M) ρ u u) S.start u ∧
      (factsPath S.C.facts).Holds (startEnv (M := M) ρ u u) ∧ (∀ f ∈ S.C.facts, f.B ρ = true) ∧
      (∀ i, i < 32 → ρ.w i = w0 i) ∧ (S.rank.eval (M.reg u) (M.mem u) ρ.w).toNat = k ∧
      (S.N.eval (M.reg u) (M.mem u) ρ.w).toNat = N := by
  obtain ⟨ρ, hc, _, _, hw, hk, hN, _⟩ := h
  have hpcLo : S.C.pcLo = some S.h := by simp [Cut.pcLo, hretL, Spec.h]
  have hrep : Rep M I.ra (startEnv (M := M) ρ u u) S.start u := by
    have := (cutSide_rep (M := M) hwf hc rfl).1
    rw [hpcLo] at this; exact this
  have hf := hc.2.2.2.2.2.2.2.2.2.2
  refine ⟨ρ, hrep, factsPath_holds fun f hf' => ?_, hf, hw, hk, hN⟩
  have hn : noHv f = true := by
    simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true] at hwf
    exact hwf.1.1.1.1.2 f hf'
  show (f.eval _).B = true
  rw [show startEnv (M := M) ρ u u =
      { ρ with h := fun side r => if side then Gen.regN (M := M) u r else Gen.regN (M := M) u r } from rfl,
    noHv_eval _ f hn]
  exact hf f hf'

theorem pure_W {lim : Nat} {ρ ρ' : Env} (hw : ∀ i, i < lim → ρ.w i = ρ'.w i) {t : Tm}
    (ht : Tm.pure lim t = true) : t.W ρ = t.W ρ' := by
  unfold Tm.W; rw [pure_eval hw t ht]

theorem pure_B {lim : Nat} {ρ ρ' : Env} (hw : ∀ i, i < lim → ρ.w i = ρ'.w i) {t : Tm}
    (ht : Tm.pure lim t = true) : t.B ρ = t.B ρ' := by
  unfold Tm.B; rw [pure_eval hw t ht]

end

section
variable {Img DomT : Type} (M : Mach Img DomT) (I : Isa Img DomT) (S : Spec)

/-- The rule's side for a checked spec. -/
def Spec.toSide (dec : Path → Tm → Option Bool) (c : Img) (D : DomT) (w0 : Nat → Word) (N : Nat) : Side M.S Byte where
  step := M.step c
  inD := M.inD D
  mem := M.mem
  Inv := S.Inv M I w0 N
  Seg := fun _ u u' => Core.Steps (M.step c) (M.inD D) u u' ∧
    (∀ x, x ∉ S.addrs M u → ¬ S.WZ I w0 x → M.mem u' x = M.mem u x) ∧
    S.SegEnd M I dec c D w0 u u'
  Exit := S.Exit M I w0
  N := N
  k := S.cells.length
  addrs := S.addrs M

end

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}
  {S : Spec}

/-- **One side's `Side.Ok`, from its two checks.** -/
theorem spec_ok (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT} {outT lenT : Tm}
    {lim : Nat} (hck : S.check I dec c D = true) (hcc : CallsOk M I.ra (S.cfg I c D)) (hv : S.visitOk I dec outT lenT lim = true)
    (w0 : Nat → Word) (N : Nat) {u0 : M.S} (h0 : S.Inv M I w0 N 0 u0) :
    (S.toSide M I dec c D w0 N).Ok (outT.W (env0 w0)) (lenT.W (env0 w0)).toNat (S.Z I w0) := by
  have hck' := hck
  unfold Spec.check Spec.pre at hck'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hck'
  have hwf : S.C.wf = true := hck'.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hretL : S.C.retL = false := hck'.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hcells : ∀ a ∈ S.cells, a.regsOk false = true := by
    have := hck'.1.1.1.2; simpa [List.all_eq_true] using this
  have hNk : S.N.regsOk true = true := hck'.1.1.1.1.2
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
  · -- seg_step
    intro k u n sf hinv hkN hrun
    obtain ⟨u', m, hm, hrun', hst, hw, hend, hnx, hex⟩ :=
      spec_seg hI hdec hck hcc w0 N k u n sf hinv hkN hrun
    exact ⟨u', m, hm, hrun', hst, ⟨hst, hw, hend⟩, hnx, hex⟩
  · intro k u u' _ hseg x hx hz
    exact hseg.2.1 x hx fun hw => hz (zoneR_mono hwz1 hwz2 hz64 hw)
  · -- the cells of a visit are pairwise different
    intro k u hinv
    obtain ⟨ρ, _, dF, hcv, _⟩ := visit hinv
    refine List.pairwise_iff_getElem.2 fun i j hi hj hij e => ?_
    simp only [Spec.toSide, Spec.addrs, List.length_map] at hi hj e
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
  · intro k u _; simp [Spec.toSide, Spec.addrs]
  · -- injectivity across visits: two copies of the cut in one valuation
    intro i j u v hij hu hv x hxu hxv
    obtain ⟨ρa, hrepa, hPa, hfa, hwa, hka, _⟩ := inv_start hwf hretL hu
    obtain ⟨ρb, hrepb, hPb, hfb, hwb, hkb, _⟩ := inv_start hwf hretL hv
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
    have hrk : S.rank.regsOk true = true := hck'.1.1.1.1.1.2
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
    obtain ⟨ρ, dT, _, hcv, _, hout, hlen, _⟩ := visit hinv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have := dT _ (hin _ (List.mem_map.2 ⟨a, ha, rfl⟩))
    rw [NLemma.ltT_B] at this
    change decide ((evalR .sub ((S.sT dec a).W _) (outT.W _)).toNat < _) = true at this
    rw [hcv a ha, hout, hlen] at this
    exact of_decide_eq_true this
  · -- outside the zone
    intro k u hinv x hx hz
    obtain ⟨ρ, dT, _, hcv, _, _, _, hsp, _⟩ := visit hinv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have hz0 := hnz _ (List.mem_map.2 ⟨a, ha, rfl⟩)
    simp only [Bool.or_eq_true, beq_iff_eq] at hz0
    rcases hz0 with hz0 | hz0
    · unfold Spec.Z zoneR Shared.Region.mem at hz; rw [hz0] at hz; simp at hz
    have := dT _ hz0
    rw [NLemma.leT_B] at this
    change decide ((BitVec.ofNat 64 (S.zone + S.zoneHi)).toNat ≤ (evalR .sub ((S.sT dec a).W _)
      (evalR .sub ((Tm.var I.sp).W _) (BitVec.ofNat 64 S.zone))).toNat) = true at this
    rw [hcv a ha, hsp] at this
    have hz64' : S.zone < 2 ^ 64 := by omega
    simp only [evalR, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz64] at this
    unfold Spec.Z zoneR Shared.Region.mem at hz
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


/-- `spec_ok` with `visitOk` decided by its own (sound) decider. -/
theorem spec_ok2 (hI : Sym M I) (hdec : DecSound dec) {dec2 : Path → Tm → Option Bool} (hdec2 : DecSound dec2) {c : Img} {D : DomT} {outT lenT : Tm}
    {lim : Nat} (hck : S.check I dec c D = true) (hcc : CallsOk M I.ra (S.cfg I c D)) (hv : S.visitOk I dec2 outT lenT lim = true)
    (w0 : Nat → Word) (N : Nat) {u0 : M.S} (h0 : S.Inv M I w0 N 0 u0) :
    (S.toSide M I dec c D w0 N).Ok (outT.W (env0 w0)) (lenT.W (env0 w0)).toNat (S.Z I w0) := by
  have hck' := hck
  unfold Spec.check Spec.pre at hck'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hck'
  have hwf : S.C.wf = true := hck'.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hretL : S.C.retL = false := hck'.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hcells : ∀ a ∈ S.cells, a.regsOk false = true := by
    have := hck'.1.1.1.2; simpa [List.all_eq_true] using this
  have hNk : S.N.regsOk true = true := hck'.1.1.1.1.2
  unfold Spec.visitOk at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlim, hpo⟩, hpl⟩, hz64⟩, hk0⟩, hk64⟩, hprA⟩, hpcs⟩, hpairs⟩, hin⟩,
    hnz⟩, hcnt⟩, hNb⟩, hinj⟩, hwz1, hwz2⟩ := hv
  -- what one visit gives
  have visit : ∀ {N' k : Nat} {u : M.S}, S.Inv M I w0 N' k u → ∃ ρ : Env,
      (∀ t, decN dec2 (factsPath S.C.facts) t = some true → t.B (startEnv (M := M) ρ u u) = true) ∧
      (∀ t, decN dec2 (factsPath S.C.facts) t = some false → t.B (startEnv (M := M) ρ u u) = false) ∧
      (∀ a ∈ S.cells, (S.sT dec2 a).W (startEnv (M := M) ρ u u) = a.eval (M.reg u) (M.mem u) fun _ => 0) ∧
      (S.sT dec2 S.N).W (startEnv (M := M) ρ u u) = S.N.eval (M.reg u) (M.mem u) ρ.w ∧
      outT.W (startEnv (M := M) ρ u u) = outT.W (env0 w0) ∧
      lenT.W (startEnv (M := M) ρ u u) = lenT.W (env0 w0) ∧
      (Tm.var I.sp).W (startEnv (M := M) ρ u u) = w0 I.sp ∧
      (S.N.eval (M.reg u) (M.mem u) ρ.w).toNat = N' := by
    intro N' k u h
    obtain ⟨ρ, hrep, hP0, _, hw, _, hN'⟩ := inv_start hwf hretL h
    have he : ∀ e : AExp, ∀ b, e.regsOk b = true → (S.sT dec2 e).W (startEnv (M := M) ρ u u) =
        e.eval (M.reg u) (M.mem u) ρ.w := fun e b he => by
      rw [sT_W hdec2 hP0, regs_of_rep hrep _ e he]; rfl
    exact ⟨ρ, fun t h => decN_sound hdec2 _ _ t true h hP0, fun t h => decN_sound hdec2 _ _ t false h hP0,
      fun a ha => (he a _ (hcells a ha)).trans (cell_cv a (hcells a ha)), he _ _ hNk,
      pure_W (fun i hi => hw i hi) hpo,
      pure_W (fun i hi => hw i hi) hpl, hw I.sp hI.sp_lt, hN'⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- seg_step
    intro k u n sf hinv hkN hrun
    obtain ⟨u', m, hm, hrun', hst, hw, hend, hnx, hex⟩ :=
      spec_seg hI hdec hck hcc w0 N k u n sf hinv hkN hrun
    exact ⟨u', m, hm, hrun', hst, ⟨hst, hw, hend⟩, hnx, hex⟩
  · intro k u u' _ hseg x hx hz
    exact hseg.2.1 x hx fun hw => hz (zoneR_mono hwz1 hwz2 hz64 hw)
  · -- the cells of a visit are pairwise different
    intro k u hinv
    obtain ⟨ρ, _, dF, hcv, _⟩ := visit hinv
    refine List.pairwise_iff_getElem.2 fun i j hi hj hij e => ?_
    simp only [Spec.toSide, Spec.addrs, List.length_map] at hi hj e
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
  · intro k u _; simp [Spec.toSide, Spec.addrs]
  · -- injectivity across visits: two copies of the cut in one valuation
    intro i j u v hij hu hv x hxu hxv
    obtain ⟨ρa, hrepa, hPa, hfa, hwa, hka, _⟩ := inv_start hwf hretL hu
    obtain ⟨ρb, hrepb, hPb, hfb, hwb, hkb, _⟩ := inv_start hwf hretL hv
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
    have evA : ∀ e : AExp, ∀ b, e.regsOk b = true → Tm.pure lim (S.sT dec2 e) = true →
        (S.sT dec2 e).W ρst = e.eval (M.reg u) (M.mem u) ρa.w := fun e b he hp => by
      rw [pure_W hA hp, sT_W hdec2 hPa, regs_of_rep hrepa _ e he]; rfl
    have evB : ∀ e : AExp, ∀ b, e.regsOk b = true → Tm.pure lim (S.sT dec2 e) = true →
        (Tm.shift lim (S.sT dec2 e)).W ρst = e.eval (M.reg v) (M.mem v) ρb.w := fun e b he hp => by
      rw [shW _ hp, sT_W hdec2 hPb, regs_of_rep hrepb _ e he]; rfl
    have hrk : S.rank.regsOk true = true := hck'.1.1.1.1.1.2
    have hP2 : Path.Holds ρst
        (factsPath (S.C.facts.filter (Tm.pure lim)) ++
          factsPath ((S.C.facts.filter (Tm.pure lim)).map (Tm.shift lim)) ++
          [(eqT (S.sT dec2 S.rank) (Tm.shift lim (S.sT dec2 S.rank)), false)]) := by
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
    have hfalse := decN_sound hdec2 ρst _ _ false hq hP2
    rw [eqT_B, evA _ _ (hcells a ha) hpa, evB _ _ (hcells b hb) hpb,
      cell_cv a (hcells a ha) (cv := ρa.w) (cv' := fun _ => 0),
      cell_cv b (hcells b hb) (cv := ρb.w) (cv' := fun _ => 0), e] at hfalse
    simp at hfalse
  · -- inside the out region
    intro k u hinv x hx
    obtain ⟨ρ, dT, _, hcv, _, hout, hlen, _⟩ := visit hinv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have := dT _ (hin _ (List.mem_map.2 ⟨a, ha, rfl⟩))
    rw [NLemma.ltT_B] at this
    change decide ((evalR .sub ((S.sT dec2 a).W _) (outT.W _)).toNat < _) = true at this
    rw [hcv a ha, hout, hlen] at this
    exact of_decide_eq_true this
  · -- outside the zone
    intro k u hinv x hx hz
    obtain ⟨ρ, dT, _, hcv, _, _, _, hsp, _⟩ := visit hinv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have hz0 := hnz _ (List.mem_map.2 ⟨a, ha, rfl⟩)
    simp only [Bool.or_eq_true, beq_iff_eq] at hz0
    rcases hz0 with hz0 | hz0
    · unfold Spec.Z zoneR Shared.Region.mem at hz; rw [hz0] at hz; simp at hz
    have := dT _ hz0
    rw [NLemma.leT_B] at this
    change decide ((BitVec.ofNat 64 (S.zone + S.zoneHi)).toNat ≤ (evalR .sub ((S.sT dec2 a).W _)
      (evalR .sub ((Tm.var I.sp).W _) (BitVec.ofNat 64 S.zone))).toNat) = true at this
    rw [hcv a ha, hsp] at this
    have hz64' : S.zone < 2 ^ 64 := by omega
    simp only [evalR, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz64] at this
    unfold Spec.Z zoneR Shared.Region.mem at hz
    simp only at hz
    omega
  · -- the count, from the first visit
    obtain ⟨ρ, dT, _, _, hNv, _, hlen, _, hN⟩ := visit h0
    have e := dT _ hcnt
    rw [eqT_B, beq_iff_eq] at e
    change evalR .mul ((S.sT dec2 S.N).W _) (BitVec.ofNat 64 S.cells.length) = _ at e
    rcases (by simpa only [Bool.or_eq_true, beq_iff_eq] using hNb :
        S.cells.length = 1 ∨ _) with hk1 | hNb
    · show N * S.cells.length = _
      rw [hNv, hlen] at e
      rw [← e, ← hN, hk1]; simp [evalR]
    have b := dT _ hNb
    rw [NLemma.leT_B] at b
    change decide (((S.sT dec2 S.N).W _).toNat ≤ (BitVec.ofNat 64 ((2 ^ 64 - 1) / S.cells.length)).toNat) = true at b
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

end

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}

/-- **The reorder rule from checker runs.** Two nests (images `cL`, `cR`), each checked
    (`Spec.check`, `Spec.visitOk` with the same out region and zone), started at their first head
    visits on the same memory: they reach their exits with memories equal outside the zone, given
    the per-cell comparison (`hcell`, the per-cell certificate). -/
theorem reorder_check (hI : Sym M I) (hdec : DecSound dec) {cL cR : Img} {DL DR : DomT}
    {SL SR : Spec} {outT lenT : Tm} {lim : Nat}
    (hckL : SL.check I dec cL DL = true) (hvL : SL.visitOk I dec outT lenT lim = true)
    (hckR : SR.check I dec cR DR = true) (hvR : SR.visitOk I dec outT lenT lim = true)
    (hccL : CallsOk M I.ra (SL.cfg I cL DL)) (hccR : CallsOk M I.ra (SR.cfg I cR DR))
    (hzone : SR.zone = SL.zone) (hzh : SR.zoneHi = SL.zoneHi) (w0 : Nat → Word) {NL NR : Nat}
    (hNL : 0 < NL) (hNR : 0 < NR)
    {u0 v0 sfL sfR : M.S} {nL nR : Nat}
    (hiL : SL.Inv M I w0 NL 0 u0) (hiR : SR.Inv M I w0 NR 0 v0)
    (runL : Core.Run.N (M.step cL) (M.inD DL) nL u0 sfL)
    (runR : Core.Run.N (M.step cR) (M.inD DR) nR v0 sfR)
    (h0 : ∀ x, ¬ SL.Z I w0 x → M.mem u0 x = M.mem v0 x)
    (hcell : ∀ i j u u' v v' x, SL.Inv M I w0 NL i u → SR.Inv M I w0 NR j v →
      (SL.toSide M I dec cL DL w0 NL).Seg i u u' → (SR.toSide M I dec cR DR w0 NR).Seg j v v' →
      x ∈ SL.addrs M u → x ∈ SR.addrs M v →
      (∀ y, ¬ (y - outT.W (env0 w0)).toNat < (lenT.W (env0 w0)).toNat → ¬ SL.Z I w0 y →
        M.mem u y = M.mem v y) →
      M.mem u x = M.mem v x → M.mem u' x = M.mem v' x) :
    ∃ uE vE, SL.Exit M I w0 uE ∧ SR.Exit M I w0 vE ∧ Core.Steps (M.step cL) (M.inD DL) u0 uE ∧
      Core.Steps (M.step cR) (M.inD DR) v0 vE ∧ (∀ x, ¬ SL.Z I w0 x → M.mem uE x = M.mem vE x) ∧
      (∃ m, m < nL ∧ Core.Run.N (M.step cL) (M.inD DL) m uE sfL) ∧
      (∃ m, m < nR ∧ Core.Run.N (M.step cR) (M.inD DR) m vE sfR) ∧
      (∀ x, ¬ (x - outT.W (env0 w0)).toNat < (lenT.W (env0 w0)).toNat → ¬ SL.WZ I w0 x →
        M.mem uE x = M.mem u0 x) ∧
      (∀ x, ¬ (x - outT.W (env0 w0)).toNat < (lenT.W (env0 w0)).toNat → ¬ SR.WZ I w0 x →
        M.mem vE x = M.mem v0 x) := by
  have hL := spec_ok hI hdec hckL hccL hvL w0 NL hiL
  have hR := spec_ok hI hdec hckR hccR hvR w0 NR hiR
  have hZ : SR.Z I w0 = SL.Z I w0 := by funext x; simp [Spec.Z, hzone, hzh]
  have hR' := hR
  rw [hZ] at hR
  obtain ⟨uE, vE, h1, h2, h3, h4, h5, h6, h7, fL, fR⟩ :=
    reorder_sound (SL.toSide M I dec cL DL w0 NL) (SR.toSide M I dec cR DR w0 NR) hL hR hNL hNR
      hiL hiR runL runR h0
      (fun i j u u' v v' x hu hv su sv hxu hxv hag hx => hcell i j u u' v v' x hu hv su sv hxu hxv hag hx)
  refine ⟨uE, vE, h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
  · refine fL (fun a b => ∀ x, ¬ (x - outT.W (env0 w0)).toNat < (lenT.W (env0 w0)).toNat →
      ¬ SL.WZ I w0 x → M.mem b x = M.mem a x) (fun _ _ _ _ => rfl)
      (fun a b c hab hbc x h1 h2 => (hbc x h1 h2).trans (hab x h1 h2)) ?_
    intro k u u' hi hs x hx hw
    exact hs.2.1 x (fun hm => hx (hL.inside k u hi x hm)) hw
  · refine fR (fun a b => ∀ x, ¬ (x - outT.W (env0 w0)).toNat < (lenT.W (env0 w0)).toNat →
      ¬ SR.WZ I w0 x → M.mem b x = M.mem a x) (fun _ _ _ _ => rfl)
      (fun a b c hab hbc x h1 h2 => (hbc x h1 h2).trans (hab x h1 h2)) ?_
    intro k u u' hi hs x hx hw
    exact hs.2.1 x (fun hm => hx (hR'.inside k u hi x hm)) hw

end

end NoCompiler.Rel.Reorder
