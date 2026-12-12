import NoCompiler.Rel.Reorder.Checker

/-!
# Declared summaries of a unit's jumps

What a jump's result is (`SumSpec.Fact`) is stated over the explored state at the loop's head.
A side may declare it over the unit's start valuation instead (`SumDecl`): the `idx`-th jump on
every end folds `term` (over the counter variable `cv`) from `A0`, with the counter from `k0`,
for `cnt` steps. The checker checks the declaration on every end (`SumDecl.ok`): the head's
values equal the declared ones under the end's path, and the loop's term at a symbolic counter
in range equals `term` (its loads resolved through the stores before the loop). Then the
declared fact holds of the end's valuation (`declsOk_sound`). Declared facts are what a link
between the two sides' sums (Rel/Reorder/Pair.lean) may assume.
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen

/-- A side's declared summary of the `idx`-th jump on its ends. -/
structure SumDecl where
  idx : Nat
  A0 : Tm
  k0 : Tm
  cnt : Tm
  /-- The counter's variable in `term` (fresh: above every variable of the path). -/
  cv : Nat
  term : Tm
  w32 : Bool := false
  deriving Repr

def SumDecl.op (D : SumDecl) (x y : Word) : Word := if D.w32 then evalRW .addw x y else x + y

/-- The valuation with the counter variable at `c`. -/
def SumDecl.at (D : SumDecl) (ρ : Env) (c : Word) : Env :=
  { ρ with w := fun v => if v = D.cv then c else ρ.w v }

/-- **The declared fact**: the jump's result is the fold of `term` from `A0`. -/
def SumDecl.Fact (D : SumDecl) (ρ : Env) : Prop :=
  ρ.w (fb D.idx) = wfold D.op (D.A0.W ρ) (fun i => D.term.W (D.at ρ (D.k0.W ρ + BitVec.ofNat 64 i)))
    (D.cnt.W ρ).toNat

section
variable (dec : Path → Tm → Option Bool)

/-- The declaration on one explored end. -/
def SumDecl.ok (D : SumDecl) (e : Rel.Side × Path × List JRec) : Bool :=
  match e.2.2[D.idx]? with
  | some (.sum J, d, oA) =>
    let θ := pin J.C [] oA oA
    let μ := J.C.memories oA oA
    let P := e.2.1
    let Nt := substUsing θ μ J.N
    let θ' : Nat → Option Tm := fun v => if v = J.k then some (.var D.cv) else θ v
    d == D.idx && J.w32 == D.w32 && decide (32 ≤ D.cv) && J.stable d oA &&
      eqUnder dec 4 P ((θ J.k).getD (.var J.k)) D.k0 && eqUnder dec 4 P ((θ J.a).getD (.var J.a)) D.A0 &&
      dec P (.br .bltu D.k0 Nt) == some true &&
      eqUnder dec 4 P (.rop .sub Nt D.k0) D.cnt &&
      P.all (fun q => q.1.under D.cv) && D.k0.under D.cv && D.cnt.under D.cv &&
      J.C.vars.all (fun v => match θ v with | some t => t.under D.cv | none => false) &&
      (J.C.base oA oA).under D.cv &&
      eqUnder dec 4 ((.br .bltu (.rop .sub (.var D.cv) D.k0) D.cnt, true) :: P)
        (substUsing θ' μ J.g) D.term
  | _ => false

end

/-- The side's declarations on all its ends. -/
def Spec.declsOk {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool) (S : Spec)
    (decls : List SumDecl) (c : Img) (D : DomT) : Bool :=
  (S.endsJ I dec c D).all fun e => decls.all fun d => d.ok dec e

theorem wfold_congr (op : Word → Word → Word) : ∀ (n : Nat) (A : Word) (f g : Nat → Word),
    (∀ i, i < n → f i = g i) → wfold op A f n = wfold op A g n
  | 0, _, _, _, _ => rfl
  | n + 1, A, f, g, h => by
    simp only [wfold]
    rw [h 0 (by omega)]
    exact wfold_congr op n _ _ _ fun i hi => h (i + 1) (by omega)

section
variable {dec : Path → Tm → Option Bool}

/-- **A declaration, sound.** On an end whose path holds and whose jumps have their folds, the
    declared fact holds. -/
theorem SumDecl.ok_sound (hdec : DecSound dec) {D : SumDecl} {e : Rel.Side × Path × List JRec}
    (hok : D.ok dec e = true) {ρ : Env} (hP : e.2.1.Holds ρ)
    (hF : ∀ r ∈ e.2.2, r.1.Fact r.2.1 r.2.2 ρ) : D.Fact ρ := by
  unfold SumDecl.ok at hok
  split at hok
  case h_2 => cases hok
  rename_i J d oA hget
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hw32⟩, hcv⟩, hst⟩, hk0⟩, hA0⟩, hlt⟩, hcnt⟩, hPb⟩, hk0b⟩, hcntb⟩, hpinb⟩, hbaseb⟩,
    hterm⟩ := hok
  subst hd
  have hfact := hF _ (List.mem_of_getElem? hget)
  -- what `stable` gives
  have hst' := hst
  unfold SumSpec.stable at hst'
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at hst'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hkeep⟩, hmr⟩, hgw⟩, hNw⟩, hkC⟩, haC⟩, hfixC⟩, hwt⟩, hbM⟩ := hst'
  have hθ : ∀ i t, pin J.C [] oA oA i = some t → isWT t = true := fun i t h => by
    by_cases hi : i ∈ J.C.vars
    · have := hwt i hi; rw [h] at this; exact this
    · rw [pin_none hi] at h; cases h
  have hμ := cutMemories_isM (C := J.C) (σL := oA) (σR := oA) hbM (by simp [hmr])
  let ρb := J.bEnv oA ρ
  have hpinW : ∀ v t, pin J.C [] oA oA v = some t → ρb.w v = t.W ρ := fun v t h => by
    simp [ρb, SumSpec.bEnv, Env.cutUsing, h]
  have hpinOf : ∀ v ∈ J.C.vars, ∃ t, pin J.C [] oA oA v = some t := fun v hv => by
    have := hwt v hv
    split at this
    · rename_i t ht; exact ⟨t, ht⟩
    · cases this
  -- the counter's start, the accumulator, the bound
  have hgetW : ∀ v ∈ J.C.vars, ((pin J.C [] oA oA v).getD (.var v)).W ρ = ρb.w v := fun v hv => by
    obtain ⟨t, ht⟩ := hpinOf v hv
    rw [ht, hpinW v t ht]; rfl
  have hk0e : D.k0.W ρ = ρb.w J.k := by
    rw [← eqUnder_sound hdec 4 _ _ _ hk0 hP, hgetW _ hkC]
  have hA0e : D.A0.W ρ = ρb.w J.a := by
    rw [← eqUnder_sound hdec 4 _ _ _ hA0 hP, hgetW _ haC]
  have hNe : (substUsing (pin J.C [] oA oA) (J.C.memories oA oA) J.N).W ρ = J.N.W ρb := by
    rw [Tm.W, substUsing_eval' ρ hθ hμ]; rfl
  have hltv : D.k0.W ρ < J.N.W ρb := by
    have := hdec ρ _ _ true hlt hP
    rw [show Tm.br .bltu D.k0 (substUsing (pin J.C [] oA oA) (J.C.memories oA oA) J.N) =
      NLemma.ltT D.k0 (substUsing (pin J.C [] oA oA) (J.C.memories oA oA) J.N) from rfl,
      NLemma.ltT_B, hNe] at this
    rw [BitVec.lt_def]; exact of_decide_eq_true this
  have hcnte : (D.cnt.W ρ).toNat = (J.N.W ρb).toNat - (ρb.w J.k).toNat := by
    rw [← eqUnder_sound hdec 4 _ _ _ hcnt hP]
    show (evalR .sub ((substUsing (pin J.C [] oA oA) (J.C.memories oA oA) J.N).W ρ) (D.k0.W ρ)).toNat = _
    simp only [evalR, hNe, BitVec.toNat_sub, ← hk0e]
    rw [BitVec.lt_def] at hltv
    omega
  -- the terms, step by step
  have hstep : ∀ i, i < (D.cnt.W ρ).toNat →
      J.G ρb (ρb.w J.k + BitVec.ofNat 64 i) = D.term.W (D.at ρ (D.k0.W ρ + BitVec.ofNat 64 i)) := by
    intro i hi
    let c := D.k0.W ρ + BitVec.ofNat 64 i
    let ρ'' := D.at ρ c
    have hag : Agree D.cv ρ ρ'' :=
      ⟨fun j hj => by simp [ρ'', SumDecl.at, show j ≠ D.cv by omega], rfl, fun _ _ => rfl, rfl⟩
    have hP'' : Path.Holds ρ'' ((Tm.br .bltu (.rop .sub (.var D.cv) D.k0) D.cnt, true) :: e.2.1) := by
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · show (NLemma.ltT (.rop .sub (.var D.cv) D.k0) D.cnt).B ρ'' = true
        rw [NLemma.ltT_B, decide_eq_true_eq]
        show (evalR .sub (ρ''.w D.cv) (D.k0.W ρ'')).toNat < (D.cnt.W ρ'').toNat
        rw [hag.W _ hk0b, hag.W _ hcntb]
        simp only [ρ'', SumDecl.at, ite_true, c, evalR]
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (D.cnt.W ρ).isLt; omega)]
        exact hi
      · exact hag.holds (List.all_eq_true.2 hPb) hP q hq
    have he := eqUnder_sound hdec 4 _ _ _ hterm hP''
    rw [← he]
    -- the loop's term at counter `c`
    have hθ' : ∀ v t, (fun v => if v = J.k then some (Tm.var D.cv) else pin J.C [] oA oA v) v = some t →
        isWT t = true := fun v t h => by
      simp only at h
      split at h
      · cases h; rfl
      · exact hθ v t h
    rw [Tm.W, substUsing_eval' ρ'' hθ' hμ, ← Tm.W]
    unfold SumSpec.G
    rw [← hk0e]
    symm
    apply Tm.W_within (vs := J.k :: J.fixed) (mv := J.C.mem)
    · intro j hj
      by_cases hjk : j = J.k
      · subst hjk; simp [Env.cutUsing, ρ'', SumDecl.at, c]
      · simp only [hjk, ite_false, Env.cutUsing]
        by_cases hjC : j ∈ J.C.vars
        · obtain ⟨t, ht⟩ := hpinOf j hjC
          simp only [ht]
          rw [hpinW j t ht, hag.W t (by have := hpinb j hjC; rw [ht] at this; exact this)]
        · rw [pin_none hjC]
          simp only [ρb, SumSpec.bEnv, Env.cutUsing, pin_none hjC]
          rcases hj with hj | hj
          · exact hag.w j (by omega)
          · exact absurd (hfixC j (by simpa [hjk] using hj)) hjC
    · simp only [Env.cutUsing, ρb, SumSpec.bEnv]
      split
      · rename_i t ht; exact (hag.M t (by
          simp only [Cut.memories, hmr, hkeep] at ht
          simp only [reduceCtorEq, ite_false, beq_iff_eq, Bool.false_eq_true] at ht
          split at ht
          · cases ht; exact hbaseb
          · cases ht))
      · rfl
    · rfl
    · exact hgw
  -- the folds
  unfold SumDecl.Fact
  rw [hfact]
  unfold SumSpec.rhs
  have hop : J.op = D.op := by
    funext x y; simp [SumSpec.op, SumDecl.op, hw32]
  dsimp only
  rw [hop, ← hA0e, ← hcnte]
  exact wfold_congr _ _ _ _ _ hstep

end

end NoCompiler.Rel.Reorder
