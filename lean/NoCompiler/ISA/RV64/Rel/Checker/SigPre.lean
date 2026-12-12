import NoCompiler.ISA.RV64.Rel.Checker.Soundness
import NoCompiler.Typed.Semantics.SigCompare
import NoCompiler.ISA.RV64.Typed.Sem
import NoCompiler.Rel.Checker.SigHyps
open NoCompiler.ISA.RV64

open NoCompiler.Logic hiding Cert

/-
The certificate's entry facts from a function's typed signature.

The relational checker reasons about words (`var r` is register `r` at the entry); the type
checker's signature speaks about integers: register `r` is `int(e)` (`e` modulo 2^64), the
entry constraint, the byte capabilities lie inside the address space. `sigPreOk σ fs` checks,
one fact at a time, that these entail each fact of `fs`: the fact's negation, encoded as in
Rel/Arith.lean, together with the signature's constraints (its variables shifted above the
encoding's), is refuted by the Presburger procedure. `sigPre_sound`: then every entry state
the signature admits satisfies the certificate's facts, so the relational theorem's `pre` is
the unary one's (`equiv_of_sig`).
-/
namespace NoCompiler.ISA.RV64.Rel
open NoCompiler.Rel
open NoCompiler.Typed NoCompiler.ISA.RV64.Typed

theorem sigHyps0_holds {T : TokEnv} {ι : Val} {F : TokFp} {s : State} {σ : Sig} (K : Tables)
    (hp : σ.Pre T ι F s) : ∀ p ∈ sigHyps0 σ K, p.holds (ival (entryEnv s) K ι) := by
  obtain ⟨hregs, hpre, hcaps, _, hst, hK⟩ := hp
  have hsh : ∀ c : Constr, (Constr.shift (K.size) c).holds
      (ival (entryEnv s) K ι) ↔ c.holds ι := by
    intro c; unfold Constr.holds; rw [Constr.eval_shift, ival_shift]
  have hsE : ∀ e : IExpr, (IExpr.shift (K.size) e).eval
      (ival (entryEnv s) K ι) = e.eval ι := by
    intro e; rw [IExpr.eval_shift, ival_shift]
  intro p hp
  simp only [sigHyps0, List.mem_cons, List.mem_append, List.mem_filterMap, List.mem_flatMap] at hp
  rcases hp with rfl | (⟨⟨r, e⟩, hre, hpe⟩ | ⟨c, hc, hpc⟩) | hsp
  rotate_left 3
  · cases hj : K.A.idxOf? (Tm.var 2) with
    | none => simp [hj] at hsp
    | some j =>
      simp only [hj, Option.map_some, Option.toList_some, List.mem_singleton] at hsp
      subst hsp
      have hv : ival (entryEnv s) K ι j = ((s.reg Reg.sp).toNat : Int) := by
        simp only [ival, idx_lt hj, if_true, idx_get hj, Tm.W_var, entryEnv, regN]; rfl
      rw [le_ev, IExpr.eval_lit, IExpr.eval_var, hv]; exact_mod_cast hK
  · exact (hsh _).2 hpre
  · cases hj : K.A.idxOf? (Tm.var r.val) with
    | none => rw [hj] at hpe; cases hpe
    | some j =>
      rw [hj] at hpe; cases hpe
      have hv : ival (entryEnv s) K ι j = ((s.reg r).toNat : Int) := by
        simp only [ival, idx_lt hj, if_true, idx_get hj, Tm.W_var, entryEnv, regN, r.isLt, dif_pos]
      have := hregs (r, e) hre
      unfold HasInt at this
      rw [dvd_ev, IExpr.eval_sub, IExpr.eval_var, hv, hsE]
      unfold two64; dsimp only at this ⊢; omega
  · have hv := hcaps c hc
    revert hpc
    split
    · rename_i b hg hk
      intro hpc
      have := hv (by rw [Constr.holds, hg]; rfl)
      rw [hk] at this
      obtain ⟨h1, h2, h3, _⟩ := this
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hpc
      rcases hpc with (rfl | rfl | rfl) | hpc
      · rw [le_ev, IExpr.eval_lit, hsE]; exact h1
      · rw [le_ev, IExpr.eval_lit, hsE]; exact h2
      · rw [le_ev, IExpr.eval_add, IExpr.eval_lit, hsE, hsE]; unfold two64; exact h3
      · split at hpc
        · rename_i hpos
          cases hj : K.A.idxOf? (Tm.var 2) with
          | none => simp [hj] at hpc
          | some j =>
            simp only [hj, Option.map_some, Option.toList_some, List.mem_singleton] at hpc
            subst hpc
            have hv : ival (entryEnv s) K ι j = ((s.reg Reg.sp).toNat : Int) := by
              simp only [ival, idx_lt hj, if_true, idx_get hj, Tm.W_var, entryEnv, regN]; rfl
            have hsep := sep_of_disjoint _ _ σ.stack (s.reg Reg.sp) hpos hK h1 h3 (by
              intro x hx hxs
              apply hst c hc x _ hxs
              refine ⟨b.region ι, ?_, hx⟩
              simp [Cap.regions, hg, hk, Constr.eval])
            unfold sepHyp Constr.holds
            simp only [Constr.eval, Bool.or_eq_true]
            rw [← Constr.holds, ← Constr.holds, ← Constr.holds, le_ev, le_ev, le_ev]
            simp only [IExpr.eval_add, IExpr.eval_sub, IExpr.eval_lit, IExpr.eval_var, hsE, hv]
            omega
        · simp at hpc
    · intro hpc; simp at hpc

theorem sigSepH_holds {T : TokEnv} {ι : Val} {F : TokFp} {s : State} {σ : Sig} (K : Tables)
    (hp : σ.Pre T ι F s) : ∀ p ∈ sigSepH σ K, p.holds (ival (entryEnv s) K ι) := by
  obtain ⟨_, _, hcaps, hsep, _, _⟩ := hp
  have hsE : ∀ e : IExpr, (IExpr.shift (K.size) e).eval
      (ival (entryEnv s) K ι) = e.eval ι := by
    intro e; rw [IExpr.eval_shift, ival_shift]
  intro p hp
  simp only [sigSepH, List.mem_flatMap, List.mem_filterMap, List.mem_range] at hp
  obtain ⟨i, hi, j, hj, hpd⟩ := hp
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at hpd
  simp only at hpd
  split at hpd
  · rename_i hcd
    cases hb : bytesOf σ.entryCaps[i] with
    | none => rw [hb] at hpd; cases hpd
    | some b =>
      cases hb' : bytesOf σ.entryCaps[j] with
      | none => rw [hb, hb'] at hpd; cases hpd
      | some b' =>
        rw [hb, hb'] at hpd; cases hpd
        obtain ⟨hg, hk⟩ := bytesOf_some hb
        obtain ⟨hg', hk'⟩ := bytesOf_some hb'
        have vc := hcaps _ (List.getElem_mem hi)
        have vd := hcaps _ (List.getElem_mem hj)
        unfold Cap.valid at vc vd
        have vc' := vc (by rw [Constr.holds, hg]; rfl)
        have vd' := vd (by rw [Constr.holds, hg']; rfl)
        rw [hk] at vc'; rw [hk'] at vd'
        obtain ⟨c1, c2, c3, _⟩ := vc'
        obtain ⟨d1, d2, d3, _⟩ := vd'
        have hdis := bytes_disjoint _ _ _ _ c1 c3 d1 d3 (by
          intro x hx hx'
          apply hsep i j hi hj hcd.1 hcd.2 x
          · exact ⟨b.region ι, by simp [Cap.regions, hg, hk, Constr.eval], hx⟩
          · exact ⟨b'.region ι, by simp [Cap.regions, hg', hk', Constr.eval], hx'⟩)
        unfold disjC Constr.holds
        simp only [Constr.eval, Bool.or_eq_true]
        rw [← Constr.holds, ← Constr.holds, ← Constr.holds, ← Constr.holds, le_ev, le_ev, le_ev,
          le_ev]
        simp only [IExpr.eval_add, IExpr.eval_lit, hsE]
        omega
  · cases hpd

theorem sigHyps_holds {T : TokEnv} {ι : Val} {F : TokFp} {s : State} {σ : Sig} (K : Tables)
    (hp : σ.Pre T ι F s) : ∀ p ∈ sigHyps σ K, p.holds (ival (entryEnv s) K ι) := by
  intro p h
  rcases List.mem_append.1 h with h | h
  · exact sigHyps0_holds K hp p h
  · exact sigSepH_holds K hp p h

theorem sigEntails_sound {T : TokEnv} {ι : Val} {F : TokFp} {s : State} {σ : Sig} {f : Tm}
    (h : sigEntails σ f = true) (hp : σ.Pre T ι F s) : f.B (entryEnv s) = true := by
  unfold sigEntails at h
  apply Classical.byContradiction; intro hf
  have hl := litOf_B (entryEnv s) (norm f)
  rw [norm_B] at hl
  have := Query.decide_sound h (ival (entryEnv s) (tables [((litOf (norm f)).1, !(litOf (norm f)).2), spLit]) ι)
    (by
      intro p hp'
      rcases List.mem_append.1 hp' with hp' | hp'
      · rcases List.mem_append.1 hp' with hp' | hp'
        · rcases List.mem_append.1 hp' with hp' | hp'
          · exact ranges_holds _ _ p hp'
          · exact exts_holds _ _ p hp'
        · obtain ⟨q, hq, hp'⟩ := List.mem_flatMap.1 hp'
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · refine encF_holds _ _ _ _ ?_ p hp'
            simp only; revert hl hf; cases f.B (entryEnv s) <;> cases (litOf (norm f)).1.B (entryEnv s) <;>
              cases (litOf (norm f)).2 <;> simp
          · exact encF_holds _ _ _ _ (by simp [spLit, evalBr]) p hp'
      · exact sigHyps_holds _ hp p hp')
  simp [Constr.holds, Constr.eval] at this

theorem sigPre_sound {T : TokEnv} {ι : Val} {F : TokFp} {s : State} {σ : Sig} {X : Cert}
    (h : sigPreOk σ X.pre = true) (hp : σ.Pre T ι F s) : X.Pre s :=
  fun f hf => sigEntails_sound (List.all_eq_true.1 h f hf) hp

/-- Each fact is entailed by one of the two signatures (both hold of the same entry state). -/
def sigPreOk2 (σL σR : Sig) (fs : List Tm) : Bool := fs.all fun f => sigEntails σL f || sigEntails σR f

theorem sigPre2_sound {T : TokEnv} {ι ι' : Val} {F F' : TokFp} {s : State} {σL σR : Sig} {X : Cert}
    {eR : Word} (h : sigPreOk2 σL σR X.pre = true) (hpL : σL.Pre T ι F s)
    (hpR : σR.Pre T ι' F' (s.setPc eR)) : X.Pre s := by
  intro f hf
  have := List.all_eq_true.1 h f hf
  rcases Bool.or_eq_true_iff.1 this with h1 | h1
  · exact sigEntails_sound h1 hpL
  · have := sigEntails_sound h1 hpR
    exact this

/-! ## The right signature asks no more than the left one -/

/-- The right function's entry conditions follow from the left one's, with the same valuation
    and footprints: its in-registers are among the left one's, its capabilities are the same, its
    stack is not larger, and its constraint follows from the left one's. (`Sig.Pre` does not
    read the pc, so this holds at the right entry as well.) -/
def sigWeaker (σL σR : Sig) : Bool :=
  σL.entryWeaker σR

theorem stackRegion_mono {s : State} {n m : Nat} (h : n ≤ m) (hm : m ≤ (s.reg Reg.sp).toNat)
    {x : Word} (hx : (NoCompiler.ISA.RV64.Spec.stackRegion s n).mem x) : (NoCompiler.ISA.RV64.Spec.stackRegion s m).mem x := by
  simp only [NoCompiler.ISA.RV64.Spec.stackRegion, Machine.Region.mem] at *
  have hm' : m < 2 ^ 64 := by have := (s.reg Reg.sp).isLt; omega
  have e : x - (s.reg Reg.sp - BitVec.ofNat 64 m) =
      (x - (s.reg Reg.sp - BitVec.ofNat 64 n)) + BitVec.ofNat 64 (m - n) := by
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) h |>.symm] <;> try omega
    · bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := m - n) (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem sigWeaker_sound {T : TokEnv} {ι : Val} {F : TokFp} {s : State} {σL σR : Sig}
    (h : sigWeaker σL σR = true) (hp : σL.Pre T ι F s) (pc : Word) : σR.Pre T ι F (s.setPc pc) := by
  simp only [sigWeaker, Typed.Sig.entryWeaker, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hr, hc⟩, hs⟩, hq⟩ := h
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq'
    have hm : q ∈ σL.inRegs := by simpa using hr q hq'
    simpa using p1 q hm
  · exact Query.decide_sound hq ι (by simpa using p2)
  · rw [hc]; simpa using p3
  · rw [hc]; exact p4
  · rw [hc]; intro c hcm x hx hst
    exact p5 c hcm x hx (stackRegion_mono hs p6 (by simpa [NoCompiler.ISA.RV64.Spec.stackRegion] using hst))
  · simp; omega

/-- **Total equivalence of two typed functions.** Both meet their signatures (the type checker's
    theorem), the relational checker accepts the certificate, and the signatures entail the
    certificate's entry facts. Then from every state the left signature admits (and the right
    one, at its entry), both runs finish, both meet their signatures, and their results are
    observably equal. -/
theorem equiv_of_sig {cL cR : Code} {DL DR : Dom} {eL eR : Word} {T : TokEnv} {σL σR : Sig}
    {X : Cert} (hL : Meets cL DL eL T σL) (hR : Meets cR DR eR T σR)
    (hck : check cL DL eL cR DR eR X = true) (hpre : sigPreOk2 σL σR X.pre = true)
    (hu : X.noUni = true)
    (s : State) (a : Val × TokFp) (b : Val × TokFp) (heL : Entry DL eL s)
    (hpL : σL.Pre T a.1 a.2 s) (heR : Entry DR eR (s.setPc eR)) (hpR : σR.Pre T b.1 b.2 (s.setPc eR)) :
    (∃ sL sR, Run cL DL s sL ∧ Run cR DR (s.setPc eR) sR) ∧
    (∀ sL, Run cL DL s sL → (σL.spec T).Done a s sL) ∧
    (∀ sR, Run cR DR (s.setPc eR) sR → (σR.spec T).Done b (s.setPc eR) sR) ∧
    (∀ sL sR, Run cL DL s sL → Run cR DR (s.setPc eR) sR → X.obs.Eq s sL sR) :=
  equiv_of_meets hL hR (check_sound hck hu) s a b heL hpL heR hpR (sigPre2_sound hpre hpL hpR)

/-- **Total equivalence on the left function's inputs.** When the right signature asks no more
    than the left one (`sigWeaker`), every state the left signature admits is covered: the
    equivalence does not silently assume a stronger precondition of the rewritten function. -/
theorem equiv_of_sig_left {cL cR : Code} {DL DR : Dom} {eL eR : Word} {T : TokEnv} {σL σR : Sig}
    {X : Cert} (hL : Meets cL DL eL T σL) (hR : Meets cR DR eR T σR)
    (hck : check cL DL eL cR DR eR X = true) (hpre : sigPreOk2 σL σR X.pre = true)
    (hw : sigWeaker σL σR = true) (hu : X.noUni = true)
    (s : State) (a : Val × TokFp) (heL : Entry DL eL s) (hpL : σL.Pre T a.1 a.2 s)
    (heR : Entry DR eR (s.setPc eR)) :
    (∃ sL sR, Run cL DL s sL ∧ Run cR DR (s.setPc eR) sR) ∧
    (∀ sL, Run cL DL s sL → (σL.spec T).Done a s sL) ∧
    (∀ sR, Run cR DR (s.setPc eR) sR → (σR.spec T).Done a (s.setPc eR) sR) ∧
    (∀ sL sR, Run cL DL s sL → Run cR DR (s.setPc eR) sR → X.obs.Eq s sL sR) :=
  equiv_of_sig hL hR hck hpre hu s a a heL hpL heR (sigWeaker_sound hw hpL eR)

end NoCompiler.ISA.RV64.Rel
