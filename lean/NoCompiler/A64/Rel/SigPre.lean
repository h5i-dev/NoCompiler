import NoCompiler.A64.Rel.Main
import NoCompiler.Rel.SigPre
import NoCompiler.Rel.InferTyped

/-
The certificate's entry facts from two AArch64 signatures (Rel/SigPre.lean's procedure; sp is
register 31 here, and the signature's meaning is `A64.Sig.Pre`).

`sigEntails σ f`: the signature's constraints (entry constraint, in-registers, the bounds of the
byte capabilities, that they miss the stack below sp, that a writable one misses every other one)
entail the fact `f` over the entry registers, decided by the Presburger procedure.
`sigPre2_sound`: every entry state both signatures admit satisfies the certificate's facts, so
`equiv_of_sig` (total equivalence) has only the two signatures' entry conditions as hypotheses.
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel NoCompiler.Typed

abbrev spVar : Tm := .var 31

/-- Rel/SigPre.lean's `sigHyps0`, sp = register 31. -/
def sigHyps0 (σ : Typed.Sig) (K : Tables) : List Constr :=
  let n := K.size
  let regs := σ.inRegs.filterMap fun (r, e) =>
    (K.A.idxOf? (Tm.var r.val)).map fun j => cDvd ((IExpr.var j).sub (IExpr.shift n e))
  let caps := σ.entryCaps.flatMap fun c =>
    match c.guard, c.kind with
    | .tt, .bytes b =>
      [cLe (.lit 0) (IExpr.shift n b.base), cLe (.lit 0) (IExpr.shift n b.len),
        cLe ((IExpr.shift n b.base).add (IExpr.shift n b.len)) (.lit two64)] ++
      (if 0 < σ.stack then ((K.A.idxOf? spVar).map fun j => sepHyp n j σ.stack b).toList else [])
    | _, _ => []
  let spOk := ((K.A.idxOf? spVar).map fun j => cLe (.lit σ.stack) (.var j)).toList
  Constr.shift n σ.pre :: (regs ++ caps ++ spOk)

def sigHyps (σ : Typed.Sig) (K : Tables) : List Constr := sigHyps0 σ K ++ sigSepH σ K

def spLit : Tm × Bool := (.br .beq spVar spVar, true)

def sigEntails (σ : Typed.Sig) (f : Tm) : Bool :=
  let l := litOf (norm f)
  let L := [(l.1, !l.2), spLit]
  let K := tables L
  Query.decide ⟨ranges K ++ exts K ++ L.flatMap (fun q => encF K q.1 q.2) ++ sigHyps σ K, .ff⟩

def sigPreOk2 (σL σR : Typed.Sig) (fs : List Tm) : Bool :=
  fs.all fun f => sigEntails σL f || sigEntails σR f

abbrev entryEnv (s : Arm64.State) : Env := Rel.Gen.entryEnv (M := mach) s

theorem entry_var (s : Arm64.State) (r : NoCompiler.Reg) :
    (Tm.var r.val).W (entryEnv s) = A64.reg s r := by
  simp [entryEnv, Rel.Gen.entryEnv, Rel.Gen.regN, mach, regN_reg, r.isLt]

theorem sigHyps0_holds {T : TokEnv} {ι : Val} {F : TokFp} {s : Arm64.State} {σ : Typed.Sig}
    (K : Tables) (hp : Sig.Pre σ T ι F s) : ∀ p ∈ sigHyps0 σ K, p.holds (ival (entryEnv s) K ι) := by
  obtain ⟨hregs, hpre, hcaps, _, hst, hK⟩ := hp
  have hsh : ∀ c : Constr, (Constr.shift (K.size) c).holds
      (ival (entryEnv s) K ι) ↔ c.holds ι := by
    intro c; unfold Constr.holds; rw [Constr.eval_shift, ival_shift]
  have hsE : ∀ e : IExpr, (IExpr.shift (K.size) e).eval
      (ival (entryEnv s) K ι) = e.eval ι := by
    intro e; rw [IExpr.eval_shift, ival_shift]
  have hspv : ∀ j, K.A.idxOf? spVar = some j →
      ival (entryEnv s) K ι j = ((A64.reg s Reg.sp).toNat : Int) := by
    intro j hj
    simp only [ival, idx_lt hj, if_true, idx_get hj]
    rw [show spVar = Tm.var (Reg.sp : NoCompiler.Reg).val from rfl, entry_var]
  intro p hp
  simp only [sigHyps0, List.mem_cons, List.mem_append, List.mem_filterMap, List.mem_flatMap] at hp
  rcases hp with rfl | (⟨⟨r, e⟩, hre, hpe⟩ | ⟨c, hc, hpc⟩) | hsp
  rotate_left 3
  · cases hj : K.A.idxOf? spVar with
    | none => simp [hj] at hsp
    | some j =>
      simp only [hj, Option.map_some, Option.toList_some, List.mem_singleton] at hsp
      subst hsp
      rw [le_ev, IExpr.eval_lit, IExpr.eval_var, hspv j hj]; exact_mod_cast hK
  · exact (hsh _).2 hpre
  · cases hj : K.A.idxOf? (Tm.var r.val) with
    | none => rw [hj] at hpe; cases hpe
    | some j =>
      rw [hj] at hpe; cases hpe
      have hv : ival (entryEnv s) K ι j = ((A64.reg s r).toNat : Int) := by
        simp only [ival, idx_lt hj, if_true, idx_get hj]; rw [entry_var]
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
          cases hj : K.A.idxOf? spVar with
          | none => simp [hj] at hpc
          | some j =>
            simp only [hj, Option.map_some, Option.toList_some, List.mem_singleton] at hpc
            subst hpc
            have hsep := sep_of_disjoint _ _ σ.stack (A64.reg s Reg.sp) hpos hK h1 h3 (by
              intro x hx hxs
              apply hst c hc x _ hxs
              refine ⟨b.region ι, ?_, hx⟩
              simp [Cap.regions, hg, hk, Constr.eval])
            unfold sepHyp Constr.holds
            simp only [Constr.eval, Bool.or_eq_true]
            rw [← Constr.holds, ← Constr.holds, ← Constr.holds, le_ev, le_ev, le_ev]
            simp only [IExpr.eval_add, IExpr.eval_sub, IExpr.eval_lit, IExpr.eval_var, hsE, hspv j hj]
            omega
        · simp at hpc
    · intro hpc; simp at hpc

theorem sigSepH_holds {T : TokEnv} {ι : Val} {F : TokFp} {s : Arm64.State} {σ : Typed.Sig}
    (K : Tables) (hp : Sig.Pre σ T ι F s) : ∀ p ∈ sigSepH σ K, p.holds (ival (entryEnv s) K ι) := by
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

theorem sigEntails_sound {T : TokEnv} {ι : Val} {F : TokFp} {s : Arm64.State} {σ : Typed.Sig}
    {f : Tm} (h : sigEntails σ f = true) (hp : Sig.Pre σ T ι F s) : f.B (entryEnv s) = true := by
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
      · rcases List.mem_append.1 hp' with hp' | hp'
        · exact sigHyps0_holds _ hp p hp'
        · exact sigSepH_holds _ hp p hp')
  simp [Constr.holds, Constr.eval] at this

theorem sigPre2_sound {T : TokEnv} {ι ι' : Val} {F F' : TokFp} {s : Arm64.State}
    {σL σR : Typed.Sig} {X : Rel.Cert} {eR : Word} (h : sigPreOk2 σL σR X.pre = true)
    (hpL : Sig.Pre σL T ι F s) (hpR : Sig.Pre σR T ι' F' (s.setPC eR)) : Pre X s := by
  intro f hf
  have := List.all_eq_true.1 h f hf
  rcases Bool.or_eq_true_iff.1 this with h1 | h1
  · exact sigEntails_sound h1 hpL
  · exact sigEntails_sound h1 hpR

/-- **Total equivalence of two typed AArch64 functions.** Both meet their signatures (the type
    checker's theorem, `A64.Fn.check_sound`), the relational checker accepts the certificate,
    and the signatures entail its entry facts. Then from every state both signatures admit, both
    runs finish, both meet their signatures, and what the caller observes is equal. -/
theorem equiv_of_sig {cL cR : Code} {DL DR : Dom} {eL eR : Word} {T : TokEnv} {σL σR : Typed.Sig}
    {X : Rel.Cert} (hL : Meets cL DL eL T σL) (hR : Meets cR DR eR T σR)
    (hpe : PartialEquiv cL DL eL cR DR eR (Pre X) (obsOf X))
    (hpre : sigPreOk2 σL σR X.pre = true)
    (s : Arm64.State) (a b : Val × TokFp)
    (heL : Entry DL eL s) (hpL : (Sig.spec σL T).pre a s)
    (hmL : Mapped ((Sig.spec σL T).perm a s) s.mem)
    (heR : Entry DR eR (s.setPC eR)) (hpR : (Sig.spec σR T).pre b (s.setPC eR))
    (hmR : Mapped ((Sig.spec σR T).perm b (s.setPC eR)) (s.setPC eR).mem) :
    (∃ sL sR, Run cL DL s sL ∧ Run cR DR (s.setPC eR) sR) ∧
    (∀ sL, Run cL DL s sL → (Sig.spec σL T).Done a s sL) ∧
    (∀ sR, Run cR DR (s.setPC eR) sR → (Sig.spec σR T).Done b (s.setPC eR) sR) ∧
    (∀ sL sR, Run cL DL s sL → Run cR DR (s.setPC eR) sR → (obsOf X).Eq s sL sR) :=
  equiv_of_meets hL hR hpe s a b heL hpL hmL heR hpR hmR (sigPre2_sound hpre hpL hpR)

/-! ## Entry facts a signature implies (untrusted: proposals, each re-checked by `sigEntails`) -/

def sigBounds0 (σ : Typed.Sig) : List Tm :=
  σ.inRegs.flatMap fun (r, _) =>
    let le := fun (j : Nat) => Tm.bnot (.br .bltu (.lit (BitVec.ofNat 64 (2 ^ j))) (.var r.val))
    let lt := fun (j : Nat) => Tm.br .bltu (.var r.val) (.lit (BitVec.ofNat 64 (2 ^ j)))
    (((List.range 64).find? fun j => sigEntails σ (le j)).map le).toList ++
      (((List.range 64).find? fun j => sigEntails σ (lt j)).map lt).toList

def sigSeps (σ : Typed.Sig) : List Tm :=
  σ.entryCaps.flatMap fun c =>
    match c.guard, c.kind with
    | .tt, .bytes b =>
      match iexprTm σ b.base, iexprTm σ b.len with
      | some base, some len =>
        let e := Tm.rop .add base len
        let sp := spVar
        let lo := Tm.rop .add sp (.lit (-(BitVec.ofNat 64 σ.stack)))
        let sep : Tm := .ite (.br .beq len (.lit 0)) (.blit true)
          (.ite (.br .bltu (.rop .add e (.lit (-1))) lo) (.blit true) (.bnot (.br .bltu base sp)))
        let nowrap : Tm := .ite (.br .beq len (.lit 0)) (.blit true)
          (.bnot (.br .bltu (.rop .add e (.lit (-1))) base))
        let spOk : Tm := .bnot (.br .bltu sp (.lit (BitVec.ofNat 64 σ.stack)))
        ([nowrap] ++ if 0 < σ.stack then [sep, spOk] else []).filter (sigEntails σ ·)
      | _, _ => []
    | _, _ => []

def sigAligns (σ : Typed.Sig) : List Tm :=
  σ.inRegs.filterMap fun (r, _) =>
    [3, 2, 1].findSome? fun j =>
      let t := Tm.br .beq (.rop .and (.var r.val) (.lit (BitVec.ofNat 64 (2 ^ j - 1)))) (.lit 0)
      if sigEntails σ t then some t else none

def sigCapSeps (σ : Typed.Sig) : List Tm :=
  let tm := fun (e : IExpr) => iexprTm σ e
  let bs := capTms tm σ.entryCaps
  (bs.zipIdx.flatMap fun ((ex, b, l), i) => bs.zipIdx.filterMap fun ((_, b', l'), j) =>
    if i != j && ex then some (disjRangeT b l b' l') else none).filter (sigEntails σ)

def sigBounds (σ : Typed.Sig) : List Tm :=
  sigBounds0 σ ++ sigSeps σ ++ sigAligns σ ++ sigCapSeps σ

end NoCompiler.A64.Rel
