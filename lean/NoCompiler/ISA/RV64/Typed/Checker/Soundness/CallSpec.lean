import NoCompiler.Typed.Soundness.Call
import NoCompiler.ISA.RV64.Typed.Checker.Soundness.Frame.Basic
open NoCompiler.ISA.RV64

open NoCompiler.Logic

/-
Calls (Lemma 8): what the call rule's checks say: callee signatures, lent clauses, their ranges.
-/
namespace NoCompiler.ISA.RV64.Typed
open NoCompiler.Typed NoCompiler.ISA.RV64.Typed

variable {f : Fn} {T : TokEnv} {P : Perm} {s0 : State} {ι0 : Val}

/-- What `calleeOk` says about a callee's signature. -/
structure CalleeSpec (g : Sig) : Prop where
  params : g.params.Nodup
  clauses : ∀ c ∈ g.entryCaps, c.guard = .tt
  tokNodup : g.tokNames.Nodup
  inRegs : ∀ p ∈ g.inRegs, p.1 ≠ 1
  outRegs : ∀ p ∈ g.outRegs, p.1 ∉ preservedRegs
  inScoped : ∀ p ∈ g.inRegs, ∀ x ∈ p.2.vars, x ∈ g.params
  preScoped : ∀ x ∈ g.pre.vars, x ∈ g.params
  outScoped : ∀ p ∈ g.outRegs, ∀ x ∈ p.2.vars, x ∈ g.params ∨ x ∈ g.outVars
  postScoped : ∀ x ∈ g.post.vars, x ∈ g.params ∨ x ∈ g.outVars
  outNodup : g.outVars.Nodup
  outApart : ∀ y ∈ g.outVars, y ∉ g.params
  takeScoped : ∀ c ∈ g.take, ∀ y ∈ c.vars, y ∈ g.params
  borrowExitScoped : ∀ b ∈ g.borrow, ∀ y ∈ b.exitCap.vars, y ∈ g.params ∨ y ∈ g.outVars
  giveKind : ∀ c ∈ g.give, (∃ x, c.kind = .bytes x ∧ (x.heap = true → heapTok ∈ g.tokNames)) ∨
    ∃ t, c.kind = .token t
  giveScoped : ∀ c ∈ g.give, ∀ y ∈ c.vars, y ∈ g.params ∨ y ∈ g.outVars

theorem Fn.calleeOk_spec {g : Sig} (h : Fn.calleeOk g = true) : CalleeSpec g := by
  unfold Fn.calleeOk Fn.Sig.scoped at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff, beq_iff_eq, decide_eq_true_eq,
    Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  simp only [and_assoc] at h
  obtain ⟨hin, hpre, hborrow, hout, hpost, hond, hoap, hpnd, hcl, htn, hir, hor, htk, hgv⟩ := h
  refine ⟨hpnd, hcl, htn, hir, fun p hp => by simpa using hor p hp, hin, hpre, hout, hpost,
    hond, fun y hy => by simpa using hoap y hy, fun c hc y hy => by simpa using htk c hc y hy, ?_, ?_,
    fun c hc y hy => by simpa using (hgv c hc).2 y hy⟩
  · intro b hb x hx
    obtain ⟨hg, hkind⟩ := hborrow b hb
    cases hk : b.cap.kind with
    | bytes bytes =>
      simp only [hk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
        Bool.or_eq_true, List.mem_append] at hkind
      simp only [Borrow.exitCap, Cap.vars, hk, List.mem_append] at hx
      rcases hx with hx | (hx | hx) | hx
      · exact .inl (hg x hx)
      · exact .inl (hkind.1 x (by simp [hx]))
      · exact .inl (hkind.1 x (by simp [hx]))
      · exact hkind.2 x hx
    | token t =>
      simp only [Borrow.exitCap, Cap.vars, hk, List.append_nil] at hx
      exact .inl (hg x hx)
  · intro c hc
    obtain ⟨hk, -⟩ := hgv c hc
    split at hk
    · rename_i x hx
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff,
        List.contains_iff_mem] at hk
      refine .inl ⟨x, hx, fun hh => ?_⟩
      rcases hk with h | h
      · rw [hh] at h; cases h
      · exact h
    · rename_i t ht; exact .inr ⟨t, ht⟩

/-- `sp` inside the function: its value and alignment. -/
theorem Inv.sp_toNat (hst : f.StructSpec) {S : STy} {s : State} {ι : Val} {Ft : TokFp}
    (hI : Inv f T P s0 ι0 S s ι Ft) :
    (s.reg Reg.sp).toNat = (s0.reg Reg.sp).toNat - S.depth ∧ S.depth ≤ f.sig.stack ∧
      S.depth % 16 = 0 := by
  have hK := hI.stackLe
  have hdep : S.depth ≤ f.sig.stack ∧ S.depth % 16 = 0 := by
    rcases hI.depth with h | ⟨Fr, hfr, hd, -⟩ | ⟨Fr, hfr, hd, hp0, -⟩
    · rw [h]; omega
    · have hg := f.frame_geom hst.frameDecl hfr
      rw [hd]; exact ⟨hg.sizeLe, hg.size16⟩
    · have hg := f.frame_geom hst.frameDecl hfr
      have := hg.pre; have := hg.sizeLe
      rw [hd]; omega
  refine ⟨?_, hdep⟩
  rw [hI.sp]
  have := below_sp_toNat (s0.reg Reg.sp) S.depth 0 (by omega) (by have := (s0.reg Reg.sp).isLt; omega)
  simpa using this

/-- No held capability meets a callee's stack region (it lies below the caller's `sp`). -/
theorem Fn.caps_miss_stack (hst : f.StructSpec) {S : STy} {s : State} {ι : Val} {Ft : TokFp}
    (hI : Inv f T P s0 ι0 S s ι Ft) {s1 : State} (hregs : ∀ r : Reg, r ≠ 1 → s1.reg r = s.reg r)
    {n : Nat} (hstk : S.depth + n ≤ f.sig.stack) :
    ∀ c ∈ S.caps, ∀ x, c.cap.fp ι Ft x → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s1 n).mem x := by
  have hspn := hI.sp_toNat hst
  have hK := hI.stackLe
  have hsp1 : (s1.reg Reg.sp).toNat = (s0.reg Reg.sp).toNat - S.depth := by
    rw [hregs _ (by decide)]; exact hspn.1
  intro c hc x hx hm
  rw [stack_mem_iff s1 n (by omega) x, hsp1] at hm
  have h0 : (NoCompiler.ISA.RV64.Spec.stackRegion s0 f.sig.stack).mem x := (stack_mem_iff s0 _ hK x).2 ⟨by omega, by omega⟩
  obtain ⟨Fr, hfr, hd, hF0, -⟩ := hI.stack c hc x hx h0
  have hg := f.frame_geom hst.frameDecl hfr
  have hF0' : Fr.size ≠ 0 := hd ▸ hF0
  have h2 := (inFrame_iff hfr hF0' s0 (by have := hg.sizeLe; omega) hg.addr x).1
    (by rw [← hd]; exact hI.stack c hc x hx h0)
  rw [← hd] at h2
  omega

/-- The clause `i` of a callee, as a capability under the callee's valuation, has the footprint
    of its instantiated range, which lies in the held capability it is lent from. -/
theorem clause_fp {ι : Val} {F : TokFp} {S : STy} {g : Sig} {θ : Subst}
    {ls : List (BytesCap × HCap)} (hok : CalleeSpec g) (hls : Fn.lends S g θ = some ls)
    {i : Nat} (hi : i < g.entryCaps.length) (hl : i < ls.length) {xb0 : BytesCap}
    (hk0 : g.entryCaps[i].kind = .bytes xb0) (x : Word) :
    g.entryCaps[i].fp (IExpr.upd ι θ) F x ↔ (ls[i].1.region ι).mem x := by
  obtain ⟨-, hget⟩ := Fn.lends_spec hls
  obtain ⟨xb, hk, he, -⟩ := (hget i hi hl).resolve_right (fun ⟨t, ht, _⟩ => by rw [hk0] at ht; cases ht)
  have hg := hok.clauses _ (List.getElem_mem hi)
  unfold Cap.fp Cap.regions
  rw [hg, he, hk]
  simp [Constr.eval, BytesCap.region]

/-- A clause's footprint at the callee lies in the held capability's it is lent from. -/
theorem clause_sub {T : TokEnv} {ι : Val} {F : TokFp} {S : STy} {g : Sig} {θ : Subst}
    {ls : List (BytesCap × HCap)} (hok : CalleeSpec g) (hls : Fn.lends S g θ = some ls)
    {m : Word → Byte} (hh : ∀ p ∈ S.hyps, p.holds ι) (hv : ∀ c ∈ S.caps, c.cap.valid T ι F m)
    {i : Nat} (hi : i < g.entryCaps.length) (hl : i < ls.length) (x : Word) :
    g.entryCaps[i].fp (IExpr.upd ι θ) F x → ls[i].2.cap.fp ι F x := by
  intro hx
  have hgt := hok.clauses _ (List.getElem_mem hi)
  cases hk : g.entryCaps[i].kind with
  | token t =>
    obtain ⟨-, hc⟩ := Fn.lends_tok hls i hi hl hk
    obtain ⟨-, hkc, hgc⟩ := Fn.lendTok_spec hc
    exact (Cap.fp_token hkc hgc ι F x).2 ((Cap.fp_token hk hgt _ F x).1 hx)
  | bytes xb =>
    obtain ⟨-, hget⟩ := Fn.lends_spec hls
    rcases hget i hi hl with ⟨xb', hk', -, hlf⟩ | ⟨t, hkt, -⟩
    · obtain ⟨hm, -⟩ := Fn.lendFrom_spec hlf
      obtain ⟨-, -, -, -, -, -, -, hfp⟩ := lend_region hh (hv _ hm) hlf
      exact hfp x ((clause_fp hok hls hi hl hk x).1 hx)
    · rw [hk] at hkt; cases hkt

end NoCompiler.ISA.RV64.Typed
