import NoCompiler.Typed.Soundness.State
import NoCompiler.Typed.Soundness.Address
import NoCompiler.Typed.Checker.Call

open NoCompiler.Logic

/-! Soundness of the ISA-independent parts of the call rule (`Typed/Checker/Call.lean`): what
`Fn.lends` finds is lent from a held capability inside its range (`Fn.lends_spec`, `lend_region`,
`clause_fp`, `clause_sub`), and a register call's cases cover its target (`regCallCases_mem`). -/

namespace NoCompiler.Typed

theorem mem_zipIdx_of {α : Type} {l : List α} {i : Nat} (h : i < l.length) : (l[i], i) ∈ l.zipIdx :=
  List.mem_zipIdx_iff_getElem?.2 (by simp [h])

theorem Fn.lendFrom_spec {S : STy} {b : BytesCap} {c : HCap} (h : Fn.lendFrom S b = some c) :
    c ∈ S.caps ∧ S.ent c.cap.guard = true ∧ ∃ hb, c.cap.kind = .bytes hb ∧
      (b.mode = .ro ∨ hb.mode = .rw) ∧
      S.ent (.and (.le hb.base b.base) (.and (.le (b.base.add b.len) (hb.base.add hb.len))
        (.le (.lit 0) b.len))) = true := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true] at hp
  obtain ⟨hg, hk⟩ := hp
  split at hk
  · rename_i hb hkb
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hk
    exact ⟨hm, hg, hb, hkb, hk.1.1, hk.1.2⟩
  · cases hk

/-- A `heap` clause is lent from a held `heap` capability with the same range. -/
theorem Fn.lendFrom_heap {S : STy} {b : BytesCap} {c : HCap} (h : Fn.lendFrom S b = some c)
    (hh : b.heap = true) : ∃ hb, c.cap.kind = .bytes hb ∧ hb.heap = true ∧
      S.ent (.and (.eq hb.base b.base) (.eq hb.len b.len)) = true := by
  have hp := List.find?_some h
  simp only [Bool.and_eq_true] at hp
  obtain ⟨-, hk⟩ := hp
  split at hk
  · rename_i hb hkb
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', hh] at hk
    obtain ⟨-, hk⟩ := hk
    rcases hk with h | ⟨h1, h2⟩
    · cases h
    · exact ⟨hb, hkb, h1, h2⟩
  · cases hk

theorem Fn.lends_spec {S : STy} {g : Sig} {θ : Subst} {ls : List (BytesCap × HCap)}
    (h : Fn.lends S g θ = some ls) : ls.length = g.entryCaps.length ∧
      ∀ i (hi : i < g.entryCaps.length) (hl : i < ls.length),
        (∃ x, g.entryCaps[i].kind = .bytes x ∧
          ls[i].1 = { x with base := x.base.subst θ, len := x.len.subst θ } ∧
          Fn.lendFrom S ls[i].1 = some ls[i].2) ∨
        (∃ t, g.entryCaps[i].kind = .token t ∧ ls[i].1 = Fn.tokSlot ∧ Fn.lendTok S t = some ls[i].2) := by
  obtain ⟨hlen, hget⟩ := mapM_some h
  refine ⟨hlen, fun i hi hl => ?_⟩
  have := hget i hi hl
  split at this
  · rename_i x hx
    left
    dsimp only at this
    cases hc : Fn.lendFrom S { x with base := x.base.subst θ, len := x.len.subst θ } with
    | none => rw [hc] at this; cases this
    | some c =>
      rw [hc] at this
      dsimp only [Option.bind] at this
      split at this
      · simp only [Option.some.injEq] at this
        rw [← this]
        exact ⟨x, hx, rfl, hc⟩
      · cases this
  · rename_i t ht
    right
    simp only [Option.map_eq_some_iff] at this
    obtain ⟨c, hc, he⟩ := this
    rw [← he]
    exact ⟨t, ht, rfl, hc⟩

theorem Fn.lends_fields {S : STy} {g : Sig} {θ : Subst} {ls : List (BytesCap × HCap)}
    (h : Fn.lends S g θ = some ls) (i : Nat) (hi : i < g.entryCaps.length) (hl : i < ls.length) :
    Fn.fieldsLent S θ ls[i].1 ls[i].2 = true := by
  obtain ⟨-, hget⟩ := mapM_some h
  have := hget i hi hl
  split at this
  · rename_i x hx
    dsimp only at this
    cases hc : Fn.lendFrom S { x with base := x.base.subst θ, len := x.len.subst θ } with
    | none => rw [hc] at this; cases this
    | some c =>
      rw [hc] at this
      dsimp only [Option.bind] at this
      split at this
      · rename_i hf
        simp only [Option.some.injEq] at this
        rw [← this]; exact hf
      · cases this
  · simp only [Option.map_eq_some_iff] at this
    obtain ⟨c, -, he⟩ := this
    rw [← he]; rfl

/-- A lent clause's range lies in the held capability's, and is a valid range. -/
theorem lend_region {T : TokEnv} {ι : Val} {F : TokFp} {S : STy} {b : BytesCap} {c : HCap} {m : Word → Byte}
    (hh : ∀ p ∈ S.hyps, p.holds ι) (hv : c.cap.valid T ι F m) (hl : Fn.lendFrom S b = some c) :
    ∃ hb, c.cap.kind = .bytes hb ∧ (b.mode = .ro ∨ hb.mode = .rw) ∧ c.cap.guard.eval ι = true ∧
      0 ≤ b.base.eval ι ∧ 0 ≤ b.len.eval ι ∧ b.base.eval ι + b.len.eval ι ≤ 2 ^ 64 ∧
      ∀ x, (b.region ι).mem x → c.cap.fp ι F x := by
  obtain ⟨-, hg, hb, hk, hmode, hin⟩ := Fn.lendFrom_spec hl
  have hg := STy.ent_sound hg hh
  have hin := STy.ent_sound hin hh
  simp only [Constr.holds, Constr.eval, Bool.and_eq_true, decide_eq_true_eq, IExpr.eval_add,
    IExpr.eval_lit] at hin
  have hv := hv hg
  rw [hk] at hv
  obtain ⟨v0, v1, v2, -⟩ := hv
  have hg' : c.cap.guard.eval ι = true := hg
  refine ⟨hb, hk, hmode, hg', by omega, by omega, by omega, fun x hx => ?_⟩
  unfold Cap.fp Cap.regions
  rw [if_pos hg', hk]
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  rw [region_mem_iff (by omega) (by omega) (by omega)] at hx
  rw [region_mem_iff v0 v1 v2]
  omega

theorem Fn.lendTok_spec {S : STy} {t : String} {c : HCap} (h : Fn.lendTok S t = some c) :
    c ∈ S.caps ∧ c.cap.kind = .token t ∧ c.cap.guard = .tt := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hm, hp.1, hp.2⟩

/-- A token clause is lent from the held token of the same name. -/
theorem Fn.lends_tok {S : STy} {g : Sig} {θ : Subst} {ls : List (BytesCap × HCap)}
    (h : Fn.lends S g θ = some ls) (i : Nat) (hi : i < g.entryCaps.length) (hl : i < ls.length)
    {t : String} (ht : g.entryCaps[i].kind = .token t) :
    ls[i].1 = Fn.tokSlot ∧ Fn.lendTok S t = some ls[i].2 := by
  obtain ⟨-, hget⟩ := mapM_some h
  have := hget i hi hl
  rw [ht] at this
  simp only [Option.map_eq_some_iff] at this
  obtain ⟨c, hc, he⟩ := this
  rw [← he]; exact ⟨rfl, hc⟩

/-- A token's footprint is its name's regions under `F`, when unguarded. -/
theorem Cap.fp_token {c : Cap} {t : String} (hk : c.kind = .token t) (hg : c.guard = .tt)
    (ι : Val) (F : TokFp) (x : Word) : c.fp ι F x ↔ ∃ r ∈ F t, r.mem x :=
  Typed.CapW.fp_token hk hg ι F x

/-- A word whose type is a constant is that constant. -/
theorem ofInt_const_eq {ι : Val} {w : Word} {e : IExpr} (h : HasInt ι w e)
    (hnil : e.terms.isEmpty = true) : BitVec.ofInt 64 e.const = w := by
  unfold HasInt at h
  rw [IExpr.eval_of_terms_nil hnil] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have := w.isLt
  have e1 : (w.toNat : Int) % 2 ^ 64 = w.toNat := Int.emod_eq_of_lt (by omega) (by omega)
  have e2 : e.const % ((2 ^ 64 : Nat) : Int) = e.const % 2 ^ 64 := by norm_cast
  rw [e2, ← h, e1]; simp

/-- A word satisfying the case disjunction is one of the enumerated words. -/
theorem regCallCases_mem {ι : Val} {w : Word} {e : IExpr} {xs : List Word}
    (ht : HasInt ι w e) (h : (Fn.regCallCases e xs).holds ι) : w ∈ xs := by
  induction xs with
  | nil => simp [Fn.regCallCases, Constr.holds, Constr.eval, IExpr.eval_lit] at h
  | cons base rest ih =>
    simp only [Fn.regCallCases, List.foldr_cons, Constr.holds, Constr.eval,
      Bool.or_eq_true] at h
    rcases h with he | he
    · have hm : (e.eval ι - (IExpr.lit base.toNat).eval ι) % 2 ^ 64 = 0 := by
        simp only [Constr.eqMod, Constr.eval, decide_eq_true_eq, IExpr.eval_sub] at he
        exact_mod_cast he
      have hx := ofInt_const_eq (ht.congr hm) (by rfl : (IExpr.lit base.toNat).terms.isEmpty = true)
      have hbase : BitVec.ofInt 64 (base.toNat : Int) = base := by
        apply BitVec.eq_of_toNat_eq
        have hrange : (base.toNat : Int) < 2 ^ 64 := by exact_mod_cast base.isLt
        have ht := toNat_ofInt_of (a := (base.toNat : Int)) (by omega) hrange
        exact_mod_cast ht
      rw [IExpr.lit] at hx
      simp only at hx
      have heq : w = base := hx.symm.trans hbase
      exact heq.symm ▸ List.Mem.head _
    · exact .tail _ (ih he)

end NoCompiler.Typed
