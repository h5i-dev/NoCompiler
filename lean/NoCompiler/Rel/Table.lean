import NoCompiler.Rel.SoundExplore

/-!
# Constant tables

A run that compared a region of memory with constants knows the region's contents: the
fact `tbl T op k mask m a` says that for every `j < T.length` the load `op` from memory `m` at
`a + k·j`, masked by `mask`, is `T[j]` (the S-box, CRC or other table a run-time check read).
Two uses:

* **Proving the fact** (`tblProve`): one comparison per entry, each decided under the path by
  the underlying procedure (a run-time check that compared every entry with a constant leaves
  exactly those comparisons on its path). `decT dec` adds this to a decision procedure `dec`
  (`decT_sound`), so a certificate can carry the fact at a cut and the run-time check need not
  be repeated in later segments.
* **Reading the table** (`tblAt`): a load at `a + k·i` (one atom `i`, or a constant offset),
  with the path showing `i < T.length`, has masked value `T[i]` (`tblAt_sound`). When the mask
  keeps every bit the load produces (`fullMask`), the load itself is the table entry: `tblLd`
  rewrites it to `tab T i` (`tblLd_sound`), which is what the relational checker's load
  simplifier does.

Nothing here knows what the table is; rules that identify an entry with an operation (e.g. a
CRC byte step) check `T` by evaluation.
-/
namespace NoCompiler.Rel

/-! ## Reading a table -/

/-- `a - a0 = k * i`: the index `i` (an atom, or a literal for a constant offset) of a
    stride-`k` access at `a` into a table at `a0`. -/
def strideIdx (k : Nat) (a a0 : Tm) : Option Tm :=
  let d := (lin a).sub (lin a0)
  match d.ts with
  | [] => if k ≠ 0 ∧ d.c.toNat % k = 0 ∧ d.c.toNat < 2 ^ 64 then some (.lit (BitVec.ofNat 64 (d.c.toNat / k)))
          else none
  | [(c, i)] => if d.c = 0 ∧ c = BitVec.ofNat 64 k ∧ i.isW then some i else none
  | _ => none

/-- `i < n` under the path. -/
def idxLt (dec : Path → Tm → Option Bool) (P : Path) (i : Tm) (n : Nat) : Bool :=
  decide (n < 2 ^ 64) && dec P (norm (.br .bltu i (.lit (BitVec.ofNat 64 n)))) == some true

/-- A table fact on the path that covers the load `op` from `m` at `a`: the table, the index,
    the mask. -/
def tblAt (dec : Path → Tm → Option Bool) (P : Path) (op : LdOp) (m a : Tm) :
    Option (List Word × Tm × Word) :=
  P.findSome? fun q =>
    match q with
    | (.tbl T op' k msk m' a0, true) =>
      if op' = op ∧ m' = m then
        match strideIdx k a a0 with
        | some i => if idxLt dec P i T.length then some (T, i, msk) else none
        | none => none
      else none
    | _ => none

/-- The mask keeps every bit of the load. -/
def fullMask (_ : LdOp) (m : Word) : Bool := m == ~~~0

/-- The load as a table entry, when a table fact with a full mask covers it. -/
def tblLd (dec : Path → Tm → Option Bool) (P : Path) (op : LdOp) (m a : Tm) : Option Tm :=
  match tblAt dec P op m a with
  | some (T, i, msk) => if fullMask op msk then some (.tab T i) else none
  | none => none

/-- Under the mask `c`: the loads of a bitwise tree (`and`, `or`, `xor`) whose masked bits a
    table fact fixes (its mask keeps every bit of `c`) become table entries. A 32-bit view of a
    64-bit table word (`and (xor (ld …) …) 0xffffffff`) reads the table this way. -/
def maskTab (dec : Path → Tm → Option Bool) (P : Path) (c : Word) : Tm → Tm
  | .rop .xor a b => .rop .xor (maskTab dec P c a) (maskTab dec P c b)
  | .rop .or a b => .rop .or (maskTab dec P c a) (maskTab dec P c b)
  | .rop .and a b => .rop .and (maskTab dec P c a) (maskTab dec P c b)
  | .ld op m a =>
    match tblAt dec P op m a with
    | some (T, i, msk) => if c &&& ~~~msk == 0 then .tab T i else .ld op m a
    | none => .ld op m a
  | t => t

/-- The operands of `and x y` with the table reads of the masked one done (`maskTab`). -/
def maskAnd (dec : Path → Tm → Option Bool) (P : Path) (x y : Tm) : Tm × Tm :=
  match x, y with
  | x, .lit c => (maskTab dec P c x, .lit c)
  | .lit c, y => (.lit c, maskTab dec P c y)
  | x, y => (x, y)

/-! ## Proving a table fact -/

/-- Entry `j` of the fact, as one comparison. -/
def tblEntry (T : List Word) (op : LdOp) (k : Nat) (msk : Word) (m a : Tm) (j : Nat) : Tm :=
  .br .beq (.rop .and (.ld op m (.rop .add a (.lit (BitVec.ofNat 64 (k * j))))) (.lit msk))
    (.lit (T.getD j 0))

/-- Every entry of the fact, decided under the path. -/
def tblProve (dec : Path → Tm → Option Bool) (P : Path) : Tm → Bool
  | .tbl T op k msk m a =>
    (List.range T.length).all fun j => dec P (norm (tblEntry T op k msk m a j)) == some true
  | _ => false

/-- `dec`, and table facts proved entry by entry. -/
def decT (dec : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option Bool :=
  match dec P c with
  | some b => some b
  | none => if tblProve dec P c then some true else none

/-! ## Soundness -/

section
variable {ρ : Env}

theorem tbl_B (T : List Word) (op : LdOp) (k : Nat) (msk : Word) (m a : Tm) :
    (Tm.tbl T op k msk m a).B ρ = true ↔
      ∀ j, j < T.length → loadVal op (m.M ρ) (a.W ρ + BitVec.ofNat 64 (k * j)) &&& msk = T.getD j 0 := by
  simp [Tm.B, Tm.eval, List.all_eq_true, List.mem_range]

theorem strideIdx_sound {k : Nat} {a a0 i : Tm} (h : strideIdx k a a0 = some i) :
    a.W ρ = a0.W ρ + BitVec.ofNat 64 k * i.W ρ := by
  have e : ((lin a).sub (lin a0)).eval ρ = a.W ρ - a0.W ρ := by simp [lin_eval]
  unfold strideIdx at h
  simp only at h
  split at h
  · rename_i hts
    split at h
    · rename_i hk
      cases h
      simp only [LinW.eval, hts, LinW.evalT] at e
      have hc : ((lin a).sub (lin a0)).c =
          BitVec.ofNat 64 k * BitVec.ofNat 64 (((lin a).sub (lin a0)).c.toNat / k) := by
        rw [← BitVec.ofNat_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hk.2.1)]; simp
      simp only [Tm.W_lit]; rw [← hc]; bv_omega
    · cases h
  · rename_i c j hts
    split at h
    · rename_i hk
      cases h
      simp only [LinW.eval, hts, LinW.evalT, hk.1, hk.2.1] at e
      bv_omega
    · cases h
  · cases h

theorem idxLt_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path}
    (hP : P.Holds ρ) {i : Tm} {n : Nat} (h : idxLt dec P i n = true) : (i.W ρ).toNat < n := by
  simp only [idxLt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hb := hdec ρ P _ true h.2 hP
  rw [norm_B] at hb
  simp only [Tm.B_br, evalBr, Tm.W_lit, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h.1] at hb
  exact hb

theorem tblAt_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path}
    (hP : P.Holds ρ) {op : LdOp} {m a : Tm} {T : List Word} {i : Tm} {msk : Word}
    (h : tblAt dec P op m a = some (T, i, msk)) :
    (i.W ρ).toNat < T.length ∧ loadVal op (m.M ρ) (a.W ρ) &&& msk = T.getD (i.W ρ).toNat 0 := by
  unfold tblAt at h
  obtain ⟨q, hq, hf⟩ := List.exists_of_findSome?_eq_some h
  match q, hf with
  | (.tbl T' op' k msk' m' a0, true), hg =>
    simp only at hg
    by_cases hom : op' = op ∧ m' = m
    · simp only [hom, and_self, ↓reduceIte] at hg
      obtain ⟨rfl, rfl⟩ := hom
      cases hj : strideIdx k a a0 with
      | none => rw [hj] at hg; cases hg
      | some j =>
        rw [hj] at hg
        simp only at hg
        by_cases hlt : idxLt dec P j T'.length = true
        · simp only [hlt, ↓reduceIte] at hg
          cases hg
          have hlt' := idxLt_sound hdec hP hlt
          refine ⟨hlt', ?_⟩
          have ht := (tbl_B _ _ _ _ _ _).1 (hP _ hq) _ hlt'
          rw [strideIdx_sound hj]
          rw [show BitVec.ofNat 64 (k * (i.W ρ).toNat) = BitVec.ofNat 64 k * i.W ρ by
            rw [BitVec.ofNat_mul]; simp] at ht
          exact ht
        · simp [hlt] at hg
    · simp [hom] at hg

theorem tblLd_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path}
    (hP : P.Holds ρ) {op : LdOp} {m a t : Tm} (h : tblLd dec P op m a = some t) :
    t.eval ρ = (Tm.ld op m a).eval ρ := by
  unfold tblLd at h
  split at h
  · rename_i T i msk hat
    split at h
    · rename_i hfull
      cases h
      obtain ⟨_, he⟩ := tblAt_sound hdec hP hat
      simp only [Tm.eval, Tm.eval_W, Tm.eval_M]
      rw [← he]
      simp only [fullMask, beq_iff_eq] at hfull
      rw [hfull, show (~~~0 : Word) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
    · cases h
  · cases h

theorem maskTab_W {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path}
    (hP : P.Holds ρ) (c : Word) : ∀ t : Tm, (maskTab dec P c t).W ρ &&& c = t.W ρ &&& c
  | .rop .xor a b => by
    have ha := maskTab_W hdec hP c a; have hb := maskTab_W hdec hP c b
    simp only [maskTab, Tm.W_rop, evalR]
    ext j hj
    have h1 := congrArg (·[j]) ha; have h2 := congrArg (·[j]) hb
    simp only [BitVec.getElem_and, BitVec.getElem_xor] at h1 h2 ⊢
    cases hc : c[j] <;> simp_all
  | .rop .or a b => by
    have ha := maskTab_W hdec hP c a; have hb := maskTab_W hdec hP c b
    simp only [maskTab, Tm.W_rop, evalR]
    ext j hj
    have h1 := congrArg (·[j]) ha; have h2 := congrArg (·[j]) hb
    simp only [BitVec.getElem_and, BitVec.getElem_or] at h1 h2 ⊢
    cases hc : c[j] <;> simp_all
  | .rop .and a b => by
    have ha := maskTab_W hdec hP c a; have hb := maskTab_W hdec hP c b
    simp only [maskTab, Tm.W_rop, evalR]
    ext j hj
    have h1 := congrArg (·[j]) ha; have h2 := congrArg (·[j]) hb
    simp only [BitVec.getElem_and] at h1 h2 ⊢
    cases hc : c[j] <;> simp_all
  | .ld op m a => by
    simp only [maskTab]
    split
    · next T i msk hat =>
      split
      · next hc =>
        obtain ⟨_, he⟩ := tblAt_sound hdec hP hat
        show T.getD ((i.W ρ).toNat) 0 &&& c = loadVal op (m.M ρ) (a.W ρ) &&& c
        rw [← he, BitVec.and_assoc]
        congr 1
        simp only [beq_iff_eq] at hc
        ext j hj
        have := congrArg (fun v => v[j]) hc
        simp only [BitVec.getElem_and, BitVec.getElem_not] at this ⊢
        cases hm : msk[j] <;> cases hcj : c[j] <;> simp_all
      · rfl
    · rfl
  | .var _ | .hv .. | .lit _ | .rop .add .. | .rop .sub .. | .rop .sll .. | .rop .slt ..
  | .rop .sltu .. | .rop .srl .. | .rop .sra .. | .rop .mul .. | .rop .mulh .. | .rop .mulhsu ..
  | .rop .mulhu .. | .rop .div .. | .rop .divu .. | .rop .rem .. | .rop .remu ..
  | .rop .sh1add .. | .rop .sh2add .. | .rop .sh3add .. | .rop .andn .. | .rop .orn ..
  | .rop .xnor .. | .rop .max .. | .rop .maxu .. | .rop .min .. | .rop .minu .. | .rop .rol ..
  | .rop .ror .. | .rwop .. | .uop .. | .sh .. | .shw .. | .uf .. | .b2w _ | .tab .. | .blit _
  | .br .. | .bnot _ | .ite .. | .tbl .. | .mvar _ | .st .. => rfl

theorem maskAnd_W {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path}
    (hP : P.Holds ρ) (x y : Tm) :
    (maskAnd dec P x y).1.W ρ &&& (maskAnd dec P x y).2.W ρ = x.W ρ &&& y.W ρ := by
  unfold maskAnd
  split
  · exact maskTab_W hdec hP _ _
  · simp only [Tm.W_lit]
    rw [BitVec.and_comm, maskTab_W hdec hP, BitVec.and_comm]
  · rfl

theorem tblProve_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path}
    (hP : P.Holds ρ) {c : Tm} (h : tblProve dec P c = true) : c.B ρ = true := by
  match c, h with
  | .tbl T op k msk m a, h =>
    simp only [tblProve, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    refine (tbl_B T op k msk m a).2 fun j hj => ?_
    have hb := hdec ρ P _ true (h j hj) hP
    rw [norm_B] at hb
    simpa [tblEntry, evalBr, evalR] using hb

theorem decT_sound {dec : Path → Tm → Option Bool} (hdec : DecSound dec) : DecSound (decT dec) := by
  intro ρ P c b h hP
  unfold decT at h
  cases hd : dec P c with
  | some bb => rw [hd] at h; cases h; exact hdec ρ P c _ hd hP
  | none =>
    rw [hd] at h
    simp only at h
    split at h
    · next ht => cases h; exact tblProve_sound hdec hP ht
    · cases h

end

end NoCompiler.Rel
