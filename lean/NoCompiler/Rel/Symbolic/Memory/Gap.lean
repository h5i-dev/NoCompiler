import NoCompiler.Rel.Symbolic.Sound
import NoCompiler.Rel.Symbolic.Arithmetic.NormSound
import NoCompiler.Rel.Symbolic.Decision.Table.Normalized

/-! # Separation by modular gaps

Two byte ranges `[X, X + L)` and `[Y, Y + S)` are apart when both modular gaps are wide enough:
`L ≤ Y - X` and `S ≤ X - Y` (as unsigned words). This needs no placement order: either range may
lie above the other. An access inside each range, neither of which wraps past `2^64`, is then
disjoint in the sense of `disjT`.

A `GapRow` names the two ranges, the two accesses and the path literals that bound them. `GapRow.ok`
checks the row's shape (linear offsets via `lin`, literal side conditions). `gapRows_ok` proves every
checked row valid, so a table of Rust-emitted rows is `TabNOk` by one `decide`. -/
namespace NoCompiler.Rel

/-- The offset of an access from its range's base. `const c`: the constant `c`. `scaled k j N M`:
`k * j` with `j <u N`, the range's extent `k * N`, and `N ≤u M` (no overflow, `k * M < 2^64`;
not needed for `k = 1`). -/
inductive GapIdx where
  | const (c : Nat)
  | scaled (k : Nat) (j N : Tm) (M : Nat)
  deriving DecidableEq, Repr

/-- Why an access does not wrap. `one`: a one-byte access. `below Z K`: the path's `Z <u K` with
`Z` the base. `span U`: the path's `base ≤u U` with `U` the range's last byte. -/
inductive GapNW where
  | one
  | below (K : Nat)
  | span (U : Tm)
  deriving DecidableEq, Repr

/-- One side: an access `addr` of `width` bytes into the range at `base` of extent `ext`. `addr` is
read through `lin`; `alias`, if given, is a term the path equates to `addr` and is read instead. -/
structure GapSide where
  addr : Tm
  width : Nat
  base : Tm
  ext : Tm
  idx : GapIdx
  nw : GapNW
  alias : Option Tm := none
  deriving DecidableEq, Repr

structure GapRow where
  a : GapSide
  b : GapSide
  deriving DecidableEq, Repr

namespace GapSide

/-- The term whose linear form gives the offset. -/
def lterm (s : GapSide) : Tm := s.alias.getD s.addr

def offset? (s : GapSide) : Option LinW := some ((lin s.lterm).sub (lin s.base))

/-- The side's own premises. -/
def premises (s : GapSide) : List Tm :=
  (match s.alias with
    | some t => [.br .beq s.addr t]
    | none => []) ++
  (match s.idx with
    | .const _ => []
    | .scaled k j N M => .br .bltu j N :: (if k = 1 then [] else [.bnot (.br .bltu (.lit (BitVec.ofNat 64 M)) N)])) ++
  (match s.nw with
    | .one => []
    | .below K => [.br .bltu s.base (.lit (BitVec.ofNat 64 K))]
    | .span U => [.bnot (.br .bltu U s.base)])

/-- The side's shape: the offset as the index says, inside the extent, and no wrap. -/
def ok (s : GapSide) : Bool :=
  decide (1 ≤ s.width) && decide (s.width < 2 ^ 64) &&
  (match s.idx with
    | .const c =>
      ((lin s.lterm).sub (lin s.base)).const? == some (BitVec.ofNat 64 c) &&
      decide (c < 2 ^ 64) &&
      (match (lin s.ext).const? with
        | some e => decide (c + s.width ≤ e.toNat)
        | none => false)
    | .scaled k j N M =>
      ((lin s.lterm).sub ((lin s.base).add ((lin j).smul (BitVec.ofNat 64 k)))).const? == some 0 &&
      ((lin s.ext).sub ((lin N).smul (BitVec.ofNat 64 k))).const? == some 0 &&
      decide (s.width ≤ k) && decide (1 ≤ k) &&
      (k == 1 || decide (k * M < 2 ^ 64))) &&
  (match s.nw with
    | .one => s.width == 1
    | .below K =>
      match (lin s.ext).const? with
      | some e => decide (K + e.toNat ≤ 2 ^ 64)
      | none => false
    | .span U =>
      ((lin U).sub ((lin s.base).add (lin s.ext))).const? == some (-1))

end GapSide

namespace GapRow

/-- The two gap facts. -/
def gaps (r : GapRow) : List Tm :=
  [.bnot (.br .bltu (.rop .sub r.b.base r.a.base) r.a.ext),
   .bnot (.br .bltu (.rop .sub r.a.base r.b.base) r.b.ext)]

def premises (r : GapRow) : List Tm := r.gaps ++ r.a.premises ++ r.b.premises

/-- The row: its premises (as path literals) give the disjointness claim. -/
def row (r : GapRow) : Path × Tm × Bool :=
  (factsPath r.premises, norm (disjT r.a.addr r.b.addr r.a.width r.b.width), true)

def ok (r : GapRow) : Bool := r.a.ok && r.b.ok

end GapRow

/-! ## Soundness -/

/-- Accesses inside modular ranges with both gaps wide enough are ordered one way or the other. -/
theorem gap_order {X Y a b L : Word} {i S c na nb : Nat}
    (hL : L.toNat ≤ (Y - X).toNat) (hS : S ≤ (X - Y).toNat)
    (ha : a = X + BitVec.ofNat 64 i) (hi : i + na ≤ L.toNat)
    (hb : b = Y + BitVec.ofNat 64 c) (hc : c + nb ≤ S)
    (na1 : 1 ≤ na) (nb1 : 1 ≤ nb)
    (wa : a.toNat + na ≤ 2 ^ 64) (wb : b.toNat + nb ≤ 2 ^ 64) :
    b.toNat + nb ≤ a.toNat ∨ a.toNat + na ≤ b.toNat := by
  subst ha hb
  have := X.isLt; have := Y.isLt; have := L.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at *
  omega

/-- The ordering, with neither access wrapping, is `disjT`. -/
theorem disjT_of_order {ρ : Env} {A B : Tm} {na nb : Nat}
    (na1 : 1 ≤ na) (nb1 : 1 ≤ nb) (naw : na < 2 ^ 64) (nbw : nb < 2 ^ 64)
    (wa : (A.W ρ).toNat + na ≤ 2 ^ 64) (wb : (B.W ρ).toNat + nb ≤ 2 ^ 64)
    (order : (B.W ρ).toNat + nb ≤ (A.W ρ).toNat ∨ (A.W ρ).toNat + na ≤ (B.W ρ).toNat) :
    (disjT A B na nb).B ρ = true := by
  have := (A.W ρ).isLt; have := (B.W ρ).isLt
  simp only [disjT, disjLits, List.foldr_cons, List.foldr_nil, orT_B, Tm.B_blit, Bool.or_false,
    andT, Tm.B_bnot, Tm.B_br, evalBr, Tm.W_rop, evalR, Tm.W_lit, Bool.or_eq_true, Bool.not_or,
    Bool.not_not, Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
    BitVec.toNat_add, BitVec.toNat_ofNat, Nat.not_lt]
  rcases order with h | h
  · left
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · right
    refine ⟨?_, ?_, ?_⟩ <;> omega

private theorem holds_of {ρ : Env} {fs : List Tm} (h : (factsPath fs).Holds ρ) {f : Tm}
    (hf : f ∈ fs) : f.B ρ = true := by
  have := h _ (List.mem_map.2 ⟨f, hf, rfl⟩)
  rw [← norm_B, litOf_B, this]; simp

private theorem lin_const {ρ : Env} {x y : Tm} {k : Word}
    (h : ((lin x).sub (lin y)).const? = some k) : x.W ρ = y.W ρ + k := by
  have e := LinW.const?_eval (ρ := ρ) h
  rw [LinW.eval_sub, lin_eval, lin_eval] at e
  rw [← e]; bv_omega

private theorem lin_const0 {ρ : Env} {x : Tm} {k : Word} (h : (lin x).const? = some k) :
    x.W ρ = k := by
  have e := LinW.const?_eval (ρ := ρ) h
  rwa [lin_eval] at e

private theorem eq_of_sub_zero {x y : Word} (h : x - y = 0) : x = y := by
  calc x = x - y + y := (BitVec.sub_add_cancel x y).symm
    _ = y := by rw [h]; simp

/-- What a checked side gives: its access offset from the base and the no-wrap bound. -/
private theorem side_sound {ρ : Env} {s : GapSide} (hs : s.ok = true)
    (hp : ∀ f ∈ s.premises, f.B ρ = true) :
    ∃ i, s.addr.W ρ = s.base.W ρ + BitVec.ofNat 64 i ∧ i + s.width ≤ (s.ext.W ρ).toNat ∧
      (s.addr.W ρ).toNat + s.width ≤ 2 ^ 64 ∧ 1 ≤ s.width ∧ s.width < 2 ^ 64 := by
  obtain ⟨addr, width, base, ext, idx, nw, alias⟩ := s
  simp only [GapSide.ok, GapSide.premises, GapSide.lterm, Bool.and_eq_true, decide_eq_true_eq]
    at hs hp ⊢
  obtain ⟨⟨⟨w1, wlt⟩, hidx⟩, hnw⟩ := hs
  -- the access as its linear term
  have same : addr.W ρ = (alias.getD addr).W ρ := by
    cases alias with
    | none => rfl
    | some t =>
      have e := hp _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))
      simp only [Tm.B_br, evalBr, beq_iff_eq] at e
      simpa using e
  have idxP : ∀ f ∈ (match idx with
      | .const _ => []
      | .scaled k j N M => .br .bltu j N ::
          (if k = 1 then [] else [.bnot (.br .bltu (.lit (BitVec.ofNat 64 M)) N)]) : List Tm),
      f.B ρ = true := fun f hf => hp f (List.mem_append_left _ (List.mem_append_right _ hf))
  have nwP : ∀ f ∈ (match nw with
      | .one => []
      | .below K => [.br .bltu base (.lit (BitVec.ofNat 64 K))]
      | .span U => [.bnot (.br .bltu U base)] : List Tm), f.B ρ = true :=
    fun f hf => hp f (List.mem_append_right _ hf)
  -- the offset and its bound
  obtain ⟨i, hi, bound⟩ : ∃ i, addr.W ρ = base.W ρ + BitVec.ofNat 64 i ∧
      i + width ≤ (ext.W ρ).toNat := by
    cases idx with
    | const c =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hidx
      obtain ⟨⟨off, clt⟩, hE⟩ := hidx
      split at hE
      · rename_i e he
        have ee := lin_const0 (ρ := ρ) he
        refine ⟨c, by rw [same]; exact lin_const off, ?_⟩
        rw [ee]; simpa using hE
      · cases hE
    | scaled k j N M =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at hidx
      obtain ⟨⟨⟨⟨off, scale⟩, wk⟩, k1⟩, over⟩ := hidx
      have jN := idxP _ (List.mem_cons_self ..)
      simp only [Tm.B_br, evalBr, BitVec.ult, decide_eq_true_eq] at jN
      have eA' : addr.W ρ = base.W ρ + BitVec.ofNat 64 k * j.W ρ := by
        have := LinW.const?_eval (ρ := ρ) off
        simp only [LinW.eval_sub, LinW.eval_add, LinW.eval_smul, lin_eval] at this
        rw [same]; exact eq_of_sub_zero (by simpa using this)
      have eE : ext.W ρ = BitVec.ofNat 64 k * N.W ρ := by
        have := LinW.const?_eval (ρ := ρ) scale
        simp only [LinW.eval_sub, LinW.eval_smul, lin_eval] at this
        exact eq_of_sub_zero (by simpa using this)
      have kN : k * (N.W ρ).toNat < 2 ^ 64 := by
        by_cases hk : k = 1
        · subst hk; simpa using (N.W ρ).isLt
        · have kM : k * M < 2 ^ 64 := by
            rcases over with h | h
            · exact absurd h hk
            · exact h
          have nm := idxP (.bnot (.br .bltu (.lit (BitVec.ofNat 64 M)) N))
            (List.mem_cons_of_mem _ (by simp [hk]))
          simp only [Tm.B_bnot, Tm.B_br, evalBr, Tm.W_lit, BitVec.ult, Bool.not_eq_true'] at nm
          have nm' := Nat.le_of_not_lt (of_decide_eq_false nm)
          have : (BitVec.ofNat 64 M).toNat ≤ M := by simp [BitVec.toNat_ofNat, Nat.mod_le]
          calc k * (N.W ρ).toNat ≤ k * M := Nat.mul_le_mul_left _ (by omega)
            _ < 2 ^ 64 := kM
      have kw : k < 2 ^ 64 := by
        have := (N.W ρ).isLt
        have : 1 ≤ (N.W ρ).toNat := by omega
        calc k = k * 1 := by omega
          _ ≤ k * (N.W ρ).toNat := Nat.mul_le_mul_left _ this
          _ < 2 ^ 64 := kN
      have kj : k * (j.W ρ).toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt jN)) kN
      refine ⟨k * (j.W ρ).toNat, ?_, ?_⟩
      · rw [eA']; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt kw, Nat.mod_eq_of_lt kj]
      · rw [eE, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt kw, Nat.mod_eq_of_lt kN]
        calc k * (j.W ρ).toNat + width ≤ k * (j.W ρ).toNat + k := by omega
          _ = k * ((j.W ρ).toNat + 1) := by rw [Nat.mul_succ]
          _ ≤ k * (N.W ρ).toNat := Nat.mul_le_mul_left _ jN
  -- no wrap
  have wrap : (addr.W ρ).toNat + width ≤ 2 ^ 64 := by
    have bl := (base.W ρ).isLt
    cases nw with
    | one =>
      dsimp only at hnw
      simp only [beq_iff_eq] at hnw; subst hnw
      have := (addr.W ρ).isLt; omega
    | below K =>
      dsimp only at hnw
      rcases he : (lin ext).const? with _ | e
      · rw [he] at hnw; cases hnw
      · rw [he] at hnw
        have ee := lin_const0 (ρ := ρ) he
        have zb := nwP _ (List.mem_singleton_self _)
        have zb' : (base.W ρ).toNat < (BitVec.ofNat 64 K).toNat := by
          simpa [Tm.B_br, evalBr, Tm.W_lit, BitVec.ult] using zb
        have hnw' := of_decide_eq_true hnw
        rw [ee] at bound
        have kk : (BitVec.ofNat 64 K).toNat ≤ K := by simp [Nat.mod_le]
        rw [hi, BitVec.toNat_add, BitVec.toNat_ofNat]
        have : i < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt this]
        omega
    | span U =>
      dsimp only at hnw
      simp only [beq_iff_eq] at hnw
      have eU := LinW.const?_eval (ρ := ρ) hnw
      simp only [LinW.eval_sub, LinW.eval_add, lin_eval] at eU
      have ub := nwP _ (List.mem_singleton_self _)
      simp only [Tm.B_bnot, Tm.B_br, evalBr, BitVec.ult, Bool.not_eq_true',
        decide_eq_false_iff_not, Nat.not_lt] at ub
      have eU' : U.W ρ = base.W ρ + ext.W ρ - 1 := by
        have := eU; bv_omega
      rw [eU'] at ub
      have el := (ext.W ρ).isLt
      have e1 : 1 ≤ (ext.W ρ).toNat := by omega
      rw [hi, BitVec.toNat_add, BitVec.toNat_ofNat]
      have : i < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt this]
      have one : (1 : Word).toNat = 1 := rfl
      simp only [BitVec.toNat_sub, BitVec.toNat_add, one] at ub
      have := (addr.W ρ).isLt
      omega
  exact ⟨i, hi, bound, wrap, w1, wlt⟩

theorem GapRow.sound {r : GapRow} (h : r.ok = true) : TabOk [r.row] := by
  intro e he ρ hP
  simp only [List.mem_singleton] at he; subst he
  simp only [GapRow.row] at hP ⊢
  rw [norm_B]
  simp only [GapRow.ok, Bool.and_eq_true] at h
  have prem : ∀ f ∈ r.premises, f.B ρ = true := fun f hf => holds_of hP hf
  obtain ⟨ia, ea, ba, wa, a1, aw⟩ := side_sound h.1 (fun f hf => prem f
    (List.mem_append_left _ (List.mem_append_right _ hf)))
  obtain ⟨ib, eb, bb, wb, b1, bw⟩ := side_sound h.2 (fun f hf => prem f
    (List.mem_append_right _ hf))
  have g1 := prem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)))
  have g2 := prem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_singleton_self _))))
  simp only [Tm.B_bnot, Tm.B_br, evalBr, Tm.W_rop, evalR, BitVec.ult, Bool.not_eq_true'] at g1 g2
  have g1' := Nat.le_of_not_lt (of_decide_eq_false g1)
  have g2' := Nat.le_of_not_lt (of_decide_eq_false g2)
  apply disjT_of_order a1 b1 aw bw wa wb
  exact gap_order (L := r.a.ext.W ρ) (S := (r.b.ext.W ρ).toNat) g1' g2' ea ba eb bb a1 b1 wa wb

/-- Every checked row is valid: a table of them is `TabOk`. -/
theorem gapRows_ok {rs : List GapRow} (h : rs.all GapRow.ok = true) : TabOk (rs.map GapRow.row) := by
  intro e he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  exact GapRow.sound (List.all_eq_true.mp h r hr) _ (List.mem_singleton_self _)

end NoCompiler.Rel

#print axioms NoCompiler.Rel.gapRows_ok
