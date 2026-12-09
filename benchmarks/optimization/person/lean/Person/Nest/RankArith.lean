import NoCompiler.Rel.Symbolic.LemmaSound
import Person.Nest.Arith

/-! Hand arithmetic for L's loop: the cell's 32-bit index is exact, it is below `H·W·OD`, and the
rank `((b·H+y)·W+x)·OD+oc` steps by one. Stated on the machine operations (`evalBr`, `evalR`,
`evalRW`) so a table entry's evaluation is these by definition. -/
namespace Person.RankArith
open NoCompiler NoCompiler.Rel NLemma

theorem tn_add {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
theorem tn_mul {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

theorem ult_iff {a b : BitVec 64} : evalBr .bltu a b = true ↔ a.toNat < b.toNat := by
  simp [evalBr, BitVec.ult]
theorem nult_iff {a b : BitVec 64} : (!evalBr .bltu a b) = true ↔ b.toNat ≤ a.toNat := by
  simp [evalBr, BitVec.ult]
theorem beq_iff {a b : BitVec 64} : evalBr .beq a b = true ↔ a = b := by simp [evalBr]
theorem nbeq_iff {a b : BitVec 64} : (!evalBr .beq a b) = true ↔ a ≠ b := by simp [evalBr]

theorem slt_small {a b : BitVec 64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    a.slt b = decide (a.toNat < b.toNat) := by
  rw [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp only [show 2 * a.toNat < 2 ^ 64 by omega, show 2 * b.toNat < 2 ^ 64 by omega, if_true]
  simp
theorem bge_iff {a b : BitVec 64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    evalBr .bge a b = true ↔ b.toNat ≤ a.toNat := by
  simp only [evalBr, slt_small ha hb]; simp
theorem nbge_iff {a b : BitVec 64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    (!evalBr .bge a b) = true ↔ a.toNat < b.toNat := by
  simp only [evalBr, slt_small ha hb]; simp

/-- The loop's ranges, in naturals. -/
structure Rg (H W OD y x oc : Nat) : Prop where
  hy : y < H
  hx : x < W
  hoc : oc < OD
  hH : H ≤ 128
  hW : W ≤ 128
  hOD : OD ≤ 256

theorem Rg.yW {H W OD y x oc} (r : Rg H W OD y x oc) : y * W + x < H * W := by
  have : (y + 1) * W ≤ H * W := Nat.mul_le_mul_right _ r.hy
  rw [Nat.succ_mul] at this; have := r.hx; omega
theorem Rg.HW {H W OD y x oc} (r : Rg H W OD y x oc) : H * W ≤ 2 ^ 14 := by
  have := Nat.mul_le_mul r.hH r.hW; omega
theorem Rg.HWOD {H W OD y x oc} (r : Rg H W OD y x oc) : H * W * OD ≤ 2 ^ 22 := by
  have := Nat.mul_le_mul r.HW r.hOD; omega
theorem Rg.R {H W OD y x oc} (r : Rg H W OD y x oc) : (y * W + x) * OD + oc < H * W * OD :=
  Person.NestArith.rm_nat r.hy r.hx r.hoc
theorem Rg.RO {H W OD y x oc} (r : Rg H W OD y x oc) : (y * W + x) * OD ≤ H * W * OD := by
  have := r.R; omega

/-- The 32-bit index is the 64-bit one (`b = 0`, all in range). -/
theorem idx_exact {H W OD b y x oc : BitVec 64} (hb : b = 0)
    (r : Rg H.toNat W.toNat OD.toNat y.toNat x.toNat oc.toNat) :
    evalRW .addw (evalRW .mulw (evalRW .addw (evalRW .mulw (evalRW .addw (evalRW .mulw H b) y) W) x) OD) oc
      = (y * W + x) * OD + oc ∧ ((y * W + x) * OD + oc).toNat = (y.toNat * W.toNat + x.toNat) * OD.toNat + oc.toNat := by
  subst hb
  have hHW := r.HW; have hR := r.R; have hRO := r.RO; have hyW := r.yW
  have hHWOD := r.HWOD
  have hy := r.hy; have hx := r.hx; have hoc := r.hoc; have hH := r.hH; have hW := r.hW; have hOD := r.hOD
  have hyw : y.toNat * W.toNat < 2 ^ 14 := by
    have : y.toNat * W.toNat ≤ H.toNat * W.toNat := Nat.mul_le_mul_right _ (by omega)
    omega
  have e0 : evalRW .mulw H 0 = 0 := by rw [mulw_exact _ _ (by simp)]; simp
  have e1 : evalRW .addw 0 y = y := by rw [addw_exact _ _ (by simp; omega)]; simp
  have t1 : (y * W).toNat = y.toNat * W.toNat := tn_mul (by omega)
  have e2 : evalRW .mulw y W = y * W := mulw_exact _ _ (by omega)
  have t2 : (y * W + x).toNat = y.toNat * W.toNat + x.toNat := by rw [tn_add (by omega), t1]
  have e3 : evalRW .addw (y * W) x = y * W + x := addw_exact _ _ (by omega)
  have hm : (y.toNat * W.toNat + x.toNat) * OD.toNat ≤ 2 ^ 22 := by omega
  have t3 : ((y * W + x) * OD).toNat = (y.toNat * W.toNat + x.toNat) * OD.toNat := by
    rw [tn_mul (by rw [t2]; omega), t2]
  have e4 : evalRW .mulw (y * W + x) OD = (y * W + x) * OD := mulw_exact _ _ (by rw [t2]; omega)
  have t4 : ((y * W + x) * OD + oc).toNat = (y.toNat * W.toNat + x.toNat) * OD.toNat + oc.toNat := by
    rw [tn_add (by rw [t3]; omega), t3]
  have e5 : evalRW .addw ((y * W + x) * OD) oc = (y * W + x) * OD + oc := addw_exact _ _ (by rw [t3]; omega)
  rw [e0, e1, e2, e3, e4, e5]; exact ⟨rfl, t4⟩

theorem cnt_tn {H W OD : BitVec 64} (r : Rg H.toNat W.toNat OD.toNat 0 0 0) :
    (evalR .mul (evalR .mul H W) OD).toNat = H.toNat * W.toNat * OD.toNat := by
  have := r.HW; have := r.HWOD
  show (H * W * OD).toNat = _
  rw [tn_mul (by rw [tn_mul (by omega)]; omega), tn_mul (by omega)]

end Person.RankArith

namespace Person.RankArith
open NoCompiler NoCompiler.Rel NLemma

theorem tA {a b : BitVec 64} {m n : Nat} (ha : a.toNat = m) (hb : b.toNat = n) (h : m + n < 2 ^ 64) :
    (a + b).toNat = m + n := by rw [tn_add (by omega), ha, hb]
theorem tM {a b : BitVec 64} {m n : Nat} (ha : a.toNat = m) (hb : b.toNat = n) (h : m * n < 2 ^ 64) :
    (a * b).toNat = m * n := by rw [tn_mul (by rw [ha, hb]; omega), ha, hb]
theorem tAw {a b : BitVec 64} {m n : Nat} (ha : a.toNat = m) (hb : b.toNat = n) (h : m + n < 2 ^ 31) :
    (evalRW .addw a b).toNat = m + n := by rw [addw_exact _ _ (by omega)]; exact tA ha hb (by omega)
theorem tAw' {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 31) : evalRW .addw a b = a + b := addw_exact _ _ h
theorem t1 : (1 : BitVec 64).toNat = 1 := rfl
theorem t0 : (0 : BitVec 64).toNat = 0 := rfl

theorem eq_tn {a b : BitVec 64} (h : a.toNat = b.toNat) : evalBr .beq a b = true := by
  rw [beq_iff]; exact BitVec.eq_of_toNat_eq h
theorem lt_tn {a b : BitVec 64} (h : a.toNat < b.toNat) : evalBr .bltu a b = true := ult_iff.2 h

/-- The loop's hypotheses on words. -/
structure RgW (H W OD b y x oc : BitVec 64) : Prop where
  hb : b = 0
  hy : y.toNat < H.toNat
  hx : x.toNat < W.toNat
  hoc : oc.toNat < OD.toNat
  hH : H.toNat ≤ 128
  hW : W.toNat ≤ 128
  hOD : OD.toNat ≤ 256
  hH1 : 1 ≤ H.toNat
  hW1 : 1 ≤ W.toNat
  hOD1 : 1 ≤ OD.toNat

theorem RgW.rg {H W OD b y x oc} (r : RgW H W OD b y x oc) :
    Rg H.toNat W.toNat OD.toNat y.toNat x.toNat oc.toNat := ⟨r.hy, r.hx, r.hoc, r.hH, r.hW, r.hOD⟩

/-- `b·H + y`, `·W + x`, `·OD + oc` (with `b = 0`), as naturals. -/
theorem rank_tn {H W OD b y x oc : BitVec 64} (r : RgW H W OD b y x oc) :
    (((b * H + y) * W + x) * OD + oc).toNat = (y.toNat * W.toNat + x.toNat) * OD.toNat + oc.toNat := by
  have g := r.rg; have := g.yW; have := g.HW; have := g.R; have := g.RO; have := g.HWOD
  have hb := r.hb; subst hb
  have hyW : y.toNat * W.toNat ≤ H.toNat * W.toNat := Nat.mul_le_mul_right _ (Nat.le_of_lt r.hy)
  have e0 : (0 * H + y : BitVec 64) = y := by simp
  rw [e0]
  exact tA (tM (tA (tM rfl rfl (by omega)) rfl (by omega)) rfl (by omega)) rfl (by omega)

theorem cnt_tn' {H W OD b y x oc : BitVec 64} (r : RgW H W OD b y x oc) :
    (H * W * OD).toNat = H.toNat * W.toNat * OD.toNat := by
  have g := r.rg; have := g.HW; have := g.HWOD
  exact tM (tM rfl rfl (by omega)) rfl (by omega)

/-- bound: the 32-bit cell index is below the count. -/
theorem s_bound {H W OD b y x oc L8 L12 L16 : BitVec 64} (r : RgW H W OD b y x oc)
    (h8 : L8 = H) (h12 : L12 = W) (h16 : L16 = OD) :
    evalBr .bltu (evalRW .addw (evalRW .mulw (evalRW .addw (evalRW .mulw (evalRW .addw
      (evalRW .mulw L8 b) y) L12) x) L16) oc) (evalR .mul (evalR .mul H W) OD) = true := by
  rw [h8, h12, h16]
  have ⟨e, t⟩ := idx_exact r.hb r.rg
  rw [e]; apply lt_tn; rw [t]; show _ < (H * W * OD).toNat; rw [cnt_tn' r]; exact r.rg.R

/-- exact: the cell's 32-bit index plus the base is the 64-bit one. -/
theorem s_exact {H W OD y x oc O : BitVec 64} (r : RgW H W OD 0 y x oc) :
    evalBr .beq (evalR .add O (evalRW .addw (evalRW .mulw (evalRW .addw (evalRW .mulw (evalRW .addw
      (evalRW .mulw H 0) y) W) x) OD) oc))
      (evalR .add O (evalR .add (evalR .mul (evalR .add (evalR .mul (evalR .add (evalR .mul H 0) y) W) x) OD) oc)) = true := by
  have ⟨e, _⟩ := idx_exact (b := 0) rfl r.rg
  rw [e, beq_iff]; show O + _ = O + ((((H * 0) + y) * W + x) * OD + oc); simp

/-- open (a): the next rank in the same row of channels is below the count. -/
theorem s_a {H W OD b y x oc : BitVec 64} (r : RgW H W OD b y x oc) (hne : oc + 1 ≠ OD) :
    evalBr .bltu (evalR .add (evalR .mul (evalR .add (evalR .mul (evalR .add (evalR .mul b H) y) W) x) OD)
      (evalR .add oc 1)) (evalR .mul (evalR .mul H W) OD) = true := by
  have g := r.rg; have := g.yW; have := g.HW; have := g.HWOD; have := r.hoc; have := r.hOD
  have hb := r.hb; subst hb
  have hne' : oc.toNat + 1 ≠ OD.toNat := by
    intro h; apply hne; apply BitVec.eq_of_toNat_eq; rw [tA rfl t1 (by omega)]; exact h
  have hoc1 : oc.toNat + 1 < OD.toNat := by omega
  have R1 := Person.NestArith.rm_nat r.hy r.hx hoc1
  have hyW : y.toNat * W.toNat ≤ H.toNat * W.toNat := Nat.mul_le_mul_right _ (Nat.le_of_lt r.hy)
  apply lt_tn; show _ < (H * W * OD).toNat; rw [cnt_tn' (b := 0) (y := y) (x := x) (oc := oc) r]
  show (((0 * H + y) * W + x) * OD + (oc + 1)).toNat < _
  rw [show (0 * H + y : BitVec 64) = y by simp]
  rw [tA (tM (tA (tM rfl rfl (by omega)) rfl (by omega)) rfl (by omega)) (tA rfl t1 (by omega)) (by omega)]
  exact R1

end Person.RankArith

namespace Person.RankArith
open NoCompiler NoCompiler.Rel NLemma

theorem oc1 {oc OD : BitVec 64} (hOD : OD.toNat ≤ 256) (hlt : oc.toNat < OD.toNat) (h : oc + 1 = OD) :
    oc.toNat + 1 = OD.toNat := by
  have := tA (a := oc) (b := 1) rfl t1 (by omega)
  rw [← h, this]

/-- `x + 1` (32-bit) against the bound `W`, both small: signed compare is the unsigned one. -/
theorem bge1 {x W : BitVec 64} (hx : x.toNat < W.toNat) (hW : W.toNat ≤ 256) :
    (evalBr .bge (evalRW .addw x 1) W = true ↔ x.toNat + 1 = W.toNat) ∧
    ((!evalBr .bge (evalRW .addw x 1) W) = true ↔ x.toNat + 1 < W.toNat) := by
  have e := tAw (a := x) (b := 1) rfl t1 (by omega)
  constructor
  · rw [bge_iff (by omega) (by omega), e]; omega
  · rw [nbge_iff (by omega) (by omega), e]

theorem RgW.R1 {H W OD b y x oc} (r : RgW H W OD b y x oc) :
    (((b * H + y) * W + x) * OD + oc + 1).toNat = (y.toNat * W.toNat + x.toNat) * OD.toNat + oc.toNat + 1 := by
  have := r.rg.R; have := r.rg.HWOD
  rw [tA (rank_tn r) t1 (by omega)]

/-- open (b): stepping `x` when `oc` wraps adds one to the rank. -/
theorem s_b {H W OD b y x oc : BitVec 64} (r : RgW H W OD b y x oc) (hoc : oc + 1 = OD) :
    evalBr .beq (evalR .add (evalR .mul (evalR .add (evalR .mul (evalR .add (evalR .mul b H) y) W)
      (evalRW .addw x 1)) OD) 0)
      (evalR .add (evalR .add (evalR .mul (evalR .add (evalR .mul (evalR .add (evalR .mul b H) y) W) x) OD) oc) 1) = true := by
  have g := r.rg; have := g.yW; have := g.HW; have := g.HWOD; have := r.hx; have := r.hW
  have ho := oc1 r.hOD r.hoc hoc
  have R1 := r.R1
  have hb := r.hb; subst hb
  have hyW : y.toNat * W.toNat ≤ H.toNat * W.toNat := Nat.mul_le_mul_right _ (Nat.le_of_lt r.hy)
  have hm : (y.toNat * W.toNat + (x.toNat + 1)) * OD.toNat ≤ H.toNat * W.toNat * OD.toNat :=
    Nat.mul_le_mul_right _ (by omega)
  apply eq_tn
  show (((0 * H + y) * W + evalRW .addw x 1) * OD + 0).toNat = (((0 * H + y) * W + x) * OD + oc + 1).toNat
  rw [R1, show (0 * H + y : BitVec 64) = y by simp]
  rw [tA (tM (tA (tM rfl rfl (by omega)) (tAw rfl t1 (by omega)) (by omega)) rfl (by omega)) t0 (by omega)]
  rw [show y.toNat * W.toNat + (x.toNat + 1) = (y.toNat * W.toNat + x.toNat) + 1 by omega, Nat.succ_mul]
  omega

/-- open (c): the stepped `x` row is below the count. -/
theorem s_c {H W OD b y x oc : BitVec 64} (r : RgW H W OD b y x oc) (hx1 : x.toNat + 1 < W.toNat) :
    evalBr .bltu (evalR .add (evalR .mul (evalR .add (evalR .mul (evalR .add (evalR .mul b H) y) W)
      (evalRW .addw x 1)) OD) 0) (evalR .mul (evalR .mul H W) OD) = true := by
  have g := r.rg; have := g.yW; have := g.HW; have := g.HWOD; have := r.hx; have := r.hW
  have R1 := Person.NestArith.rm_nat r.hy hx1 (show 0 < OD.toNat by have := r.hOD1; omega)
  have hb := r.hb; subst hb
  have hyW : y.toNat * W.toNat ≤ H.toNat * W.toNat := Nat.mul_le_mul_right _ (Nat.le_of_lt r.hy)
  apply lt_tn; show _ < (H * W * OD).toNat; rw [cnt_tn' (b := 0) (y := y) (x := x) (oc := oc) r]
  show (((0 * H + y) * W + evalRW .addw x 1) * OD + 0).toNat < _
  rw [show (0 * H + y : BitVec 64) = y by simp]
  rw [tA (tM (tA (tM rfl rfl (by omega)) (tAw rfl t1 (by omega)) (by omega)) rfl (by omega)) t0 (by omega)]
  omega

/-- open (d): stepping `y` when `x` and `oc` wrap adds one to the rank. -/
theorem s_d {H W OD b y x oc : BitVec 64} (r : RgW H W OD b y x oc) (hoc : oc + 1 = OD)
    (hx1 : x.toNat + 1 = W.toNat) :
    evalBr .beq (evalR .add (evalR .mul (evalR .add (evalR .mul (evalR .add (evalR .mul b H)
      (evalRW .addw y 1)) W) 0) OD) 0)
      (evalR .add (evalR .add (evalR .mul (evalR .add (evalR .mul (evalR .add (evalR .mul b H) y) W) x) OD) oc) 1) = true := by
  have g := r.rg; have := g.yW; have := g.HW; have := g.HWOD; have := r.hy; have := r.hH
  have ho := oc1 r.hOD r.hoc hoc
  have R1 := r.R1
  have hb := r.hb; subst hb
  have hyW : (y.toNat + 1) * W.toNat ≤ H.toNat * W.toNat := Nat.mul_le_mul_right _ (by omega)
  have hm : (y.toNat + 1) * W.toNat * OD.toNat ≤ H.toNat * W.toNat * OD.toNat := Nat.mul_le_mul_right _ hyW
  apply eq_tn
  show (((0 * H + evalRW .addw y 1) * W + 0) * OD + 0).toNat = (((0 * H + y) * W + x) * OD + oc + 1).toNat
  rw [R1, show (0 * H + evalRW .addw y 1 : BitVec 64) = evalRW .addw y 1 by simp]
  simp only [show ∀ z : BitVec 64, z + 0 = z from fun z => by simp]
  rw [tM (tM (tAw rfl t1 (by omega)) rfl (by omega)) rfl (by omega)]
  have e2 : (y.toNat + 1) * W.toNat = y.toNat * W.toNat + x.toNat + 1 := by rw [Nat.succ_mul]; omega
  rw [e2, Nat.succ_mul]
  omega

/-- open (e): the stepped `y` plane is below the count. -/
theorem s_e {H W OD b y x oc : BitVec 64} (r : RgW H W OD b y x oc) (hy1 : y.toNat + 1 < H.toNat) :
    evalBr .bltu (evalR .add (evalR .mul (evalR .add (evalR .mul (evalR .add (evalR .mul b H)
      (evalRW .addw y 1)) W) 0) OD) 0) (evalR .mul (evalR .mul H W) OD) = true := by
  have g := r.rg; have := g.HW; have := g.HWOD; have := r.hH
  have R1 := Person.NestArith.rm_nat hy1 (show 0 < W.toNat by have := r.hW1; omega)
    (show 0 < OD.toNat by have := r.hOD1; omega)
  have hb := r.hb; subst hb
  have hyW : (y.toNat + 1) * W.toNat ≤ H.toNat * W.toNat := Nat.mul_le_mul_right _ (by omega)
  have hm : (y.toNat + 1) * W.toNat * OD.toNat ≤ H.toNat * W.toNat * OD.toNat := Nat.mul_le_mul_right _ hyW
  apply lt_tn; show _ < (H * W * OD).toNat; rw [cnt_tn' (b := 0) (y := y) (x := x) (oc := oc) r]
  show (((0 * H + evalRW .addw y 1) * W + 0) * OD + 0).toNat < _
  rw [show (0 * H + evalRW .addw y 1 : BitVec 64) = evalRW .addw y 1 by simp]
  simp only [show ∀ z : BitVec 64, z + 0 = z from fun z => by simp]
  rw [tM (tM (tAw rfl t1 (by omega)) rfl (by omega)) rfl (by omega)]
  simpa using R1

/-- open (f): when every counter wraps, the next rank is the count. -/
theorem s_f {H W OD b y x oc : BitVec 64} (r : RgW H W OD b y x oc) (hoc : oc + 1 = OD)
    (hx1 : x.toNat + 1 = W.toNat) (hy1 : y.toNat + 1 = H.toNat) :
    evalBr .beq (evalR .add (evalR .add (evalR .mul (evalR .add (evalR .mul (evalR .add (evalR .mul b H) y) W) x) OD) oc) 1)
      (evalR .mul (evalR .mul H W) OD) = true := by
  have ho := oc1 r.hOD r.hoc hoc
  have R1 := r.R1
  apply eq_tn
  show (((b * H + y) * W + x) * OD + oc + 1).toNat = (H * W * OD).toNat
  rw [R1, cnt_tn' r]
  have e1 : (y.toNat * W.toNat + x.toNat) * OD.toNat + oc.toNat + 1 =
      (y.toNat * W.toNat + x.toNat + 1) * OD.toNat := by rw [Nat.succ_mul]; omega
  have e2 : y.toNat * W.toNat + x.toNat + 1 = (y.toNat + 1) * W.toNat := by rw [Nat.succ_mul]; omega
  rw [e1, e2, hy1]

end Person.RankArith
