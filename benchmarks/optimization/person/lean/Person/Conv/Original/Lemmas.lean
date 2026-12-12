import NoCompiler.ISA.RV64.Typed.Checker.Assuming

/-! # Residual obligations of conv's typing (`Fn.assuming`)

Entailments the Rust checker proves (Omega test) and Lean's certificate search does not
(the queries with every fact of the point, and the products RLT adds, pass its size limit).
Each is stated over the facts it needs and proved here. -/

namespace Person.Conv.Original.Lemmas
open NoCompiler NoCompiler.Typed NoCompiler.Logic NoCompiler.ISA.RV64.Typed

/-- 0x8d770 `addw t6, t6, s4` (t6 = 0): `s4 = v96 - v74` is a signed 32-bit value, from
    `v96 = v94·v73`, `0 ≤ v94 < v12 ≤ 128`, `v73`, `v74` 16-bit. -/
def qRange : Query :=
  ⟨[.le ⟨0, []⟩ ⟨-1, [(1, 12)]⟩, .le ⟨0, []⟩ ⟨128, [(-1, 12)]⟩,
    .le ⟨0, []⟩ ⟨32768, [(1, 73)]⟩, .le ⟨0, []⟩ ⟨32767, [(-1, 73)]⟩,
    .le ⟨0, []⟩ ⟨32768, [(1, 74)]⟩, .le ⟨0, []⟩ ⟨32767, [(-1, 74)]⟩,
    .le ⟨0, []⟩ ⟨0, [(1, 94)]⟩, .le ⟨0, []⟩ ⟨-1, [(1, 12), (-1, 94)]⟩,
    .mul ⟨0, [(1, 96)]⟩ ⟨0, [(1, 94)]⟩ ⟨0, [(1, 73)]⟩],
   .and (.le (.lit (-2 ^ 31)) ((IExpr.lit 0).add ⟨0, [(-1, 74), (1, 96)]⟩))
     (.lt ((IExpr.lit 0).add ⟨0, [(-1, 74), (1, 96)]⟩) (.lit (2 ^ 31)))⟩

theorem qRange_valid : qRange.Valid := by
  intro ι h
  simp only [Query.goal, Query.hyps, qRange] at h ⊢
  simp only [ List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h8a, h8b, h76a, h76b, h77a, h77b, h83a, h83b, h84⟩ := h
  simp [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_mk, IExpr.add, IExpr.lit, IExpr.eval] at *
  have a := Int.mul_le_mul_of_nonneg_left h76b h83a
  have b := Int.mul_le_mul_of_nonneg_left h76a h83a
  simp only [Int.mul_add, Int.mul_neg, Int.mul_zero] at a b
  omega

/-- The facts at 0x8d790 (\`mv t6, a7\`, before the ic loop) that bound the input offset \`v138\`:
    \`in_x = v96 - v74 ∈ [0, W)\` (the bit table of the branch), \`v136 = in_x + v134\`,
    \`v137 = D·v136\`, each 32-bit value without a wrap. -/
def hIn : List Constr :=
  [(.le ⟨0, []⟩ ⟨-1, [(1, 11)]⟩),
    (.le ⟨0, []⟩ ⟨128, [(-1, 11)]⟩),
    (.le ⟨0, []⟩ ⟨-1, [(1, 12)]⟩),
    (.le ⟨0, []⟩ ⟨128, [(-1, 12)]⟩),
    (.le ⟨0, []⟩ ⟨-1, [(1, 13)]⟩),
    (.le ⟨0, []⟩ ⟨256, [(-1, 13)]⟩),
    (.le ⟨0, []⟩ ⟨-1, [(1, 14)]⟩),
    (.le ⟨0, []⟩ ⟨256, [(-1, 14)]⟩),
    (.mul ⟨0, [(1, 16)]⟩ ⟨0, [(1, 15)]⟩ ⟨0, [(1, 13)]⟩),
    (.le ⟨0, []⟩ ⟨16384, [(-1, 15)]⟩),
    (.dvd 4294967296 ⟨0, [(-1, 74), (-1, 95), (1, 96)]⟩),
    (.le ⟨0, []⟩ ⟨2147483648, [(1, 95)]⟩),
    (.le ⟨0, []⟩ ⟨2147483647, [(-1, 95)]⟩),
    (.dvd 4294967296 ⟨0, [(1, 134), (-1, 135)]⟩),
    (.le ⟨0, []⟩ ⟨0, [(1, 134)]⟩),
    (.le ⟨0, []⟩ ⟨0, [(-1, 12), (1, 15), (-1, 134)]⟩),
    (.eq ⟨0, [(-1, 134), (1, 135)]⟩ ⟨0, []⟩),
    (.dvd 4294967296 ⟨0, [(1, 95), (1, 135), (-1, 136)]⟩),
    (.le ⟨0, []⟩ ⟨2147483648, [(1, 136)]⟩),
    (.le ⟨0, []⟩ ⟨2147483647, [(-1, 136)]⟩),
    (.dvd 4294967296 ⟨0, [(1, 137), (-1, 138)]⟩),
    (.le ⟨0, []⟩ ⟨2147483648, [(1, 138)]⟩),
    (.le ⟨0, []⟩ ⟨2147483647, [(-1, 138)]⟩),
    (.mul ⟨0, [(1, 137)]⟩ ⟨0, [(1, 13)]⟩ ⟨0, [(1, 136)]⟩),
    (.or (.and (.eq ⟨-1, [(1, 139)]⟩ ⟨0, []⟩) (.le ⟨0, []⟩ ⟨-1, [(1, 74), (-1, 96)]⟩)) (.and (.eq ⟨0, [(1, 139)]⟩ ⟨0, []⟩) (.le ⟨0, []⟩ ⟨0, [(-1, 74), (1, 96)]⟩))),
    (.or (.and (.eq ⟨-1, [(1, 140)]⟩ ⟨0, []⟩) (.le ⟨0, []⟩ ⟨-1, [(1, 12), (1, 74), (-1, 96)]⟩)) (.and (.eq ⟨0, [(1, 140)]⟩ ⟨0, []⟩) (.le ⟨0, []⟩ ⟨0, [(-1, 12), (-1, 74), (1, 96)]⟩))),
    (.or (.and (.eq ⟨1, [(-1, 139)]⟩ ⟨0, []⟩) (.and (.eq ⟨0, [(1, 140)]⟩ ⟨0, []⟩) (.eq ⟨0, [(1, 141)]⟩ ⟨0, []⟩))) (.or (.and (.eq ⟨1, [(-1, 139)]⟩ ⟨0, []⟩) (.and (.eq ⟨-1, [(1, 140)]⟩ ⟨0, []⟩) (.eq ⟨0, [(1, 141)]⟩ ⟨0, []⟩))) (.or (.and (.eq ⟨0, [(-1, 139)]⟩ ⟨0, []⟩) (.and (.eq ⟨0, [(1, 140)]⟩ ⟨0, []⟩) (.eq ⟨0, [(1, 141)]⟩ ⟨0, []⟩))) (.and (.eq ⟨0, [(-1, 139)]⟩ ⟨0, []⟩) (.and (.eq ⟨-1, [(1, 140)]⟩ ⟨0, []⟩) (.eq ⟨-1, [(1, 141)]⟩ ⟨0, []⟩)))))),
    (.not (.dvd 18446744073709551616 ⟨0, [(1, 141)]⟩))]

theorem inFacts (ι : Val) (h : ∀ p ∈ hIn, p.holds ι) : 0 ≤ ι 138 ∧ ι 138 + ι 13 ≤ ι 16 := by
  simp only [hIn, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27⟩ := h
  simp [Constr.holds, Constr.eval, Constr.lt, IExpr.eval_mk, IExpr.add, IExpr.lit, IExpr.eval] at *
  have e136 : 0 ≤ ι 136 ∧ ι 136 + 1 ≤ ι 15 := by
    clear a8 a20 a21 a22 a23
    omega
  have p0 := Int.mul_nonneg (show 0 ≤ ι 13 by omega) e136.1
  have p1 := Int.mul_le_mul (show ι 13 ≤ 256 by omega) (show ι 136 ≤ 16384 by omega) e136.1
    (show (0 : Int) ≤ 256 by omega)
  have p2 := Int.mul_nonneg (show 0 ≤ ι 15 - ι 136 - 1 by omega) (show 0 ≤ ι 13 by omega)
  simp only [Int.sub_mul, Int.one_mul] at p2
  rw [Int.mul_comm (ι 136) (ι 13)] at p2
  constructor <;> omega

/-- \`0 ≤ v138\` at 0x8d790 (the ic loop's input offset, \`v143\` at its head). -/
def qIn0 : Query := ⟨hIn, .le ⟨0, []⟩ ⟨0, [(1, 138)]⟩⟩

/-- \`v138 + D ≤ v16\` at 0x8d790 (the input's last byte of the pixel lies in the input). -/
def qIn1 : Query := ⟨hIn, .le ⟨0, []⟩ ⟨0, [(-1, 13), (1, 16), (-1, 138)]⟩⟩

theorem qIn0_valid : qIn0.Valid := by
  intro ι h
  have := (inFacts ι h).1
  simp [qIn0, Constr.holds, Constr.eval, IExpr.eval_mk, IExpr.eval]; omega

theorem qIn1_valid : qIn1.Valid := by
  intro ι h
  have := (inFacts ι h).2
  simp [qIn1, Constr.holds, Constr.eval, IExpr.eval_mk, IExpr.eval]; omega

/-- The lemmas conv's typing needs. -/
def lemmas : List Lemma := [⟨qRange, qRange_valid⟩, ⟨qIn0, qIn0_valid⟩, ⟨qIn1, qIn1_valid⟩]

end Person.Conv.Original.Lemmas
