import NoCompiler.Rel.Symbolic.Dag.Lin

/-! Evaluation lemmas for the DAG linear forms and regions (`Rel/Symbolic/Dag/Lin.lean`). -/

namespace NoCompiler.Rel.Dag
open NoCompiler NoCompiler.Rel

/-! ## Linear forms -/

theorem sumT_insT (v : Nat → Word) (i : Nat) (k : Word) :
    ∀ l, sumT v (insT i k l) = k * v i + sumT v l
  | [] => by
    unfold insT; split
    · rename_i h; subst h; simp [sumT, BitVec.zero_mul]
    · simp [sumT]
  | (j, m) :: r => by
    unfold insT
    split
    · split
      · rename_i _ h; subst h; simp [sumT, BitVec.zero_mul]
      · simp [sumT]
    · split
      · rename_i _ hij
        subst hij
        split
        · rename_i h
          have : k * v i + m * v i = 0 := by rw [← BitVec.add_mul, h]; simp
          simp only [sumT]
          rw [← BitVec.add_assoc, this]; simp
        · simp only [sumT, BitVec.add_mul, BitVec.add_assoc]
      · simp only [sumT]
        rw [sumT_insT v i k r]
        rw [← BitVec.add_assoc, ← BitVec.add_assoc, BitVec.add_comm (m * v j)]

theorem sumT_foldr (v : Nat → Word) (f : Word → Word) (hf : ∀ x, f x * 0 = 0 ∨ True) :
    ∀ (ys xs : List (Nat × Word)),
      sumT v (ys.foldr (fun p acc => insT p.1 (f p.2) acc) xs) =
        (ys.map fun p => f p.2 * v p.1).foldr (· + ·) 0 + sumT v xs
  | [], xs => by simp
  | y :: ys, xs => by
    simp only [List.foldr_cons, List.map_cons]
    rw [sumT_insT, sumT_foldr v f hf ys xs, BitVec.add_assoc]

theorem sumT_eq_foldr (v : Nat → Word) :
    ∀ l : List (Nat × Word), sumT v l = (l.map fun p => p.2 * v p.1).foldr (· + ·) 0
  | [] => rfl
  | p :: r => by simp [sumT, sumT_eq_foldr v r]

@[simp] theorem eval_const (v : Nat → Word) (k : Word) : (Lin.const k).eval v = k := by
  simp [Lin.const, Lin.eval, sumT]

@[simp] theorem eval_atom (v : Nat → Word) (i : Nat) : (Lin.atom i).eval v = v i := by
  simp [Lin.atom, Lin.eval, sumT]

@[simp] theorem eval_add (v : Nat → Word) (x y : Lin) : (x.add y).eval v = x.eval v + y.eval v := by
  simp only [Lin.add, Lin.eval]
  have := sumT_foldr v id (fun _ => .inr trivial) y.t x.t
  simp only [id] at this
  rw [this, sumT_eq_foldr v y.t]
  bv_omega

theorem foldr_mul (v : Nat → Word) (k : Word) :
    ∀ l : List (Nat × Word), ((l.map fun p => k * p.2 * v p.1).foldr (· + ·) 0) =
      k * (l.map fun p => p.2 * v p.1).foldr (· + ·) 0
  | [] => by simp
  | p :: r => by
    simp only [List.map_cons, List.foldr_cons, foldr_mul v k r]
    rw [BitVec.mul_add, BitVec.mul_assoc]

@[simp] theorem eval_scale (v : Nat → Word) (k : Word) (x : Lin) : (x.scale k).eval v = k * x.eval v := by
  simp only [Lin.scale, Lin.eval]
  have := sumT_foldr v (k * ·) (fun _ => .inr trivial) x.t []
  rw [this, foldr_mul, ← sumT_eq_foldr]
  simp [sumT, BitVec.mul_add]

@[simp] theorem eval_sub (v : Nat → Word) (x y : Lin) : (x.sub y).eval v = x.eval v - y.eval v := by
  simp only [Lin.sub, eval_add, eval_scale]
  rw [BitVec.sub_eq_add_neg, show (-1 : Word) * y.eval v = -(y.eval v) by
    rw [BitVec.neg_mul]; simp]

theorem eval_isConst {v : Nat → Word} {x : Lin} (h : x.isConst = true) : x.eval v = x.c := by
  simp only [Lin.isConst, List.isEmpty_iff] at h
  simp [Lin.eval, h, sumT]

theorem sumT_congr {f g : Nat → Word} : ∀ l : List (Nat × Word), (∀ j ∈ l.map (·.1), f j = g j) →
    sumT f l = sumT g l
  | [], _ => rfl
  | p :: r, h => by
    simp only [sumT]
    rw [h p.1 (by simp), sumT_congr r (fun j hj => h j (by simp_all))]

theorem Lin.eval_congr {f g : Nat → Word} (l : Lin) (h : ∀ j ∈ l.refs, f j = g j) : l.eval f = l.eval g := by
  simp only [Lin.eval]; rw [sumT_congr l.t h]

theorem carry_ult (x y : Word) : bool64 (x.ult y) = carryW y (x - y) := by
  simp only [carryW]
  congr 1
  simp only [BitVec.ult, BitVec.toNat_sub, decide_eq_decide]
  have := x.isLt; have := y.isLt
  constructor <;> intro h <;> omega

theorem carryW_comm (x y : Word) : carryW x y = carryW y x := by
  simp [carryW, Nat.add_comm]

/-! ## Memory -/

/-- The entry memory with the stores (latest first) written. -/
def memOf (v : Nat → Word) : List (Lin × Nat × Lin) → Mem → Mem
  | [], m0 => m0
  | (a, w, x) :: rest, m0 => writeLE (memOf v rest m0) (a.eval v) (x.eval v).toNat w

theorem lin_one (c x : Word) : c + (1 * x + 0) = x + c := by bv_omega

theorem baseOfWith_eval {lookup : Nat → Option Nat} {v entry : Nat → Word}
    (hEntry : ∀ i r, lookup i = some r → v i = entry r)
    {a : Lin} {r : Nat} {k : Word} (h : baseOfWith lookup a = some (r, k)) :
    a.eval v = entry r + k := by
  unfold baseOfWith at h
  split at h
  next i k1 hat =>
    split at h
    next hk =>
      split at h
      next r' he =>
        cases h
        simp only [Lin.eval, hat, sumT, hk]
        rw [hEntry _ _ he, lin_one]
      next => cases h
    next => cases h
  next => cases h

theorem regionOf_spec {R : List Region} {r : Nat} {k : Word} {n i : Nat}
    (h : regionOf R r k n = some i) :
    ∃ hi : i < R.length, R[i].1 = r ∧ (k - R[i].2.1).toNat + n ≤ R[i].2.2.1 := by
  unfold regionOf at h
  obtain ⟨hi, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  exact ⟨hi, hp.1, hp.2⟩

theorem shift_diff (ca cb S i : Word) : ca + S + i - (cb + S) = (ca - cb) + i := by bv_omega

theorem base_diff (B k off i : Word) : B + k + i - (B + off) = (k - off) + i := by bv_omega

theorem base_diff' (x B k off : Word) : x - (B + off) = (k - off) + (x - (B + k)) := by bv_omega

theorem toNat_add_ofNat (d : Word) {i : Nat} (hi : i < 2 ^ 64) :
    (d + BitVec.ofNat 64 i).toNat = (d.toNat + i) % 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) hi]

/-- Membership in a declared region, using only the entry register values. -/
def inRegionWith (entry : Nat → Word) (g : Region) (x : Word) : Prop :=
  (x - (entry g.1 + g.2.1)).toNat < g.2.2.1

/-- A successful non-overlap check excludes every byte of the first range from the second. -/
theorem missesWith_spec {lookup : Nat → Option Nat} {v entry : Nat → Word}
    (hEntry : ∀ i r, lookup i = some r → v i = entry r) {R : List Region}
    (hR : ∀ i j (hi : i < R.length) (hj : j < R.length), i ≠ j →
      (R[i].2.2.2 || R[j].2.2.2) = true →
      ∀ x, inRegionWith entry R[i] x → ¬ inRegionWith entry R[j] x)
    {a b : Lin} {n w : Nat} (hn : n ≤ 8) (h : missesWith lookup R a n b w = true) :
    ∀ i < n, w ≤ (a.eval v + BitVec.ofNat 64 i - b.eval v).toNat := by
  intro i hi
  have hi64 : i < 2 ^ 64 := by omega
  unfold missesWith at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at h
    obtain ⟨ht, hall⟩ := h
    simp only [Lin.eval, ht]
    rw [shift_diff, toNat_add_ofNat _ hi64]
    exact hall i hi
  · split at h
    · rename_i ra ka rb kb hA hB
      split at h
      · rename_i i' j' hi' hj'
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
        obtain ⟨hne, hwr⟩ := h
        obtain ⟨hi1, hr1, hk1⟩ := regionOf_spec hi'
        obtain ⟨hj1, hr2, hk2⟩ := regionOf_spec hj'
        rw [NoCompiler.Rel.Dag.wrOf_eq hi1, NoCompiler.Rel.Dag.wrOf_eq hj1] at hwr
        have ea := baseOfWith_eval hEntry hA
        have eb := baseOfWith_eval hEntry hB
        apply Nat.le_of_not_lt
        intro hlt
        apply hR i' j' hi1 hj1 hne hwr (a.eval v + BitVec.ofNat 64 i)
        · unfold inRegionWith
          rw [ea, hr1, base_diff, toNat_add_ofNat _ hi64]
          have := (ka - R[i'].2.1).isLt
          omega
        · unfold inRegionWith
          rw [hr2, base_diff' _ _ kb, ← eb, BitVec.toNat_add]
          have := (kb - R[j'].2.1).isLt
          omega
      · cases h
    · cases h

/-! ## The memory outside the stack -/

theorem writeLE_congr {m m' : Mem} {x : Word} (h : m x = m' x) (n : Nat) :
    ∀ (a : Word) (v : Nat), writeLE m a v n x = writeLE m' a v n x := by
  induction n with
  | zero => intro _ _; exact h
  | succ n ih =>
    intro a v
    show (if x = a then BitVec.ofNat 8 v else writeLE m (a + 1) (v / 256) n x) =
      (if x = a then BitVec.ofNat 8 v else writeLE m' (a + 1) (v / 256) n x)
    rw [ih]

theorem sub_sub_eq (x S Z : Word) : x - (S - Z) = (x - S) + Z := by bv_omega
theorem add_sub_add (y k Z : Word) : y + Z - (k + Z) = y - k := by bv_omega
theorem sub_add_eq (x S k : Word) : x - (S + k) = (x - S) - k := by bv_omega

theorem stack_diff (x S k Z : Word) : x - (S + k) = (x - (S - Z)) - (k + Z) := by
  rw [sub_sub_eq, add_sub_add, sub_add_eq]

end NoCompiler.Rel.Dag
