import Person.Nest.CoreL
import Person.Nest.HeadW
import Person.Nest.HvalLFacts
import Person.Nest.ValL
import NoCompiler.ISA.RV64.Rel.LoweredU

/-! **hread** (by hand): R's closed form with L's finish reads the input, filter, multiplier,
shift and bias arrays only, all below `out`, which lies below `sp`; the zone is `[sp, sp + 2384)`.
So two memories that agree outside the zone give the same closed form. R's form reads the filter
channels in pairs, so it needs `OD` even (`hev`). -/
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.ConvReorder
  Person.ConvCmp

variable (uq : Nat → Word → Word → Word → Word)

theorem bsum_congr {w : Nat} : ∀ (n : Nat) {g g' : Nat → BitVec w}, (∀ t, t < n → g t = g' t) →
    bsum n g = bsum n g'
  | 0, _, _, _ => rfl
  | n + 1, g, g', h => by
    show bsum n g + g n = bsum n g' + g' n
    rw [bsum_congr n (fun t ht => h t (by omega)), h n (by omega)]

theorem accR_congr {D8 : Nat} {f0 f1 x f0' f1' x' : Nat → Int}
    (h0 : ∀ k, k < 8 * D8 → f0 k = f0' k) (h1 : ∀ k, k < 8 * D8 → f1 k = f1' k)
    (hx : ∀ k, k < 8 * D8 → x k = x' k) : accR D8 f0 f1 x = accR D8 f0' f1' x' := by
  unfold accR
  apply bsum_congr; intro t ht; apply bsum_congr; intro u hu
  have : 8 * t + u < 8 * D8 := by omega
  rw [h0 _ this, h1 _ this, hx _ this]

theorem opT_congr {m m' : Word → Byte} (oc : Nat) (B : Word)
    (h : ∀ i, i < 4 → m (evalR .sh2add (BitVec.ofNat 64 oc) B + BitVec.ofNat 64 i) =
      m' (evalR .sh2add (BitVec.ofNat 64 oc) B + BitVec.ofNat 64 i)) :
    (opT oc B).W (mEnv m) = (opT oc B).W (mEnv m') := by
  simp only [opT, Tm.W, Tm.eval, mEnv, V.W_w, V.M_m]
  simp only [loadVal]
  rw [readLE_congr 4 _ h]

theorem finL_congr {w0 : Nat → Word} {m m' : Word → Byte} (oc : Nat) (a : BitVec 32)
    (h11 : (opT oc (w0 11)).W (mEnv m) = (opT oc (w0 11)).W (mEnv m'))
    (h12 : (opT oc (w0 12)).W (mEnv m) = (opT oc (w0 12)).W (mEnv m'))
    (h17 : (opT oc (w0 17)).W (mEnv m) = (opT oc (w0 17)).W (mEnv m')) :
    finL w0 m oc a = finL w0 m' oc a := by
  unfold finL
  rw [finT_W (ρ := finEnv w0 m oc a) (m := m') (w0 := w0) (oc := oc) (a := a)]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [finEnv, h11, h12, h17]

theorem idx_lt {j k A B : Nat} (hj : j < A) (hk : k < B) : j * B + k < A * B := by
  have : (j + 1) * B ≤ A * B := Nat.mul_le_mul_right B hj
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

set_option maxHeartbeats 1000000 in
/-- A finish that reads the memory only through channel `oc`'s multiplier, shift and bias words. -/
def FinCongr (fin : (Nat → Word) → (Word → Byte) → Nat → BitVec 32 → BitVec 8) : Prop :=
  ∀ (w0 : Nat → Word) (m m' : Word → Byte) (oc : Nat) (a : BitVec 32),
    (opT oc (w0 11)).W (mEnv m) = (opT oc (w0 11)).W (mEnv m') →
    (opT oc (w0 12)).W (mEnv m) = (opT oc (w0 12)).W (mEnv m') →
    (opT oc (w0 17)).W (mEnv m) = (opT oc (w0 17)).W (mEnv m') → fin w0 m oc a = fin w0 m' oc a

theorem finL_congr' : FinCongr finL := fun _ _ _ oc a h11 h12 h17 => finL_congr oc a h11 h12 h17

theorem hreadL (fin : (Nat → Word) → (Word → Byte) → Nat → BitVec 32 → BitVec 8) (hfin : FinCongr fin)
    (hev : ∀ w0 N u0, BCI.R.left.Inv (M := Lowered.machU uq) Lowered.isa w0 N 0 u0 → (w0 30).toNat % 2 = 0)
    (hlen : ∀ w0, BCI.R.len.W (env0 w0) = w0 3 * w0 4 * w0 30)
    (hzone : BCI.R.left.zone = 0 ∧ BCI.R.left.zoneHi = 2384) :
    ∀ w0 N u0 (v0 : State), BCI.R.left.Inv (M := Lowered.machU uq) Lowered.isa w0 N 0 u0 →
      (∀ x, ¬ BCI.R.left.Z Lowered.isa w0 x → u0.mem x = v0.mem x) →
      ∀ i, i < (BCI.R.len.W (env0 w0)).toNat →
        FR (fin w0 u0.mem) u0.mem (w0 14) (w0 16) (D8L w0) (w0 30).toNat i =
          FR (fin w0 v0.mem) v0.mem (w0 14) (w0 16) (D8L w0) (w0 30).toNat i := by
  intro w0 N u0 v0 hinv hm i hi
  have hevn := hev w0 N u0 hinv
  obtain ⟨ρ, hc, -, -, hw, -⟩ := hinv
  have hF : ∀ f ∈ BCI.R.left.C.facts, f.B ρ = true := hc.2.2.2.2.2.2.2.2.2.2
  have hSL : SL.C = BCI.R.left.C := rfl
  have W := headW (by unfold P0L; rw [hSL]; exact factsPath_holds hF)
  have e : ∀ j, j < 32 → ρ.w j = w0 j := hw
  have hH := W.H; have hWW := W.W; have hOD := W.OD; have hD := W.D; have hD7 := W.D7
  have hOsp := W.Osp; have hsp := W.sp; have hO1 := W.O1
  have IN1 := W.IN1; have IN2 := W.IN2; have FL1 := W.FL1; have FL2 := W.FL2
  have MU1 := W.MU1; have MU2 := W.MU2; have SH1 := W.SH1; have SH2 := W.SH2
  have BI1 := W.BI1; have BI2 := W.BI2; have hD8' := W.D8
  rw [e 3 (by omega)] at hH IN1 IN2 hOsp hO1
  rw [e 4 (by omega)] at hWW IN1 IN2 hOsp hO1
  rw [e 30 (by omega)] at hOD FL1 FL2 MU1 MU2 SH1 SH2 BI1 BI2 hOsp hO1
  rw [e 31 (by omega)] at hD hD7 IN1 IN2 FL1 FL2 hD8'
  rw [e 29 (by omega)] at hOsp hO1 IN2 FL2 MU2 SH2 BI2
  rw [e 2 (by omega)] at hOsp hsp
  rw [e 14 (by omega)] at IN1 IN2
  rw [e 16 (by omega)] at FL1 FL2
  rw [e 11 (by omega)] at MU1 MU2
  rw [e 12 (by omega)] at SH1 SH2
  rw [e 17 (by omega)] at BI1 BI2
  -- every byte below `out` is outside the zone
  have hOW := NestArith.nowrap hO1
  have hOs := BitVec.le_def.1 hOsp
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hOW] at hOs
  have hspN := BitVec.lt_def.1 hsp
  simp only [BitVec.toNat_ofNat] at hspN
  have hlow : ∀ x : Word, x.toNat < (w0 29).toNat → u0.mem x = v0.mem x := by
    intro x hx
    apply hm
    unfold Spec.Z zoneR Shared.Region.mem
    rw [hzone.1, hzone.2]
    simp only [BitVec.sub_zero, Nat.zero_add]
    have := (Person.NestVal.Person.NestVal.outside x (w0 29) (w0 Lowered.isa.sp) 0 2384 hx
      (by show (w0 29).toNat + 0 ≤ (w0 2).toNat; omega)
      (by show (w0 2).toNat + 2384 < 2 ^ 64; omega)).2
    exact this
  -- the sizes
  have hDn : 8 * D8L w0 = (w0 31).toNat := by
    have : (w0 31).toNat % 8 = 0 := by
      have := congrArg BitVec.toNat hD7
      rw [BitVec.toNat_and, show (7#64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
      simpa using this
    unfold D8L; omega
  have hODn := BitVec.le_def.1 hOD; simp only [BitVec.toNat_ofNat] at hODn
  have hODp : 0 < (w0 30).toNat := by
    have hoc0 := BitVec.lt_def.1 W.oc
    rw [e 30 (by omega)] at hoc0; omega
  rw [hlen, prod3_small hH hWW hOD] at hi
  have hoc : i % (w0 30).toNat < (w0 30).toNat := Nat.mod_lt _ hODp
  have hp : i / (w0 30).toNat < (w0 3).toNat * (w0 4).toNat := by
    rw [Nat.div_lt_iff_lt_mul hODp]; rw [Nat.mul_assoc] at hi ⊢; exact hi
  have hpair : 2 * (i % (w0 30).toNat / 2) + 1 < (w0 30).toNat := by omega
  -- the reads
  have hfW : ∀ j, j < (w0 30).toNat → ∀ k, k < (w0 31).toNat → fW u0.mem (w0 16) (w0 31).toNat j k = fW v0.mem (w0 16) (w0 31).toNat j k := by
    intro j hj k hk
    unfold fW sb
    obtain ⟨h1, h2⟩ := NestArith.below FL1 FL2 (k := j * (w0 31).toNat + k)
      (by rw [prod2_small hOD hD]; exact idx_lt hj hk)
    rw [hlow _ (by rw [h1]; exact h2)]
  have hxIn : ∀ k, k < (w0 31).toNat → xIn u0.mem (w0 14) (w0 31).toNat (i / (w0 30).toNat) k = xIn v0.mem (w0 14) (w0 31).toNat (i / (w0 30).toNat) k := by
    intro k hk
    unfold xIn sb
    obtain ⟨h1, h2⟩ := NestArith.below IN1 IN2 (k := i / (w0 30).toNat * (w0 31).toNat + k)
      (by rw [prod3_small hH hWW hD]; exact idx_lt hp hk)
    rw [hlow _ (by rw [h1]; exact h2)]
  have hop : ∀ B, w0 B ≤ w0 B + 4 * w0 30 → w0 B + 4 * w0 30 ≤ w0 29 →
      (opT (i % (w0 30).toNat) (w0 B)).W (mEnv u0.mem) = (opT (i % (w0 30).toNat) (w0 B)).W (mEnv v0.mem) := by
    intro B h1 h2
    apply opT_congr
    intro t ht
    rw [sh2_word]
    obtain ⟨g1, g2⟩ := NestArith.below h1 h2 (k := 4 * (i % (w0 30).toNat) + t) (by rw [four_small hOD]; omega)
    exact hlow _ (by rw [g1]; exact g2)
  unfold FR
  rw [hDn]
  rw [hfin w0 u0.mem v0.mem (i % (w0 30).toNat) _ (hop 11 MU1 MU2) (hop 12 SH1 SH2) (hop 17 BI1 BI2)]
  congr 2
  apply accR_congr
  · intro k hk; rw [hDn] at hk; exact hfW _ (by omega) k hk
  · intro k hk; rw [hDn] at hk; exact hfW _ hpair k hk
  · intro k hk; rw [hDn] at hk; exact hxIn k hk

end Person.ConvNest

namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder Person.ConvReorder

variable (uq : Nat → Word → Word → Word → Word)

theorem hzoneL : BCI.R.left.zone = 0 ∧ BCI.R.left.zoneHi = 2384 := by native_decide

theorem hlenBL (w0 : Nat → Word) : BCI.R.len.W (env0 w0) = w0 3 * w0 4 * w0 30 := hlenL w0

/-- `OD` is even at L's head (a fact of its cut, from the candidate's guard). -/
theorem hevL : ∀ w0 N u0, BCI.R.left.Inv (M := Lowered.machU uq) Lowered.isa w0 N 0 u0 →
    (w0 30).toNat % 2 = 0 := by
  intro w0 N u0 hinv
  obtain ⟨ρ, hc, -, -, hw, -⟩ := hinv
  have hF : ∀ f ∈ BCI.R.left.C.facts, f.B ρ = true := hc.2.2.2.2.2.2.2.2.2.2
  have hSL : SL.C = BCI.R.left.C := rfl
  have hm : Tm.br .beq (.rop .and (.var 30) (.lit 0x1#64)) (.lit 0x0#64) ∈ BCI.R.left.C.facts :=
    hSL ▸ memL (.br .beq (.rop .and (.var 30) (.lit 0x1#64)) (.lit 0x0#64))
  have h : ρ.w 30 &&& 1#64 = 0#64 := eq_of_fact (hF _ hm)
  rw [hw 30 (by omega)] at h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (1#64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this
  simpa using this

/-- **hread** with L's finish (no hypothesis left). -/
theorem hreadL_closed :
    ∀ w0 N u0 (v0 : State), BCI.R.left.Inv (M := Lowered.machU uq) Lowered.isa w0 N 0 u0 →
      (∀ x, ¬ BCI.R.left.Z Lowered.isa w0 x → u0.mem x = v0.mem x) →
      ∀ i, i < (BCI.R.len.W (env0 w0)).toNat →
        Person.ConvCmp.FR (finL w0 u0.mem) u0.mem (w0 14) (w0 16) (D8L w0) (w0 30).toNat i =
          Person.ConvCmp.FR (finL w0 v0.mem) v0.mem (w0 14) (w0 16) (D8L w0) (w0 30).toNat i :=
  hreadL uq finL finL_congr' (hevL uq) hlenBL hzoneL

/-- **hD8**: `D = 8·D8 ≤ 256` at L's head. -/
theorem hD8L : ∀ w0 N u0, BCI.R.left.Inv (M := Lowered.machU uq) Lowered.isa w0 N 0 u0 →
    8 * D8L w0 ≤ 256 := by
  intro w0 N u0 hinv
  obtain ⟨ρ, hc, -, -, hw, -⟩ := hinv
  have hF : ∀ f ∈ BCI.R.left.C.facts, f.B ρ = true := hc.2.2.2.2.2.2.2.2.2.2
  have hSL : SL.C = BCI.R.left.C := rfl
  have W := headW (by unfold P0L; rw [hSL]; exact factsPath_holds hF)
  have hD := BitVec.le_def.1 W.D
  rw [hw 31 (by omega)] at hD
  simp only [BitVec.toNat_ofNat] at hD
  unfold D8L; omega

/-- **hread** with L's finish, given `OD` even at L's head. -/
theorem hreadL' (hev : ∀ w0 N u0, BCI.R.left.Inv (M := Lowered.machU uq) Lowered.isa w0 N 0 u0 →
    (w0 30).toNat % 2 = 0) :
    ∀ w0 N u0 (v0 : State), BCI.R.left.Inv (M := Lowered.machU uq) Lowered.isa w0 N 0 u0 →
      (∀ x, ¬ BCI.R.left.Z Lowered.isa w0 x → u0.mem x = v0.mem x) →
      ∀ i, i < (BCI.R.len.W (env0 w0)).toNat →
        Person.ConvCmp.FR (finL w0 u0.mem) u0.mem (w0 14) (w0 16) (D8L w0) (w0 30).toNat i =
          Person.ConvCmp.FR (finL w0 v0.mem) v0.mem (w0 14) (w0 16) (D8L w0) (w0 30).toNat i :=
  hreadL uq finL finL_congr' hev hlenBL hzoneL

end Person.ConvNest
