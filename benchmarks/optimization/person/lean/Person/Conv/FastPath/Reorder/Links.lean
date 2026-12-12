import Person.Conv.Arithmetic.Sum
import Person.Conv.Arithmetic.Address
import NoCompiler.Rel.Summary.Sum
open NoCompiler.ISA.RV64

/-! # ConvPerChannel's reorder links: the arithmetic

The reorder certificate (conv/cert/reorder.cert) links the two units' inner sums, conditional on the
compared cells being the same (`link if …`): the candidate's lane of `nc_pair_dot`'s result is the
original's `ic` sum of that channel. `ReorderCert.LinksOk` is proved by hand (Person.Conv.FastPath.Reorder.Block);
these are its arithmetic steps, over plain words:
- `cell_inj`: equal row-major cells (no wrap) have equal pixel and channel;
- `pd_fold`: the declared fold of `nc_pair_dot`'s 8-term chunks is `Person.Conv.FastPath.PairDot.pd`;
- `orig_fold`: the declared `addw` fold of the original's terms is the sign extension of the
  32-bit sum (`wfold_addw`);
- `lane_lo_eq` / `lane_hi_eq`: the candidate's two lanes (as it extracts them) are the two
  channels' sums, sign-extended (`ConvFuse`, the 24-bit lane bound).
-/

namespace Person.Conv.FastPath.Reorder.Links
open NoCompiler NoCompiler.Rel.Reorder Person.Conv.Arithmetic.Cell Person.Conv.Arithmetic.Fuse

/-- Row-major cells: `a·n + r = a'·n + r'` with `r, r' < n` gives `a = a'` and `r = r'`. -/
theorem cell_inj {a a' r r' n : Nat} (hr : r < n) (hr' : r' < n) (h : a * n + r = a' * n + r') :
    a = a' ∧ r = r' := by
  have hn : 0 < n := by omega
  have e1 : (a * n + r) / n = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hr, Nat.zero_add]
  have e2 : (a' * n + r') / n = a' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hr', Nat.zero_add]
  have ha : a = a' := by rw [← e1, ← e2, h]
  subst ha
  exact ⟨rfl, by omega⟩

/-- A fold of differences telescopes. -/
theorem fold_tele (g : Nat → Word) :
    ∀ (n : Nat) (f : Nat → Word) (A : Word), (∀ k, k < n → f k = g (k + 1) - g k) →
      wfold (· + ·) A f n = A + g n - g 0
  | 0, _, A, _ => by simp only [wfold]; bv_omega
  | n + 1, f, A, hf => by
    rw [wfold, fold_tele (fun i => g (i + 1)) n (fun i => f (i + 1)) (A + f 0)
      (fun k hk => hf (k + 1) (by omega)), hf 0 (by omega)]
    simp only [Nat.zero_add]
    bv_omega

/-- **`nc_pair_dot`'s fold**: `n` chunks of 8 terms from 0 are the first `8n` terms. -/
theorem pd_fold (M : Word → Byte) (x w : Word) (n : Nat) (f : Nat → Word)
    (hf : ∀ k, k < n → f k = Person.Conv.FastPath.PairDot.pd M x w (8 * (k + 1)) - Person.Conv.FastPath.PairDot.pd M x w (8 * k)) :
    wfold (· + ·) 0 f n = Person.Conv.FastPath.PairDot.pd M x w (8 * n) := by
  rw [fold_tele (fun k => Person.Conv.FastPath.PairDot.pd M x w (8 * k)) n f 0 hf]
  simp [Person.Conv.FastPath.PairDot.pd]

theorem wsum32_eq : ∀ (n : Nat) (f : Nat → Word), wsum32 f n = Person.Conv.Arithmetic.Sum.wsum32 f n
  | 0, _ => rfl
  | n + 1, f => by rw [wsum32, Person.Conv.Arithmetic.Sum.wsum32, wsum32_eq n]

/-- **The original's fold** (`addw`, at least one term): the sign extension of the 32-bit sum. -/
theorem orig_fold (G : Nat → Word) (n : Nat) (hn : 0 < n) :
    wfold (evalRW .addw) 0 G n = (Person.Conv.Arithmetic.Sum.wsum32 G n).signExtend 64 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [wfold_addw, wsum32_eq]
  congr 1
  rw [show (0 : Word).setWidth 32 = 0 from rfl]; exact BitVec.zero_add _

/-- A word in the 24-bit lane range is the sign extension of its low 32 bits. -/
theorem sext_low (S K : BitVec 64) (hK : K ≤ 8355840#64) (h1 : BitVec.sle (-K) S)
    (h2 : BitVec.sle S K) : (S.setWidth 32).signExtend 64 = S := by
  bv_decide

/-- A channel's 64-bit dot product (`n ≤ 256`) is the sign extension of the original's 32-bit
    one. -/
theorem cdot_sext (M : Word → Byte) (x f : Word) (n : Nat) (hn : n ≤ 256) :
    cdot M x f n = (dot M x f n).signExtend 64 := by
  obtain ⟨h1, h2⟩ := cdot_bound M x f n hn
  have hK : BitVec.ofNat 64 (32640 * n) ≤ 8355840#64 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    show 32640 * n ≤ 8355840; omega
  rw [← cdot_trunc, sext_low _ _ hK h1 h2]

/-- **The low lane** (`slli 40; srai 40`) is channel `f0`'s sum, sign-extended. -/
theorem lane_lo_eq (M : Word → Byte) (x f0 f1 : Word) (n : Nat) (hn : n ≤ 256) :
    ((pdot M x f0 f1 n) <<< 40).sshiftRight 40 = (dot M x f0 n).signExtend 64 := by
  rw [lane_lo64 M x f0 f1 n hn, cdot_sext M x f0 n hn]

/-- **The high lane** (`(P − lo) >>> 24`, then `sext.w`) is channel `f1`'s sum, sign-extended. -/
theorem lane_hi_eq (M : Word → Byte) (x f0 f1 : Word) (n : Nat) (hn : n ≤ 256) :
    ((((pdot M x f0 f1 n) - ((pdot M x f0 f1 n) <<< 40).sshiftRight 40) >>> 24).setWidth 32).signExtend 64 =
      (dot M x f1 n).signExtend 64 := by
  rw [fuse_hi M x f0 f1 n hn]

/-! ## The links, semantically

The two units' start memories `ML`, `MR`; the pixel's input row `x`, the channel pair's filter
rows `f0`, `f1`, the packed buffer `w` (in R's zone). The declared folds are `sL` (the original's
`ic` loop, `addw`) and `sR` (`nc_pair_dot`'s chunks). -/

/-- The original's iteration term (`addw s1, s10, s1; mulw a4, s1, a4`, `s10 = 128`). -/
def oterm (M : Word → Byte) (x f : Word) (i : Nat) : Word :=
  evalRW .mulw (evalRW .addw 128#64 (loadVal .lb M (x + BitVec.ofNat 64 i)))
    (loadVal .lb M (f + BitVec.ofNat 64 i))

theorem oterm_low (M : Word → Byte) (x f : Word) (i : Nat) :
    (oterm M x f i).setWidth 32 =
      s8 M (f + BitVec.ofNat 64 i) * (s8 M (x + BitVec.ofNat 64 i) + 128) := by
  simp only [oterm, evalRW, NoCompiler.w32, Person.Conv.Arithmetic.Sum.lb_eq, s8]
  exact Person.Conv.Arithmetic.Sum.orig_term _ _

theorem dot_congr {M M' : Word → Byte} {x f : Word} :
    ∀ n, (∀ i, i < n → M (x + BitVec.ofNat 64 i) = M' (x + BitVec.ofNat 64 i) ∧
      M (f + BitVec.ofNat 64 i) = M' (f + BitVec.ofNat 64 i)) → dot M x f n = dot M' x f n
  | 0, _ => rfl
  | n + 1, h => by
    rw [dot, dot, dot_congr n (fun i hi => h i (by omega))]
    obtain ⟨h1, h2⟩ := h n (by omega)
    simp only [s8, h1, h2]

/-- The original's declared fold is channel `f`'s sum, sign-extended. -/
theorem orig_val (M : Word → Byte) (x f : Word) (D : Nat) (hD : 0 < D) :
    wfold (evalRW .addw) 0 (oterm M x f) D = (dot M x f D).signExtend 64 := by
  rw [orig_fold _ D hD, Person.Conv.Arithmetic.Sum.orig_sum M x f _ D (fun i _ => oterm_low M x f i)]

/-- The candidate's declared fold, over a buffer holding the packed pair, is `pdot`. -/
theorem cand_val (M : Word → Byte) (x w f0 f1 : Word) (D8 : Nat) (chunk : Nat → Word)
    (hchunk : ∀ k, k < D8 → chunk k =
      Person.Conv.FastPath.PairDot.pd M x w (8 * (k + 1)) - Person.Conv.FastPath.PairDot.pd M x w (8 * k))
    (hbuf : ∀ i, i < 8 * D8 →
      loadVal .ld M (w + BitVec.ofNat 64 (8 * i)) = wpk M f0 f1 i) :
    wfold (· + ·) 0 chunk D8 = pdot M x f0 f1 (8 * D8) := by
  rw [pd_fold M x w D8 chunk hchunk, Person.Conv.Arithmetic.Sum.pd_pdot M x w f0 f1 _ hbuf]

/-- The memories agree on the pixel's input row and the two filter rows. -/
def Agree (ML MR : Word → Byte) (x f0 f1 : Word) (D : Nat) : Prop :=
  ∀ i, i < D → MR (x + BitVec.ofNat 64 i) = ML (x + BitVec.ofNat 64 i) ∧
    MR (f0 + BitVec.ofNat 64 i) = ML (f0 + BitVec.ofNat 64 i) ∧
    MR (f1 + BitVec.ofNat 64 i) = ML (f1 + BitVec.ofNat 64 i)

/-- **The low link**: the candidate's low lane of its fold is the original's fold of row `f0`. -/
theorem lo_link (ML MR : Word → Byte) (x w f0 f1 : Word) (D8 : Nat) (hD8 : 0 < D8) (h32 : D8 ≤ 32)
    (chunk : Nat → Word)
    (hchunk : ∀ k, k < D8 → chunk k =
      Person.Conv.FastPath.PairDot.pd MR x w (8 * (k + 1)) - Person.Conv.FastPath.PairDot.pd MR x w (8 * k))
    (hbuf : ∀ i, i < 8 * D8 → loadVal .ld MR (w + BitVec.ofNat 64 (8 * i)) = wpk MR f0 f1 i)
    (hag : Agree ML MR x f0 f1 (8 * D8)) :
    ((wfold (· + ·) 0 chunk D8) <<< 40).sshiftRight 40 =
      wfold (evalRW .addw) 0 (oterm ML x f0) (8 * D8) := by
  rw [cand_val MR x w f0 f1 D8 chunk hchunk hbuf, lane_lo_eq MR x f0 f1 _ (by omega),
    orig_val ML x f0 _ (by omega), dot_congr _ (fun i hi => ⟨(hag i hi).1, (hag i hi).2.1⟩)]

/-- **The high link**: `sext.w ((P − lo) >>> 24)` of the candidate's fold is the original's fold
    of row `f1`. -/
theorem hi_link (ML MR : Word → Byte) (x w f0 f1 : Word) (D8 : Nat) (hD8 : 0 < D8) (h32 : D8 ≤ 32)
    (chunk : Nat → Word)
    (hchunk : ∀ k, k < D8 → chunk k =
      Person.Conv.FastPath.PairDot.pd MR x w (8 * (k + 1)) - Person.Conv.FastPath.PairDot.pd MR x w (8 * k))
    (hbuf : ∀ i, i < 8 * D8 → loadVal .ld MR (w + BitVec.ofNat 64 (8 * i)) = wpk MR f0 f1 i)
    (hag : Agree ML MR x f0 f1 (8 * D8)) :
    evalRW .addw ((wfold (· + ·) 0 chunk D8 - ((wfold (· + ·) 0 chunk D8) <<< 40).sshiftRight 40) >>> 24)
        0 =
      wfold (evalRW .addw) 0 (oterm ML x f1) (8 * D8) := by
  rw [cand_val MR x w f0 f1 D8 chunk hchunk hbuf, orig_val ML x f1 _ (by omega),
    ← dot_congr _ (fun i hi => ⟨(hag i hi).1, (hag i hi).2.2⟩), ← lane_hi_eq MR x f0 f1 _ (by omega)]
  simp only [evalRW, NoCompiler.w32]; congr 1; exact BitVec.add_zero _

/-! ## Addresses and cells, from the head facts -/

theorem w_ofNat (v : Word) : v = BitVec.ofNat 64 v.toNat := by simp

theorem mulw_eq (a b : Word) : evalRW .mulw a b = Person.Conv.Arithmetic.Address.mulw a b := rfl

theorem mulw_zero_left (b : Word) : evalRW .mulw 0 b = 0 := by
  simp [evalRW, NoCompiler.w32]

theorem add0 (z : Word) : z + 0 = z := by simp
theorem zmul (z : Word) : 0 * z = 0 := by simp
theorem zadd (z : Word) : 0 + z = z := by simp

theorem msb_small (n : Nat) (h : n < 2 ^ 31) : (BitVec.ofNat 32 n).msb = false := by
  simp only [BitVec.msb_eq_decide, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; simp; omega

theorem divw_zero_nat (A B : Nat) (hab : A < B) (hb : B < 2 ^ 31) :
    evalRW .divw (BitVec.ofNat 64 A) (BitVec.ofNat 64 B) = 0 := by
  simp only [evalRW, NoCompiler.w32, Person.Conv.Arithmetic.Address.low_ofNat, rvDiv]
  have hb0 : BitVec.ofNat 32 B ≠ 0 := by
    intro h
    have := congrArg BitVec.toNat h
    simp at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  rw [if_neg hb0, BitVec.sdiv_eq, msb_small A (by omega), msb_small B hb]
  have : BitVec.ofNat 32 A / BitVec.ofNat 32 B = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp [Nat.div_eq_of_lt hab]
  simp only [BitVec.udiv_eq, this]
  rfl

/-- `divw a b = 0` for `0 ≤ a < b < 2^31`. -/
theorem divw_zero (a b : Word) (hab : a.toNat < b.toNat) (hb : b.toNat < 2 ^ 31) :
    evalRW .divw a b = 0 := by
  have := divw_zero_nat a.toNat b.toNat hab hb
  simpa using this

/-- **The original's input address** (its 32-bit chain, the shape dims as the head facts give
    them): the pixel's row at `IN + (y·W + x)·D`. -/
theorem addr_in (IN b H y W x OD oc D : Word) (hb : b = 0) (hy : y.toNat < H.toNat)
    (hH : H.toNat ≤ 128) (hx : x.toNat < W.toNat) (hW : W.toNat ≤ 128) (hoc : oc.toNat < OD.toNat)
    (hOD : OD.toNat ≤ 256) (hD : D.toNat ≤ 256) :
    IN + evalRW .mulw (evalRW .divw oc OD) D +
        evalRW .mulw D (x + evalRW .mulw W (y + evalRW .mulw b H)) =
      IN + BitVec.ofNat 64 ((y.toNat * W.toNat + x.toNat) * D.toNat) := by
  subst hb
  rw [divw_zero oc OD hoc (by omega), mulw_zero_left, mulw_zero_left, add0, add0, mulw_eq, mulw_eq, w_ofNat W, w_ofNat y, Person.Conv.Arithmetic.Address.mulw_ofNat _ _ (by
      have := Nat.mul_le_mul (show W.toNat ≤ 128 by omega) (show y.toNat ≤ 128 by omega); omega),
    w_ofNat x, ← BitVec.ofNat_add, w_ofNat D, Person.Conv.Arithmetic.Address.mulw_ofNat _ _ (by
      have h1 := Nat.mul_le_mul (show W.toNat ≤ 128 by omega) (show y.toNat ≤ 128 by omega)
      have h2 := Nat.mul_le_mul (show D.toNat ≤ 256 by omega) (show x.toNat + W.toNat * y.toNat ≤ 128 + 16384 by omega)
      omega)]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show W.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show y.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show D.toNat < 2 ^ 64 by omega)]
  congr 2
  rw [Nat.mul_comm D.toNat, Nat.mul_comm W.toNat, Nat.add_comm x.toNat]

/-- **The original's filter address** (`dims[1..2] = 1`): row `oc` at `FL + D·oc`. -/
theorem addr_flt (FL D oc : Word) (hoc : oc.toNat < 256) :
    FL + 1#64 * D * evalRW .mulw 1#64 oc = FL + D * oc := by
  rw [mulw_eq, w_ofNat oc, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
    Person.Conv.Arithmetic.Address.mulw_ofNat _ _ (by omega), Nat.one_mul, BitVec.one_mul]

/-- **Equal cells**: the original's cell `(y·W + x, oc)` (batch 0) and the candidate's
    `(p, k)` at the same address have the same pixel and channel. -/
theorem cell_match (O b H y W x OD oc p k : Word) (hb : b = 0) (hy : y.toNat < H.toNat)
    (hx : x.toNat < W.toNat) (hoc : oc.toNat < OD.toNat) (hp : p.toNat < H.toNat * W.toNat)
    (hk : k.toNat < OD.toNat) (hH : H.toNat ≤ 128) (hW : W.toNat ≤ 128) (hOD : OD.toNat ≤ 256)
    (h : O + ((b * H + y) * W + x) * OD + oc = O + p * OD + k) :
    oc = k ∧ y.toNat * W.toNat + x.toNat = p.toNat := by
  subst hb
  have e := congrArg (· - O) h
  rw [BitVec.add_assoc O, BitVec.add_assoc O, BitVec.add_comm O, BitVec.add_sub_cancel,
    BitVec.add_comm O, BitVec.add_sub_cancel] at e
  rw [w_ofNat y, w_ofNat W, w_ofNat x, w_ofNat OD, w_ofNat oc, w_ofNat p, w_ofNat k, zmul, zadd,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, ← BitVec.ofNat_add,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_add] at e
  have hq : y.toNat * W.toNat + x.toNat < H.toNat * W.toNat := by
    have := Nat.mul_le_mul_right W.toNat (show y.toNat + 1 ≤ H.toNat by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hHW : H.toNat * W.toNat ≤ 128 * 128 := Nat.mul_le_mul hH hW
  have b1 : (y.toNat * W.toNat + x.toNat) * OD.toNat + oc.toNat < 2 ^ 64 := by
    have := Nat.mul_le_mul (show y.toNat * W.toNat + x.toNat ≤ 16384 by omega) hOD; omega
  have b2 : p.toNat * OD.toNat + k.toNat < 2 ^ 64 := by
    have := Nat.mul_le_mul (show p.toNat ≤ 16384 by omega) hOD; omega
  have e' := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at e'
  rw [Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt b2] at e'
  obtain ⟨h1, h2⟩ := cell_inj hoc hk e'
  exact ⟨BitVec.eq_of_toNat_eq h2, h1⟩

theorem ofNat_mul_toNat (a b : Word) : BitVec.ofNat 64 (a.toNat * b.toNat) = a * b := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]

theorem ult_t {a b : Word} (h : BitVec.ult a b = true) : a.toNat < b.toNat := by
  simpa [BitVec.ult] using h

theorem ult_f {a b : Word} (h : BitVec.ult a b = false) : b.toNat ≤ a.toNat := by
  simpa [BitVec.ult] using h

theorem toNat_mul_lt (a b : Word) (h : a.toNat * b.toNat < 2 ^ 64) : (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

theorem toNat_add_lt (a b : Word) (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

/-! ## R's chunk: the eight addresses of the unrolled body are `pd8`'s -/

theorem aw (s : Word) (k c d : Nat) (h : d = 136 + c) :
    s + BitVec.ofNat 64 d + 64#64 * BitVec.ofNat 64 k = s + 136#64 + BitVec.ofNat 64 (64 * k + c) := by
  subst h; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_mul]; omega

theorem aw0 (s : Word) (k : Nat) :
    s + 136#64 + 64#64 * BitVec.ofNat 64 k = s + 136#64 + BitVec.ofNat 64 (64 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_mul]

theorem ax (x : Word) (k q : Nat) :
    x + 8#64 * BitVec.ofNat 64 k + BitVec.ofNat 64 q = x + BitVec.ofNat 64 (8 * k + q) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_mul]; omega

theorem ax0 (x : Word) (k : Nat) : x + 8#64 * BitVec.ofNat 64 k = x + BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_mul]

theorem add_sub_left (P A : Word) : P + A - P = A := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

/-- **R's declared term at chunk `k`** (as the explored body forms it) is eight more terms of
    `pd` (`Person.Conv.FastPath.PairDot.pd8`). -/
theorem chunk_eq (M : Word → Byte) (s x : Word) (k : Nat) :
    loadVal .ld M (s + 136#64 + 64#64 * BitVec.ofNat 64 k) *
            (loadVal .lb M (x + 8#64 * BitVec.ofNat 64 k) + 128#64) +
          loadVal .ld M (s + 144#64 + 64#64 * BitVec.ofNat 64 k) *
            (loadVal .lb M (x + 8#64 * BitVec.ofNat 64 k + 1#64) + 128#64) +
          loadVal .ld M (s + 152#64 + 64#64 * BitVec.ofNat 64 k) *
            (loadVal .lb M (x + 8#64 * BitVec.ofNat 64 k + 2#64) + 128#64) +
          loadVal .ld M (s + 160#64 + 64#64 * BitVec.ofNat 64 k) *
            (loadVal .lb M (x + 8#64 * BitVec.ofNat 64 k + 3#64) + 128#64) +
          loadVal .ld M (s + 168#64 + 64#64 * BitVec.ofNat 64 k) *
            (loadVal .lb M (x + 8#64 * BitVec.ofNat 64 k + 4#64) + 128#64) +
          loadVal .ld M (s + 176#64 + 64#64 * BitVec.ofNat 64 k) *
            (loadVal .lb M (x + 8#64 * BitVec.ofNat 64 k + 5#64) + 128#64) +
          loadVal .ld M (s + 184#64 + 64#64 * BitVec.ofNat 64 k) *
            (loadVal .lb M (x + 8#64 * BitVec.ofNat 64 k + 6#64) + 128#64) +
          loadVal .ld M (s + 192#64 + 64#64 * BitVec.ofNat 64 k) *
            (loadVal .lb M (x + 8#64 * BitVec.ofNat 64 k + 7#64) + 128#64) =
      Person.Conv.FastPath.PairDot.pd M x (s + 136#64) (8 * (k + 1)) - Person.Conv.FastPath.PairDot.pd M x (s + 136#64) (8 * k) := by
  rw [Person.Conv.FastPath.PairDot.pd8, aw0, aw s k 8 144 rfl, aw s k 16 152 rfl, aw s k 24 160 rfl,
    aw s k 32 168 rfl, aw s k 40 176 rfl, aw s k 48 184 rfl, aw s k 56 192 rfl, ax x k 1, ax x k 2,
    ax x k 3, ax x k 4, ax x k 5, ax x k 6, ax x k 7, ax0]
  simp only [BitVec.add_assoc]
  rw [add_sub_left]

/-! ## Memory agreement below `out` -/

/-- An address below `out` (with `out + len ≤ sp < 2^60`) is outside out ∪ zone. -/
theorem outside (y O sp len : Word) (hy : y.toNat < O.toNat) (hO : O.toNat + len.toNat ≤ sp.toNat)
    (hsp : sp.toNat < 2 ^ 60) :
    ¬ (y - O).toNat < len.toNat ∧ ¬ (y - (sp - 0#64)).toNat < 0 + 2384 := by
  have h0 : sp - 0#64 = sp := by simp
  rw [h0, BitVec.toNat_sub, BitVec.toNat_sub]
  constructor <;> omega

theorem lw_congr (MA MB : Word → Byte) (a : Word)
    (h : ∀ t, t < 4 → MB (a + BitVec.ofNat 64 t) = MA (a + BitVec.ofNat 64 t)) :
    loadVal .lw MB a = loadVal .lw MA a := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  have e0 : a + BitVec.ofNat 64 0 = a := by simp
  have e2 : a + 1 + 1 = a + BitVec.ofNat 64 2 := by bv_omega
  have e3 : a + 1 + 1 + 1 = a + BitVec.ofNat 64 3 := by bv_omega
  have h1' : MB (a + 1) = MA (a + 1) := h1
  rw [e0] at h0
  simp only [loadVal, readLE]
  rw [e3, e2, h0, h1', h2, h3]

theorem addw_congr (a X : Word) : evalRW .addw a X = evalRW .addw a (evalRW .addw X 0#64) := by
  simp only [evalRW, NoCompiler.w32]
  bv_decide

end Person.Conv.FastPath.Reorder.Links
