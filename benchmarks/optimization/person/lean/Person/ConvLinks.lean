import Person.ConvSum
import Person.ConvAddr
import NoCompiler.Rel.Reorder.Sum

/-! # ConvPerChannel's reorder links: the arithmetic

The reorder certificate (conv/reorder.cert) links the two units' inner sums, conditional on the
compared cells being the same (`link if …`): the candidate's lane of `nc_pair_dot`'s result is the
original's `ic` sum of that channel. `ReorderCert.LinksOk` is proved by hand (Person.ConvReorder);
these are its arithmetic steps, over plain words:
- `cell_inj`: equal row-major cells (no wrap) have equal pixel and channel;
- `pd_fold`: the declared fold of `nc_pair_dot`'s 8-term chunks is `ConvPairDot.pd`;
- `orig_fold`: the declared `addw` fold of the original's terms is the sign extension of the
  32-bit sum (`wfold_addw`);
- `lane_lo_eq` / `lane_hi_eq`: the candidate's two lanes (as it extracts them) are the two
  channels' sums, sign-extended (`ConvFuse`, the 24-bit lane bound).
-/

namespace Person.ConvLinks
open NoCompiler NoCompiler.Rel.Reorder Person.ConvCell Person.ConvFuse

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
    (hf : ∀ k, k < n → f k = ConvPairDot.pd M x w (8 * (k + 1)) - ConvPairDot.pd M x w (8 * k)) :
    wfold (· + ·) 0 f n = ConvPairDot.pd M x w (8 * n) := by
  rw [fold_tele (fun k => ConvPairDot.pd M x w (8 * k)) n f 0 hf]
  simp [ConvPairDot.pd]

theorem wsum32_eq : ∀ (n : Nat) (f : Nat → Word), wsum32 f n = ConvSum.wsum32 f n
  | 0, _ => rfl
  | n + 1, f => by rw [wsum32, ConvSum.wsum32, wsum32_eq n]

/-- **The original's fold** (`addw`, at least one term): the sign extension of the 32-bit sum. -/
theorem orig_fold (G : Nat → Word) (n : Nat) (hn : 0 < n) :
    wfold (evalRW .addw) 0 G n = (ConvSum.wsum32 G n).signExtend 64 := by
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
  simp only [oterm, evalRW, NoCompiler.w32, ConvSum.lb_eq, s8]
  exact ConvSum.orig_term _ _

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
  rw [orig_fold _ D hD, ConvSum.orig_sum M x f _ D (fun i _ => oterm_low M x f i)]

/-- The candidate's declared fold, over a buffer holding the packed pair, is `pdot`. -/
theorem cand_val (M : Word → Byte) (x w f0 f1 : Word) (D8 : Nat) (chunk : Nat → Word)
    (hchunk : ∀ k, k < D8 → chunk k =
      ConvPairDot.pd M x w (8 * (k + 1)) - ConvPairDot.pd M x w (8 * k))
    (hbuf : ∀ i, i < 8 * D8 →
      loadVal .ld M (w + BitVec.ofNat 64 (8 * i)) = wpk M f0 f1 i) :
    wfold (· + ·) 0 chunk D8 = pdot M x f0 f1 (8 * D8) := by
  rw [pd_fold M x w D8 chunk hchunk, ConvSum.pd_pdot M x w f0 f1 _ hbuf]

/-- The memories agree on the pixel's input row and the two filter rows. -/
def Agree (ML MR : Word → Byte) (x f0 f1 : Word) (D : Nat) : Prop :=
  ∀ i, i < D → MR (x + BitVec.ofNat 64 i) = ML (x + BitVec.ofNat 64 i) ∧
    MR (f0 + BitVec.ofNat 64 i) = ML (f0 + BitVec.ofNat 64 i) ∧
    MR (f1 + BitVec.ofNat 64 i) = ML (f1 + BitVec.ofNat 64 i)

/-- **The low link**: the candidate's low lane of its fold is the original's fold of row `f0`. -/
theorem lo_link (ML MR : Word → Byte) (x w f0 f1 : Word) (D8 : Nat) (hD8 : 0 < D8) (h32 : D8 ≤ 32)
    (chunk : Nat → Word)
    (hchunk : ∀ k, k < D8 → chunk k =
      ConvPairDot.pd MR x w (8 * (k + 1)) - ConvPairDot.pd MR x w (8 * k))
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
      ConvPairDot.pd MR x w (8 * (k + 1)) - ConvPairDot.pd MR x w (8 * k))
    (hbuf : ∀ i, i < 8 * D8 → loadVal .ld MR (w + BitVec.ofNat 64 (8 * i)) = wpk MR f0 f1 i)
    (hag : Agree ML MR x f0 f1 (8 * D8)) :
    evalRW .addw ((wfold (· + ·) 0 chunk D8 - ((wfold (· + ·) 0 chunk D8) <<< 40).sshiftRight 40) >>> 24)
        0 =
      wfold (evalRW .addw) 0 (oterm ML x f1) (8 * D8) := by
  rw [cand_val MR x w f0 f1 D8 chunk hchunk hbuf, orig_val ML x f1 _ (by omega),
    ← dot_congr _ (fun i hi => ⟨(hag i hi).1, (hag i hi).2.2⟩), ← lane_hi_eq MR x f0 f1 _ (by omega)]
  simp only [evalRW, NoCompiler.w32]; congr 1; exact BitVec.add_zero _

end Person.ConvLinks
