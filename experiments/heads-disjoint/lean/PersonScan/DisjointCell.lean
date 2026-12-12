import PersonScan.DisjointNestRuleP
import Person.Conv.Arithmetic.Finish
open NoCompiler.ISA.RV64

/-! The `cell` argument of `disjoint_nest_of_visitsP`, for any models that
imply the closed-form output byte `convByte` at the visited cells.
`convByte` reads only the input, filter, multiplier, shift and bias arrays.
The operand gap facts of the left cut put them outside the output, and
`ArraysOutsideZone` puts them outside the stack zone. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Fast
open Person.Conv.FastPath.Compare (accL fW xIn sb bsum)
open Person.ConvNest (opT mEnv)
open Person.Conv.FinalImage (cLc cRcF)
open Person.ConvHot (Drc)

private abbrev M := PairCellReorder.mach
private abbrev L := DisjointLeftVisit.spec
private abbrev R := rightNestSpec
private abbrev C := PairCellReorder.originalCert

/-- Output byte `i` of the convolution as a function of the memory: pixel `i / OD`,
channel `i % OD`, accumulated over the depth `D` and finished with requant's contract. -/
def convByte (w : Nat → Word) (m : Word → Byte) (i : Nat) : Byte :=
  finU w m (i % (w 30).toNat)
    (accL (w 31).toNat (fW m (w 16) (w 31).toNat (i % (w 30).toNat))
      (xIn m (w 14) (w 31).toNat (i / (w 30).toNat)))

/-- The index of an output address. -/
def outIndex (w : Nat → Word) (x : Word) : Nat := (x - C.out.W (env0 w)).toNat

/-- A left visit writes the closed-form byte at its cell (read from its start state). -/
def LeftCellOut (w : Nat → Word) (u u' : State) : Prop :=
  ∀ x ∈ L.addrs M u, u'.mem x = convByte w u.mem (outIndex w x)

/-- A right visit writes the closed-form byte at both of its cells. -/
def RightCellOut (w : Nat → Word) (v v' : State) : Prop :=
  ∀ x ∈ R.addrs M v, v'.mem x = convByte w v.mem (outIndex w x)

/-- Entry-word facts the cut does not carry: the shape bounds and the source
arrays outside the stack zone. -/
structure ArraysOutsideZone (w : Nat → Word) : Prop where
  height : (w 3).toNat ≤ 128
  width : (w 4).toNat ≤ 128
  channels : (w 30).toNat ≤ 256
  depth : (w 31).toNat ≤ 256
  zone : ∀ i k size, (i, k, size) ∈ OperandGapFacts.sources →
    ∀ y, (y - w k).toNat < (size.W (env0 w)).toNat → ¬ L.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w y

private theorem bsum_congr' {n : Nat} : ∀ (k : Nat) {g g' : Nat → BitVec n},
    (∀ t, t < k → g t = g' t) → bsum k g = bsum k g'
  | 0, _, _, _ => rfl
  | k + 1, g, g', h => by
    show bsum k g + g k = bsum k g' + g' k
    rw [bsum_congr' k (fun t ht => h t (by omega)), h k (by omega)]

private theorem opT_congr' {m m' : Word → Byte} (oc : Nat) (B : Word)
    (h : ∀ i, i < 4 → m (evalR .sh2add (BitVec.ofNat 64 oc) B + BitVec.ofNat 64 i) =
      m' (evalR .sh2add (BitVec.ofNat 64 oc) B + BitVec.ofNat 64 i)) :
    (opT oc B).W (mEnv m) = (opT oc B).W (mEnv m') := by
  simp only [opT, Tm.W, Tm.eval, mEnv, V.W_w, V.M_m]
  simp only [loadVal]
  rw [readLE_congr 4 _ h]

private theorem finU_congr' {w : Nat → Word} {m m' : Word → Byte} {oc : Nat} {a : BitVec 32}
    (h11 : (opT oc (w 11)).W (mEnv m) = (opT oc (w 11)).W (mEnv m'))
    (h12 : (opT oc (w 12)).W (mEnv m) = (opT oc (w 12)).W (mEnv m'))
    (h17 : (opT oc (w 17)).W (mEnv m) = (opT oc (w 17)).W (mEnv m')) :
    finU w m oc a = finU w m' oc a := by
  unfold finU
  rw [finTU_W (ρ := finEnvU w m oc a) (m := m') (w0 := w) (oc := oc) (a := a) rfl]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [finEnvU, Person.ConvNest.finEnv, h11, h12, h17]

private theorem offset_toNat (n : Nat) (B : Word) (h : n < 2 ^ 64) :
    (B + BitVec.ofNat 64 n - B).toNat = n := by
  have e : B + BitVec.ofNat 64 n - B = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem word_toNat (oc j : Nat) (B : Word) (h : 4 * oc + j < 2 ^ 64) :
    (evalR .sh2add (BitVec.ofNat 64 oc) B + BitVec.ofNat 64 j - B).toNat = 4 * oc + j := by
  have e : evalR .sh2add (BitVec.ofNat 64 oc) B + BitVec.ofNat 64 j - B =
      BitVec.ofNat 64 (4 * oc + j) := by
    simp only [evalR]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem idx_lt {j k A B : Nat} (hj : j < A) (hk : k < B) : j * B + k < A * B := by
  have : (j + 1) * B ≤ A * B := Nat.mul_le_mul_right B hj
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

theorem out_eq : C.out = .var 29 := by decide +kernel
theorem len_eq : C.len = .rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30) := by decide +kernel

/-- A byte of a source array is outside the output and the zone. -/
theorem source_agree {w : Nat → Word} {m m' : Word → Byte}
    (gaps : ∀ f ∈ OperandGapFacts.facts, f.B (env0 w) = true) (arrays : ArraysOutsideZone w)
    (agree : ∀ y, ¬ (y - C.out.W (env0 w)).toNat < (C.len.W (env0 w)).toNat →
      ¬ L.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w y → m y = m' y)
    {i k : Nat} {size : Tm} (source : (i, k, size) ∈ OperandGapFacts.sources)
    {y : Word} (inside : (y - w k).toNat < (size.W (env0 w)).toNat) : m y = m' y := by
  apply agree y _ (arrays.zone i k size source y inside)
  have outside := OperandGapFacts.outside_output gaps source (x := y) inside
  rw [Person.ConvNest.oT_eq, Person.ConvNest.lT_eq] at outside
  rw [out_eq, len_eq]
  exact outside

/-- The closed form at an output index reads memory only in the source arrays. -/
theorem convByte_congr {w : Nat → Word} {m m' : Word → Byte}
    (gaps : ∀ f ∈ OperandGapFacts.facts, f.B (env0 w) = true) (arrays : ArraysOutsideZone w)
    (agree : ∀ y, ¬ (y - C.out.W (env0 w)).toNat < (C.len.W (env0 w)).toNat →
      ¬ L.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w y → m y = m' y)
    {i : Nat} (hi : i < (w 3).toNat * (w 4).toNat * (w 30).toNat) :
    convByte w m i = convByte w m' i := by
  have hH := arrays.height
  have hW := arrays.width
  have hOD := arrays.channels
  have hD := arrays.depth
  have odPos : 0 < (w 30).toNat := by
    rcases Nat.eq_zero_or_pos (w 30).toNat with h | h
    · rw [h, Nat.mul_zero] at hi; omega
    · exact h
  have oc : i % (w 30).toNat < (w 30).toNat := Nat.mod_lt _ odPos
  have px : i / (w 30).toNat < (w 3).toNat * (w 4).toNat := by
    rw [Nat.div_lt_iff_lt_mul odPos]; exact hi
  have hw : (w 3).toNat * (w 4).toNat ≤ 128 * 128 := Nat.mul_le_mul hH hW
  have hwd : (w 3).toNat * (w 4).toNat * (w 31).toNat ≤ 128 * 128 * 256 := Nat.mul_le_mul hw hD
  have hcd : (w 30).toNat * (w 31).toNat ≤ 256 * 256 := Nat.mul_le_mul hOD hD
  have inputSize : ((Tm.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 31)).W (env0 w)).toNat =
      (w 3).toNat * (w 4).toNat * (w 31).toNat := by
    simp only [Tm.W_rop, Tm.W_var, evalR]
    change (w 3 * w 4 * w 31).toNat = _
    have inner : (w 3 * w 4).toNat = (w 3).toNat * (w 4).toNat :=
      Person.Conv.FastPath.Reorder.Links.toNat_mul_lt _ _ (Nat.lt_of_le_of_lt hw (by decide))
    rw [Person.Conv.FastPath.Reorder.Links.toNat_mul_lt _ _ (by rw [inner]; exact Nat.lt_of_le_of_lt hwd (by decide)),
      inner]
  have filterSize : ((Tm.rop .mul (.var 30) (.var 31)).W (env0 w)).toNat =
      (w 30).toNat * (w 31).toNat := by
    simp only [Tm.W_rop, Tm.W_var, evalR]
    change (w 30 * w 31).toNat = _
    rw [Person.Conv.FastPath.Reorder.Links.toNat_mul_lt _ _ (by omega)]
  have wordSize : ((Tm.rop .mul (.lit 4) (.var 30)).W (env0 w)).toNat = 4 * (w 30).toNat := by
    simp only [Tm.W_rop, Tm.W_var, Tm.W_lit, evalR]
    change (4#64 * w 30).toNat = _
    rw [Person.Conv.FastPath.Reorder.Links.toNat_mul_lt _ _ (by change 4 * (w 30).toNat < 2 ^ 64; omega)]
    rfl
  have word (k : Nat) (hk : (1, k, Tm.rop .mul (.lit 4) (.var 30)) ∈ OperandGapFacts.sources ∨
      (2, k, Tm.rop .mul (.lit 4) (.var 30)) ∈ OperandGapFacts.sources ∨
      (8, k, Tm.rop .mul (.lit 4) (.var 30)) ∈ OperandGapFacts.sources) :
      (opT (i % (w 30).toNat) (w k)).W (mEnv m) = (opT (i % (w 30).toNat) (w k)).W (mEnv m') := by
    apply opT_congr'
    intro j hj
    have inside : (evalR .sh2add (BitVec.ofNat 64 (i % (w 30).toNat)) (w k) +
        BitVec.ofNat 64 j - w k).toNat < 4 * (w 30).toNat := by
      rw [word_toNat _ _ _ (by omega)]; omega
    rw [← wordSize] at inside
    rcases hk with hk | hk | hk
    · exact source_agree gaps arrays agree hk inside
    · exact source_agree gaps arrays agree hk inside
    · exact source_agree gaps arrays agree hk inside
  have filter : ∀ k, k < (w 31).toNat →
      fW m (w 16) (w 31).toNat (i % (w 30).toNat) k =
        fW m' (w 16) (w 31).toNat (i % (w 30).toNat) k := by
    intro k hk
    unfold fW sb
    have lt := idx_lt oc hk
    have inside := offset_toNat (i % (w 30).toNat * (w 31).toNat + k) (w 16) (by omega)
    rw [source_agree gaps arrays agree (i := 6) (k := 16) (size := .rop .mul (.var 30) (.var 31)) (by decide) (by rw [inside, filterSize]; exact lt)]
  have input : ∀ k, k < (w 31).toNat →
      xIn m (w 14) (w 31).toNat (i / (w 30).toNat) k =
        xIn m' (w 14) (w 31).toNat (i / (w 30).toNat) k := by
    intro k hk
    unfold xIn sb
    have lt := idx_lt px hk
    have inside := offset_toNat (i / (w 30).toNat * (w 31).toNat + k) (w 14) (by omega)
    rw [source_agree gaps arrays agree (i := 4) (k := 14) (size := .rop .mul (.rop .mul (.var 3) (.var 4)) (.var 31)) (by decide) (by rw [inside, inputSize]; exact lt)]
  have acc : accL (w 31).toNat (fW m (w 16) (w 31).toNat (i % (w 30).toNat))
        (xIn m (w 14) (w 31).toNat (i / (w 30).toNat)) =
      accL (w 31).toNat (fW m' (w 16) (w 31).toNat (i % (w 30).toNat))
        (xIn m' (w 14) (w 31).toNat (i / (w 30).toNat)) := by
    unfold accL
    apply bsum_congr'
    intro k hk
    rw [filter k hk, input k hk]
  unfold convByte
  rw [acc]
  exact finU_congr' (word 11 (Or.inl (by decide))) (word 12 (Or.inr (Or.inl (by decide))))
    (word 17 (Or.inr (Or.inr (by decide))))

/-- The left cut carries the operand gap facts at the entry words. -/
theorem gaps_of_left {w : Nat → Word} {N k : Nat} {u : State}
    (inv : L.Inv M NoCompiler.ISA.RV64.Rel.Lowered.isa w N k u) : ∀ f ∈ OperandGapFacts.facts, f.B (env0 w) = true := by
  obtain ⟨ρ, cut, _, _, regs, _⟩ := inv
  have facts := cut.2.2.2.2.2.2.2.2.2.2
  have sub : OperandGapFacts.facts.all (L.C.facts.contains ·) = true := by decide +kernel
  exact OperandGapFacts.stable (a := ρ) (b := env0 w) regs
    (fun f hf => facts f (List.contains_iff_mem.mp (List.all_eq_true.mp sub f hf)))

/-- **The cell argument** of `disjoint_nest_of_visitsP`. -/
theorem disjoint_cell {w : Nat → Word} {NL NR : Nat}
    {leftModel rightModel : State → State → Prop} {PL PR : State → Prop}
    (hL : ∀ u u', leftModel u u' → LeftCellOut w u u')
    (hR : ∀ v v', rightModel v v' → RightCellOut w v v')
    (arrays : ArraysOutsideZone w) :
    let a := sideP L cLc w NL leftModel PL
    let b := sideP R cRcF w NR rightModel PR
    ∀ i j u u' v v' x, a.Inv i u → b.Inv j v → a.Seg i u u' → b.Seg j v v' →
      x ∈ a.addrs u → x ∈ b.addrs v →
      (∀ y, ¬ (y - C.out.W (env0 w)).toNat < (C.len.W (env0 w)).toNat →
        ¬ L.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w y → u.mem y = v.mem y) →
      u.mem x = v.mem x → u'.mem x = v'.mem x := by
  intro a b i j u u' v v' x invU _ segU segV atU atV agree _
  have left := hL u u' segU.2.2 x atU
  have right := hR v v' segV.2.2 x atV
  have inside := spec_inside_at (NoCompiler.ISA.RV64.Rel.Lowered.symU Person.RqContract.u) DisjointLeftVisit.dec_sound
    (by decide +kernel) DisjointLeftVisit.visit_checked w invU.1 x atU
  have len : (C.len.W (env0 w)).toNat = (w 3).toNat * (w 4).toNat * (w 30).toNat := by
    rw [len_eq]
    simp only [Tm.W_rop, Tm.W_var, evalR]
    change (w 3 * w 4 * w 30).toNat = _
    have hw : (w 3).toNat * (w 4).toNat ≤ 128 * 128 := Nat.mul_le_mul arrays.height arrays.width
    have hwc : (w 3).toNat * (w 4).toNat * (w 30).toNat ≤ 128 * 128 * 256 :=
      Nat.mul_le_mul hw arrays.channels
    have inner : (w 3 * w 4).toNat = (w 3).toNat * (w 4).toNat :=
      Person.Conv.FastPath.Reorder.Links.toNat_mul_lt _ _ (Nat.lt_of_le_of_lt hw (by decide))
    rw [Person.Conv.FastPath.Reorder.Links.toNat_mul_lt _ _ (by rw [inner]; exact Nat.lt_of_le_of_lt hwc (by decide)),
      inner]
  rw [left, right]
  exact convByte_congr (gaps_of_left invU.1) arrays agree (by rw [← len]; exact inside)

end Person.Program.Linux
