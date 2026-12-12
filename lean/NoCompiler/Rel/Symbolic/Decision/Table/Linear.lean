import NoCompiler.Rel.Symbolic.Decision.Table.Normalized
import NoCompiler.Rel.Symbolic.Arithmetic.Decide
import NoCompiler.Rel.Symbolic.LemmaSound
import NoCompiler.Rel.Symbolic.RwFacts

/-! The linear entries of a decision table, each refuted once (`ref`, e.g. `refutes`) with its
claim negated: the table is then `TabNOk`. Each query is the entry's few literals, not a path. -/
namespace NoCompiler.Rel

/-- The entry's premises and its claim negated, normalised. -/
def TabN.query (e : Path × Tm × Bool) : List (Tm × Bool) :=
  e.1.map normLit ++ [normLit (e.2.1, !e.2.2)]

def linOk (ref : List (Tm × Bool) → Bool) (tab : TabN) : Bool :=
  tab.all fun e => ref (TabN.query e)

theorem linOk_sound {ref : List (Tm × Bool) → Bool} (href : RefSound ref) {tab : TabN}
    (h : linOk ref tab = true) : TabNOk tab := by
  intro e he ρ hP
  have hq := List.all_eq_true.1 h e he
  cases hb : e.2.1.B ρ == e.2.2 with
  | true => exact beq_iff_eq.1 hb
  | false =>
    exfalso
    apply href _ hq ρ
    intro q hq'
    simp only [TabN.query, List.mem_append, List.mem_map, List.mem_singleton] at hq'
    rcases hq' with ⟨q0, hq0, rfl⟩ | rfl
    · exact normLit_B ρ q0 (hP q0 hq0)
    · apply normLit_B ρ
      revert hb; cases e.2.1.B ρ <;> cases e.2.2 <;> simp

/-- Two tables proved apart (linear entries by `linOk`, the rest by hand) together. -/
theorem TabNOk.append {t1 t2 : TabN} (h1 : TabNOk t1) (h2 : TabNOk t2) : TabNOk (t1 ++ t2) := by
  intro e he
  rcases List.mem_append.1 he with he | he
  · exact h1 e he
  · exact h2 e he

end NoCompiler.Rel

namespace NoCompiler.Rel

/-- Entries each decided by a sound decider on its own premises. -/
def decOk (d : Path → Tm → Option Bool) (tab : TabN) : Bool :=
  tab.all fun e => d (e.1.map normLit) (norm e.2.1) == some e.2.2

theorem decOk_sound {d : Path → Tm → Option Bool} (hd : DecSound d) {tab : TabN}
    (h : decOk d tab = true) : TabNOk tab := by
  intro e he ρ hP
  have hq := beq_iff_eq.1 (List.all_eq_true.1 h e he)
  have := hd ρ _ _ _ hq (fun q hq' => by
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq'
    exact normLit_B ρ q0 (hP q0 hq0))
  rwa [norm_B] at this

/-- Check a row using its ordered equality premises, with a final lookup of the rewritten claim. -/
def rewriteCheck (e : Path × Tm × Bool) : Bool :=
  let rewrite := rwP e.1
  Path.lookup (e.1.map (fun q => normLit (rewrite q.1, q.2))) (norm (rewrite e.2.1)) == some e.2.2

theorem rewriteChecks_sound {tab : TabN} (h : tab.all rewriteCheck = true) : TabNOk tab := by
  intro e he ρ hP
  have result := beq_iff_eq.1 (List.all_eq_true.1 h e he)
  have value := lookup_sound ρ _ _ _ result (fun q hq => by
    obtain ⟨source, member, rfl⟩ := List.mem_map.1 hq
    apply normLit_B
    simp only [Tm.B, rwP_eval hP]
    exact hP source member)
  rw [norm_B] at value
  simpa only [Tm.B, rwP_eval hP] using value

private def factors : Tm → List Tm
  | .rop .mul a b => factors a ++ factors b
  | .lit w => if w = 1 then [] else [.lit w]
  | t => [t]

private def product (ρ : Env) (xs : List Tm) : Word :=
  xs.foldr (fun a z => a.W ρ * z) 1

private theorem product_append (ρ : Env) (xs ys : List Tm) :
    product ρ (xs ++ ys) = product ρ xs * product ρ ys := by
  induction xs with
  | nil => simp [product]
  | cons a xs ih =>
    simp only [List.cons_append, product, List.foldr_cons] at ih ⊢
    rw [ih, BitVec.mul_assoc]

private theorem factors_eval (ρ : Env) (t : Tm) : product ρ (factors t) = t.W ρ := by
  induction t with
  | rop op a b ha hb =>
    cases op
    case mul =>
      change product ρ (factors a ++ factors b) = _
      rw [product_append, ha, hb, Tm.W_rop]
      rfl
    all_goals simp [factors, product]
  | lit w =>
    unfold factors
    split <;> simp_all [product]
  | _ => simp [factors, product]

private def orderProduct (t : Tm) : Tm :=
  ((factors t).mergeSort (fun a b => Tm.cmp a b != .gt)).foldr (.rop .mul) (.lit 1)

private theorem orderProduct_eval (ρ : Env) (t : Tm) : (orderProduct t).W ρ = t.W ρ := by
  have fold (xs : List Tm) :
      (xs.foldr (Tm.rop .mul) (Tm.lit 1)).W ρ = product ρ xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.foldr_cons, Tm.W_rop, evalR, ih]
      rfl
  unfold orderProduct
  rw [fold, ← factors_eval ρ t]
  unfold product
  apply (List.mergeSort_perm _ _).foldr_eq'
  intro a _ b _ z
  calc
    b.W ρ * (a.W ρ * z) = (b.W ρ * a.W ρ) * z := (BitVec.mul_assoc _ _ _).symm
    _ = (a.W ρ * b.W ρ) * z := congrArg (· * z) (BitVec.mul_comm _ _)
    _ = a.W ρ * (b.W ρ * z) := BitVec.mul_assoc _ _ _

private def LinW.orderProducts (p : LinW) : LinW :=
  ⟨p.c, p.ts.foldr (fun item rest => LinW.ins item.1 (orderProduct item.2) rest) []⟩

private theorem LinW.orderProducts_eval (ρ : Env) (p : LinW) :
    p.orderProducts.eval ρ = p.eval ρ := by
  have step (xs : List (Word × Tm)) :
      LinW.evalT ρ (xs.foldr (fun item rest => LinW.ins item.1 (orderProduct item.2) rest) []) =
        LinW.evalT ρ xs := by
    induction xs with
    | nil => rfl
    | cons item xs ih => simp [LinW.evalT, LinW.evalT_ins, orderProduct_eval, ih]
  simp [LinW.orderProducts, LinW.eval, step]

-- Arithmetic inside a supplied equality is normalized only up to this product size.
private def polynomial : Tm → LinW
  | .rop .add a b => (polynomial a).add (polynomial b)
  | .rop .sub a b => (polynomial a).sub (polynomial b)
  | .rop .mul a b =>
    let p := polynomial a
    let q := polynomial b
    if p.ts.length * q.ts.length ≤ 32 then (p.mulL q).orderProducts
    else .atom (.rop .mul a b)
  | t => lin t

private theorem polynomial_eval (ρ : Env) (t : Tm) : (polynomial t).eval ρ = t.W ρ := by
  induction t with
  | rop op a b ha hb =>
    cases op <;> simp only [polynomial, lin_eval]
    · rw [LinW.eval_add, ha, hb]; rfl
    · rw [LinW.eval_sub, ha, hb]; rfl
    · split
      · rw [LinW.orderProducts_eval, LinW.eval_mulL, ha, hb]; rfl
      · exact LinW.eval_atom _ _
  | _ => simp [polynomial, lin_eval]

/-- Check an equality after the supplied rewrites, including association and distribution of products. -/
def polyRewriteCheck (e : Path × Tm × Bool) : Bool :=
  match e.2.1 with
  | .br .beq a b =>
    let rewrite := rwP e.1
    e.2.2 && ((polynomial (rewrite a)).sub (polynomial (rewrite b))).const? == some 0
  | _ => false

theorem polyRewriteChecks_sound {tab : TabN} (h : tab.all polyRewriteCheck = true) : TabNOk tab := by
  intro e he ρ hP
  have valid := List.all_eq_true.mp h e he
  unfold polyRewriteCheck at valid
  split at valid
  · rename_i a b eq
    obtain ⟨truth, zero⟩ := Bool.and_eq_true_iff.mp valid
    have same := LinW.const?_eval ρ (beq_iff_eq.mp zero)
    rw [LinW.eval_sub, polynomial_eval, polynomial_eval] at same
    simp only [Tm.W, rwP_eval hP] at same
    rw [eq, truth, Tm.B_br]
    change a.W ρ - b.W ρ = 0 at same
    have eqWords : a.W ρ = b.W ρ := by
      calc
        a.W ρ = (a.W ρ - b.W ρ) + b.W ρ := (BitVec.sub_add_cancel _ _).symm
        _ = b.W ρ := by rw [same, BitVec.add_comm]; simp
    simp [evalBr, eqWords]
  · cases valid

private def decHint (h : Hint) (P : Path) (t : Tm) : Option Bool :=
  Path.lookup (P ++ lemmaFacts [h] Path.lookup P) t

private theorem decHint_sound (h : Hint) : DecSound (decHint h) := by
  intro ρ P t b result path
  apply lookup_sound ρ _ t b result
  intro q member
  rcases List.mem_append.1 member with hp | hh
  · exact path q hp
  · exact lemmaFacts_holds lookup_sound path q hh

/-- Check each arithmetic fact with its supplied lemma instance and path lookup. -/
def hintChecksOk (entries : List (Hint × (Path × Tm × Bool))) : Bool :=
  entries.all fun e => decOk (decHint e.1) [e.2]

theorem hintChecks_sound {entries : List (Hint × (Path × Tm × Bool))}
    (ok : hintChecksOk entries = true) : TabNOk (entries.map Prod.snd) := by
  intro e member ρ path
  obtain ⟨checked, hm, rfl⟩ := List.mem_map.mp member
  have valid := List.all_eq_true.mp ok checked hm
  exact decOk_sound (decHint_sound checked.1) valid _ (by simp) ρ path

/-- An expression whose opcode alone guarantees a signed 32-bit result. -/
def signedWord32 : Tm → Bool
  | .rwop op _ _ => w32Op op
  | .ld .lw _ _ => true
  | .sh .srai _ n => decide (32 ≤ n)
  | _ => false

private theorem signedWord32_range (ρ : Env) (a : Tm) (h : signedWord32 a = true) :
    i32lo ≤ (a.W ρ).toInt ∧ (a.W ρ).toInt < 2 ^ 31 := by
  match a, h with
  | .rwop op x y, h =>
    obtain ⟨z, hz⟩ := w32_sext op h (x.W ρ) (y.W ρ)
    change i32lo ≤ (evalRW op (x.W ρ) (y.W ρ)).toInt ∧
      (evalRW op (x.W ρ) (y.W ρ)).toInt < _
    have bounds := sext32_range z
    rw [hz]
    exact ⟨bounds.1, by omega⟩
  | .ld .lw m addr, _ =>
    let z := BitVec.ofNat 32 (Machine.readLE (m.M ρ) (addr.W ρ) 4)
    change i32lo ≤ (z.signExtend 64).toInt ∧ (z.signExtend 64).toInt < _
    have bounds := sext32_range z
    exact ⟨bounds.1, by omega⟩
  | .sh .srai x n, h =>
    have hn := of_decide_eq_true h
    have divisor : (2 ^ 32 : Int) ≤ 2 ^ n :=
      Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hn)
    have lo := BitVec.le_toInt (x := x.W ρ)
    have hi := BitVec.toInt_lt (x := x.W ρ)
    change i32lo ≤ ((x.W ρ).sshiftRight n).toInt ∧
      ((x.W ρ).sshiftRight n).toInt < _
    rw [sshift_toInt]
    have p : (0 : Int) < 2 ^ n := Int.lt_of_lt_of_le (by decide : (0 : Int) < 2 ^ 32) divisor
    exact ⟨(Int.le_ediv_iff_mul_le p).mpr (by
      have mul := Int.mul_le_mul_of_nonpos_left (by decide : i32lo ≤ 0) divisor
      exact Int.le_trans mul lo), (Int.ediv_lt_iff_lt_mul p).mpr (by
      have mul := Int.mul_le_mul_of_nonneg_left divisor (by decide : (0 : Int) ≤ 2 ^ 31)
      exact Int.lt_of_lt_of_le hi mul)⟩
  | .var _, h | .hv .., h | .lit _, h | .rop .., h | .uop .., h
  | .sh .slli _ _, h | .sh .srli _ _, h | .shw .., h | .ld .ld _ _, h
  | .ld .lb _ _, h | .ld .lbu _ _, h | .ld .lh _ _, h | .ld .lhu _ _, h | .ld .lwu _ _, h
  | .br .., h | .bnot _, h | .b2w _, h | .blit _, h | .mvar _, h | .st .., h | .ite .., h | .uf .., h =>
    cases h

/-- Check the bound for each supplied term and attach the two facts to its replay. -/
def signedWord32Facts (terms : List Tm) : TabN :=
  (terms.filter signedWord32).flatMap fun a =>
    [([], .br .bge a (.lit (BitVec.ofInt 64 i32lo)), true), ([], .br .blt a (.lit (2 ^ 31)), true)]

theorem signedWord32Facts_sound (terms : List Tm) : TabNOk (signedWord32Facts terms) := by
  intro e member ρ _
  obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp member
  have bounds := signedWord32_range ρ a (List.mem_filter.mp ha).2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · change !((a.W ρ).slt (BitVec.ofInt 64 i32lo)) = true
    cases cmp : (a.W ρ).slt (BitVec.ofInt 64 i32lo)
    · rfl
    · exact False.elim (Int.not_lt.mpr bounds.1 (BitVec.slt_iff_toInt_lt.mp cmp))
  · change (a.W ρ).slt (BitVec.ofNat 64 (2 ^ 31)) = true
    exact BitVec.slt_iff_toInt_lt.mpr bounds.2

/-- The signed words of a read-only array are within the indicated interval. -/
def SignedWordArray (mem : Mem) (base count : Word) (lo hi : Int) : Prop :=
  ∀ i : Word, i < count →
    let value := (loadVal .lw mem (base + 4 * i)).toInt
    lo ≤ value ∧ value ≤ hi

/-- Check the supplied index for a load using the same decision table as the path. -/
def arrayIndexOk (dec : Path → Tm → Option Bool) (P : Path)
    (base count addr index : Tm) : Bool :=
  dec P (norm (NLemma.eqT addr (NLemma.addT base (NLemma.mulT (.lit 4) index)))) == some true &&
    dec P (norm (NLemma.ltT index count)) == some true

theorem arrayIndexOk_sound {dec : Path → Tm → Option Bool} (sound : DecSound dec)
    {P : Path} {ρ : Env} (path : P.Holds ρ) {base count addr index : Tm}
    (checked : arrayIndexOk dec P base count addr index = true)
    {mem : Mem} {lo hi : Int} (array : SignedWordArray mem (base.W ρ) (count.W ρ) lo hi) :
    lo ≤ (loadVal .lw mem (addr.W ρ)).toInt ∧ (loadVal .lw mem (addr.W ρ)).toInt ≤ hi := by
  simp only [arrayIndexOk, Bool.and_eq_true, beq_iff_eq] at checked
  have address := sound ρ P _ true checked.1 path
  have bound := sound ρ P _ true checked.2 path
  rw [norm_B, NLemma.eqT_B, beq_iff_eq] at address
  rw [norm_B, NLemma.ltT_B, decide_eq_true_eq] at bound
  rw [address]
  exact array (index.W ρ) (BitVec.lt_def.mpr bound)

/-- The two range facts about a signed word loaded from an array. -/
def arrayWordBounds (mem addr : Tm) (lo hi : Word) : Path :=
  let read := Tm.ld .lw mem addr
  [(Tm.br .bge read (.lit lo), true), (Tm.br .bge (.lit hi) read, true)]

theorem wordBounds_sound {ρ : Env} {mem addr : Tm} {lo hi : Word}
    (bounds : lo.toInt ≤ (loadVal .lw (mem.M ρ) (addr.W ρ)).toInt ∧
      (loadVal .lw (mem.M ρ) (addr.W ρ)).toInt ≤ hi.toInt) :
    (arrayWordBounds mem addr lo hi).Holds ρ := by
  obtain ⟨low, high⟩ := bounds
  intro fact member
  simp only [arrayWordBounds, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · change !(loadVal .lw (mem.M ρ) (addr.W ρ)).slt lo = true
    cases h : (loadVal .lw (mem.M ρ) (addr.W ρ)).slt lo
    · rfl
    · exact False.elim (Int.not_lt.mpr low (BitVec.slt_iff_toInt_lt.mp h))
  · change !hi.slt (loadVal .lw (mem.M ρ) (addr.W ρ)) = true
    cases h : hi.slt (loadVal .lw (mem.M ρ) (addr.W ρ))
    · rfl
    · exact False.elim (Int.not_lt.mpr high (BitVec.slt_iff_toInt_lt.mp h))

theorem arrayWordBounds_sound {dec : Path → Tm → Option Bool} (sound : DecSound dec)
    {P : Path} {ρ : Env} (path : P.Holds ρ) {base count addr index mem : Tm}
    (checked : arrayIndexOk dec P base count addr index = true) {lo hi : Word}
    (array : SignedWordArray (mem.M ρ) (base.W ρ) (count.W ρ) lo.toInt hi.toInt) :
    (arrayWordBounds mem addr lo hi).Holds ρ :=
  wordBounds_sound (arrayIndexOk_sound sound path checked array)

private def countMore (k n : Tm) : Tm :=
  .br .bne (.rop .sub (.rop .sub n k) (.lit 1)) (.lit 0)

/-- The two branches of a loop whose machine counter holds the remaining count. -/
def countdownFacts (k n : Tm) : TabN :=
  let next := NLemma.addT k (.lit 1)
  let bound := (NLemma.ltT k n, true)
  [([bound, (countMore k n, true)], NLemma.ltT next n, true),
   ([bound, (countMore k n, false)], NLemma.eqT next n, true)]

theorem countdownFacts_sound (k n : Tm) : TabNOk (countdownFacts k n) := by
  have numbers (ρ : Env) (lt : (k.W ρ).toNat < (n.W ρ).toNat) :
      ((NLemma.addT k (.lit 1)).W ρ).toNat = (k.W ρ).toNat + 1 ∧
      ((n.W ρ - k.W ρ - 1 : Word).toNat = (n.W ρ).toNat - (k.W ρ).toNat - 1) := by
    have hn := (n.W ρ).isLt
    constructor
    · rw [NLemma.addT_W]
      change ((k.W ρ).toNat + 1) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    · have hk : k.W ρ ≤ n.W ρ := by rw [BitVec.le_def]; omega
      have one : (1 : Word) ≤ n.W ρ - k.W ρ := by
        rw [BitVec.le_def, BitVec.toNat_sub_of_le hk]
        change 1 ≤ _
        omega
      rw [BitVec.toNat_sub_of_le one, BitVec.toNat_sub_of_le hk]
      rfl
  have guard (ρ : Env) : (countMore k n).B ρ =
      ((n.W ρ - k.W ρ - 1 : Word) != 0) := rfl
  intro e member ρ holds
  simp only [countdownFacts, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have lt := holds (NLemma.ltT k n, true) (List.mem_cons_self)
    have more := holds (countMore k n, true) (List.mem_cons_of_mem _ List.mem_cons_self)
    change (NLemma.ltT k n).B ρ = true at lt
    change (countMore k n).B ρ = true at more
    change (NLemma.ltT (NLemma.addT k (.lit 1)) n).B ρ = true
    rw [NLemma.ltT_B, decide_eq_true_eq] at lt
    obtain ⟨step, left⟩ := numbers ρ lt
    rw [guard, bne_iff_ne] at more
    have positive : ((n.W ρ - k.W ρ - 1 : Word).toNat) ≠ 0 :=
      fun h => more (BitVec.eq_of_toNat_eq h)
    rw [left] at positive
    rw [NLemma.ltT_B, decide_eq_true_eq, step]
    omega
  · have lt := holds (NLemma.ltT k n, true) (List.mem_cons_self)
    have last := holds (countMore k n, false) (List.mem_cons_of_mem _ List.mem_cons_self)
    change (NLemma.ltT k n).B ρ = true at lt
    change (countMore k n).B ρ = false at last
    change (NLemma.eqT (NLemma.addT k (.lit 1)) n).B ρ = true
    rw [NLemma.ltT_B, decide_eq_true_eq] at lt
    obtain ⟨step, left⟩ := numbers ρ lt
    rw [guard, bne_eq_false_iff_eq] at last
    have zero := congrArg BitVec.toNat last
    rw [left] at zero
    rw [NLemma.eqT_B, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [step]
    change _ = 0 at zero
    omega

/-- Nonwrapping input reads for a map that packs two adjacent byte rows. -/
theorem pack_read_bounds (src dst count k : Word) (capacity offset : Nat)
    (small : count.toNat ≤ capacity)
    (index : k.toNat < count.toNat)
    (space : dst.toNat + offset + 8 * capacity < 2 ^ 64)
    (offsetPos : 0 < offset)
    (srcNoWrap : src.toNat ≤ (src + 2 * count).toNat)
    (before : (src + 2 * count).toNat ≤ dst.toNat) :
    (src + k).toNat < (dst + BitVec.ofNat 64 offset).toNat ∧
    (src + count + k).toNat < (dst + BitVec.ofNat 64 offset).toNat ∧
    (dst + BitVec.ofNat 64 offset).toNat <
      (dst + BitVec.ofNat 64 offset + 8 * count).toNat := by
  have count2 : (2 * count : Word).toNat = 2 * count.toNat := by
    rw [BitVec.toNat_mul]
    change (2 * count.toNat) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have count8 : (8 * count : Word).toNat = 8 * count.toNat := by
    rw [BitVec.toNat_mul]
    change (8 * count.toNat) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have whole : src.toNat + 2 * count.toNat < 2 ^ 64 := by
    rw [BitVec.toNat_add, count2] at srcNoWrap
    have hs := src.isLt
    apply Classical.byContradiction
    intro outside
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at srcNoWrap
    omega
  rw [BitVec.toNat_add, count2, Nat.mod_eq_of_lt whole] at before
  have start : (dst + BitVec.ofNat 64 offset).toNat = dst.toNat + offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have first : (src + k).toNat = src.toNat + k.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have row : (src + count).toNat = src.toNat + count.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have second : (src + count + k).toNat = src.toNat + count.toNat + k.toNat := by
    rw [BitVec.toNat_add, row, Nat.mod_eq_of_lt (by omega)]
  have endNat : (dst + BitVec.ofNat 64 offset + 8 * count).toNat = dst.toNat + offset + 8 * count.toNat := by
    rw [BitVec.toNat_add, start, count8, Nat.mod_eq_of_lt (by omega)]
  rw [first, second, start, endNat]
  omega

def packBoundsFacts (src dst k count : Tm) (offset capacity ceiling : Nat) : TabN :=
  let lit := fun n => Tm.lit (BitVec.ofNat 64 n)
  let twice := NLemma.addT src (NLemma.mulT (lit 2) count)
  let base := NLemma.addT dst (lit offset)
  let finish := NLemma.addT base (NLemma.mulT (lit 8) count)
  let bound := (NLemma.leT count (lit capacity), true)
  let path := [(NLemma.ltT k count, true), bound, (NLemma.ltT dst (lit ceiling), true),
    (NLemma.leT twice dst, true), (NLemma.leT src twice, true)]
  [(path, NLemma.ltT (NLemma.addT src k) base, true),
   (path, NLemma.ltT (NLemma.addT (NLemma.addT src count) k) base, true),
   (path, NLemma.ltT base finish, true),
   ([bound], NLemma.ltT count (lit ((2 ^ 64 - 1) / 8)), true),
   ([], NLemma.ltT k (lit 0), false)]

theorem packBoundsFacts_sound (src dst k count : Tm) {offset capacity ceiling : Nat}
    (positive : 0 < offset) (size : capacity < (2 ^ 64 - 1) / 8)
    (space : ceiling + offset + 8 * capacity < 2 ^ 64) :
    TabNOk (packBoundsFacts src dst k count offset capacity ceiling) := by
  intro e member ρ holds
  have ns : capacity < 2 ^ 64 := by omega
  have nd : ceiling < 2 ^ 64 := by omega
  have facts (conditions : ∀ p ∈
      [(NLemma.ltT k count, true),
       (NLemma.leT count (.lit (BitVec.ofNat 64 capacity)), true),
       (NLemma.ltT dst (.lit (BitVec.ofNat 64 ceiling)), true),
       (NLemma.leT (NLemma.addT src (NLemma.mulT (.lit 2) count)) dst, true),
       (NLemma.leT src (NLemma.addT src (NLemma.mulT (.lit 2) count)), true)], p.1.B ρ = p.2) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      NLemma.leT_B, NLemma.ltT_B, Tm.W_lit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ns,
      Nat.mod_eq_of_lt nd, decide_eq_true_eq] at conditions
    obtain ⟨index, small, d, before, forward⟩ := conditions
    exact pack_read_bounds (src.W ρ) (dst.W ρ) (count.W ρ) (k.W ρ) capacity offset
      small index (by omega) positive forward before
  simp only [packBoundsFacts, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · rw [NLemma.ltT_B, decide_eq_true_eq]
    exact (facts holds).1
  · rw [NLemma.ltT_B, decide_eq_true_eq]
    exact (facts holds).2.1
  · rw [NLemma.ltT_B, decide_eq_true_eq]
    exact (facts holds).2.2
  · have h := holds _ List.mem_cons_self
    simp only [NLemma.leT_B, Tm.W_lit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ns,
      decide_eq_true_eq] at h
    simp only [NLemma.ltT_B, Tm.W_lit, BitVec.toNat_ofNat, decide_eq_true_eq]
    omega
  · simp only [NLemma.ltT_B, Tm.W_lit, BitVec.toNat_ofNat, Nat.zero_mod]
    exact decide_eq_false (Nat.not_lt_zero _)

end NoCompiler.Rel
