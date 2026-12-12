import Person.Conv.FastPath.Left.HeadWords
import Person.Conv.Arithmetic.Below
import Person.Conv.FastPath.Reorder.Links

/-! Output/stack separation for resolving the checked left cell at a segment end. -/

namespace Person.Conv.FastPath.PairCell.Frame

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder Person.ConvNest

abbrev outCell := csL.headD (.lit 0)
def slot (off : Nat) : Tm := .rop .add (.var 2) (.lit (BitVec.ofNat 64 off))

private theorem output_bounds {ρ : Env} (head : P0L.Holds ρ) :
    (ρ.w 29).toNat ≤ (outCell.W ρ).toNat ∧ (outCell.W ρ).toNat < (ρ.w 2).toNat := by
  have h := headW head
  let O := ρ.w 29
  let len := ρ.w 3 * ρ.w 4 * ρ.w 30
  let a := outCell.W ρ
  have range : (a - O).toNat < len.toNat := by
    have bound := (Person.NestArith.cellL O _ _ _ _ _ _ _ h.b0 h.y h.x h.oc h.H h.W h.OD).1
    simpa only [a, outCell, csL_eq, List.headD, Tm.W_rop, Tm.W_var, evalR] using bound
  have aEq : a = O + (a - O) := by bv_omega
  have result := Person.NestArith.below h.O1 h.Osp range
  change (O + BitVec.ofNat 64 (a - O).toNat).toNat = _ ∧ _ < (ρ.w 2).toNat at result
  have same : BitVec.ofNat 64 (a - O).toNat = a - O := by
    apply BitVec.eq_of_toNat_eq
    exact Nat.mod_eq_of_lt (a - O).isLt
  rw [same, ← aEq] at result
  change a.toNat = O.toNat + (a - O).toNat ∧ O.toNat + (a - O).toNat < (ρ.w 2).toNat at result
  change O.toNat ≤ a.toNat ∧ a.toNat < (ρ.w 2).toNat
  exact ⟨by omega, by omega⟩

theorem separated {ρ : Env} (head : P0L.Holds ρ) {off width : Nat}
    (within : off + width ≤ 2384) :
    (disjT outCell (slot off) 1 width).B ρ = true := by
  have h := headW head
  let a := outCell.W ρ
  let b := (slot off).W ρ
  let sp := ρ.w 2
  have aBound : a.toNat < sp.toNat := (output_bounds head).2
  have spBound : sp.toNat < 2 ^ 60 := BitVec.lt_def.mp h.sp
  have bNat : b.toNat = sp.toNat + off := by
    simp only [b, slot, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [show off % 2 ^ 64 = off by exact Nat.mod_eq_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by change sp.toNat + off < 2 ^ 64; omega)
  have aNext : (a + 1#64).toNat = a.toNat + 1 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change a.toNat + 1 < 2 ^ 64; omega)
  have bLast : (b + BitVec.ofNat 64 (width - 1)).toNat = b.toNat + (width - 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      show (width - 1) % 2 ^ 64 = width - 1 by exact Nat.mod_eq_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have order₁ : (a + 1#64).ult a = false := by
    rw [BitVec.ult, aNext]
    simp
  have order₂ : b.ult (a + 1#64) = false := by
    rw [BitVec.ult, bNat, aNext]
    exact decide_eq_false (by omega)
  have order₃ : (b + BitVec.ofNat 64 (width - 1)).ult b = false := by
    rw [BitVec.ult, bLast]
    exact decide_eq_false (by omega)
  simp only [disjT, disjLits, List.foldr_cons, List.foldr_nil, orT_B, Tm.B_blit,
    Bool.or_false, Bool.or_eq_true]
  right
  simp only [andT, Tm.B_bnot, orT_B, Bool.not_or, Bool.not_not, Bool.and_eq_true,
    Tm.B_br, evalBr, Tm.W_rop, evalR, Tm.W_lit, Bool.not_eq_true']
  exact ⟨order₁, order₂, order₃⟩

/-- The current cut places each shape beyond the stack frame. Its field
loads therefore miss the output store, which lies below the frame. -/
theorem shape_separated {ρ : Env} (head : P0L.Holds ρ) {p off width : Nat} {store : Tm}
    (below : (store.W ρ).toNat + width ≤ (ρ.w 2).toNat + 2408)
    (above : Tm.bnot (.br .bltu (.var p)
      (.rop .add (.var 2) (.lit 2408))) ∈ SL.C.facts)
    (span : Tm.bnot (.br .bltu (.rop .add (.var p) (.lit 24))
      (.var p)) ∈ SL.C.facts)
    (within : off + 4 ≤ 24) :
    (disjT (.rop .add (.var p) (.lit (BitVec.ofNat 64 off))) store 4 width).B ρ = true := by
  have h := headW head
  have ha := fact_of head above
  have hs := fact_of head span
  simp only [Tm.B_bnot, Tm.B_br, evalBr, Tm.W_var, Tm.W_rop, Tm.W_lit, evalR,
    Bool.not_eq_true', BitVec.ult] at ha hs
  have hAbove : (ρ.w 2 + 2408).toNat ≤ (ρ.w p).toNat :=
    Nat.le_of_not_gt (of_decide_eq_false ha)
  have hSpan : ρ.w p ≤ ρ.w p + 24 :=
    BitVec.le_def.mpr (Nat.le_of_not_gt (of_decide_eq_false hs))
  have nowrap := Person.NestArith.nowrap hSpan
  change (ρ.w p).toNat + 24 < 2 ^ 64 at nowrap
  let a := ρ.w p + BitVec.ofNat 64 off
  let b := store.W ρ
  change b.toNat + width ≤ (ρ.w 2).toNat + 2408 at below
  have spBound : (ρ.w 2).toNat < 2 ^ 60 := BitVec.lt_def.mp h.sp
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (ρ.w 2).toNat + 2408 < 2 ^ 64; omega)]
    at hAbove
  change (ρ.w 2).toNat + 2408 ≤ (ρ.w p).toNat at hAbove
  have aNat : a.toNat = (ρ.w p).toNat + off := by
    simp only [a, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := off) (by omega), Nat.mod_eq_of_lt (by omega)]
  have aLast : (a + 3#64).toNat = a.toNat + 3 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change a.toNat + 3 < 2 ^ 64; omega)
  have bNext : (b + BitVec.ofNat 64 width).toNat = b.toNat + width := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := width) (by omega), Nat.mod_eq_of_lt (by omega)]
  have order₁ : (b + BitVec.ofNat 64 width).ult b = false := by
    rw [BitVec.ult, bNext]
    simp
  have order₂ : a.ult (b + BitVec.ofNat 64 width) = false := by
    rw [BitVec.ult, bNext, aNat]
    exact decide_eq_false (by omega)
  have order₃ : (a + 3#64).ult a = false := by
    rw [BitVec.ult, aLast]
    simp
  simp only [disjT, disjLits, List.foldr_cons, List.foldr_nil, orT_B, Tm.B_blit,
    Bool.or_false, Bool.or_eq_true]
  left
  simp only [andT, Tm.B_bnot, orT_B, Bool.not_or, Bool.not_not, Bool.and_eq_true,
    Tm.B_br, evalBr, Tm.W_rop, evalR, Tm.W_lit, Tm.W_var, Bool.not_eq_true']
  exact ⟨order₁, order₂, order₃⟩

/-- A checked table entry for a particular store in the left stack frame. -/
theorem row_sound (off width : Nat) (within : off + width ≤ 2384) :
    TabOk [(P0L, norm (disjT outCell (slot off) 1 width), true)] := by
  intro row member ρ holds
  simp only [List.mem_singleton] at member
  subst row
  exact (norm_B _ _).trans (separated holds within)

/-- The aligned eight-byte slots used by the left segment's output suffix. -/
def rows : List (Path × Tm × Bool) :=
  (List.range 30).map fun i => (P0L, norm (disjT outCell (slot (2040 + 8 * i)) 1 8), true)

theorem rows_sound : TabOk rows := by
  intro row member ρ holds
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
  have h := List.mem_range.mp hi
  exact row_sound (2040 + 8 * i) 8 (by omega) _ (List.mem_singleton_self _) ρ holds

/-- The address as it occurs in the return-to-head segment, before replacing
the output shape loads with the dimension registers. -/
def rawOut : Tm :=
  let dim (off : Word) := Tm.ld .lw (.mvar 1) (.rop .add (.var 38) (.lit off))
  .rop .add (.var 29) (.rwop .addw
    (.rop .add (.var 35) (.rwop .mulw
      (.rop .add (.var 34) (.rwop .mulw
        (.rop .add (.var 33) (.rwop .mulw (dim 8) (.var 32))) (dim 12))) (dim 16)))
    (.lit 0))

theorem rawOut_eq_of_coordinates {ρ : Env}
    (batch : ρ.w 32 = 0)
    (y : ρ.w 33 < ρ.w 3) (x : ρ.w 34 < ρ.w 4) (channel : ρ.w 35 < ρ.w 30)
    (height : ρ.w 3 ≤ 128#64) (widthBound : ρ.w 4 ≤ 128#64)
    (depth : ρ.w 30 ≤ 256#64)
    (dimH : (Tm.ld .lw (.mvar 1) (.rop .add (.var 38) (.lit 8))).W ρ = ρ.w 3)
    (dimW : (Tm.ld .lw (.mvar 1) (.rop .add (.var 38) (.lit 12))).W ρ = ρ.w 4)
    (dimOD : (Tm.ld .lw (.mvar 1) (.rop .add (.var 38) (.lit 16))).W ρ = ρ.w 30) :
    rawOut.W ρ = outCell.W ρ := by
  simp only [rawOut, outCell, csL_eq, List.headD, Tm.W_rop, Tm.W_rwop, Tm.W_var,
    Tm.W_lit, evalR]
  rw [dimH, dimW, dimOD, batch]
  have yc := BitVec.lt_def.mp y
  have xc := BitVec.lt_def.mp x
  have oc := BitVec.lt_def.mp channel
  have H : (ρ.w 3).toNat ≤ 128 := BitVec.le_def.mp height
  have W : (ρ.w 4).toNat ≤ 128 := BitVec.le_def.mp widthBound
  have OD : (ρ.w 30).toNat ≤ 256 := BitVec.le_def.mp depth
  have width := Nat.mul_le_mul (show (ρ.w 33).toNat ≤ 128 by omega) W
  have size := Nat.mul_le_mul
    (show (ρ.w 34).toNat + (ρ.w 33).toNat * (ρ.w 4).toNat ≤ 16512 by omega) OD
  rw [show evalRW .mulw (ρ.w 3) 0 = 0 by simp [evalRW, w32],
    show ρ.w 33 + (0 : Word) = ρ.w 33 by simp,
    show (0 : Word) * ρ.w 3 + ρ.w 33 = ρ.w 33 by simp]
  change ρ.w 29 + Person.Conv.Arithmetic.Address.addw
    (ρ.w 35 + Person.Conv.Arithmetic.Address.mulw (ρ.w 34 + Person.Conv.Arithmetic.Address.mulw (ρ.w 33) (ρ.w 4))
      (ρ.w 30)) 0 = _
  rw [Person.Conv.FastPath.Reorder.Links.w_ofNat (ρ.w 33), Person.Conv.FastPath.Reorder.Links.w_ofNat (ρ.w 34),
    Person.Conv.FastPath.Reorder.Links.w_ofNat (ρ.w 35), Person.Conv.FastPath.Reorder.Links.w_ofNat (ρ.w 4),
    Person.Conv.FastPath.Reorder.Links.w_ofNat (ρ.w 30),
    Person.Conv.Arithmetic.Address.mulw_ofNat _ _ (by omega), ← BitVec.ofNat_add,
    Person.Conv.Arithmetic.Address.mulw_ofNat _ _ (by omega), ← BitVec.ofNat_add,
    show (0 : Word) = BitVec.ofNat 64 0 by rfl, Person.Conv.Arithmetic.Address.addw_ofNat _ _ (by omega)]
  simp only [Nat.add_zero, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  rw [Nat.add_comm _ ((ρ.w 34).toNat), Nat.add_comm (ρ.w 35).toNat,
    BitVec.ofNat_add, BitVec.add_assoc]

theorem rawOut_eq {ρ : Env} (head : P0L.Holds ρ) : rawOut.W ρ = outCell.W ρ := by
  have h := headW head
  have dimH := eq_of_fact (fact_of head (memL
    (.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 38) (.lit 8))) (.var 3))))
  have dimW := eq_of_fact (fact_of head (memL
    (.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 38) (.lit 12))) (.var 4))))
  have dimOD := eq_of_fact (fact_of head (memL
    (.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 38) (.lit 16))) (.var 30))))
  simp only [Tm.W_var] at dimH dimW dimOD
  exact rawOut_eq_of_coordinates h.b0 h.y h.x h.oc h.H h.W h.OD dimH dimW dimOD

/-- Back-edge rank evaluation reads stack slots across the output store. -/
theorem slot_separated {ρ : Env} (head : P0L.Holds ρ) {off : Nat}
    (within : off + 8 ≤ 2384) :
    (disjT (slot off) rawOut 8 1).B ρ = true := by
  let a := outCell.W ρ
  let b := (slot off).W ρ
  let sp := ρ.w 2
  have aBound : a.toNat < sp.toNat := (output_bounds head).2
  have spBound : sp.toNat < 2 ^ 60 := BitVec.lt_def.mp (headW head).sp
  have bNat : b.toNat = sp.toNat + off := by
    simp only [b, slot, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [show off % 2 ^ 64 = off by exact Nat.mod_eq_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by change sp.toNat + off < 2 ^ 64; omega)
  have aNext : (a + 1#64).toNat = a.toNat + 1 :=
    BitVec.toNat_add _ _ |>.trans (Nat.mod_eq_of_lt (by change a.toNat + 1 < 2 ^ 64; omega))
  have bLast : (b + 7#64).toNat = b.toNat + 7 :=
    BitVec.toNat_add _ _ |>.trans (Nat.mod_eq_of_lt (by change b.toNat + 7 < 2 ^ 64; omega))
  have order₁ : (a + 1#64).ult a = false := by
    rw [BitVec.ult, aNext]
    simp
  have order₂ : b.ult (a + 1#64) = false := by
    rw [BitVec.ult, bNat, aNext]
    exact decide_eq_false (by omega)
  have order₃ : (b + 7#64).ult b = false := by
    rw [BitVec.ult, bLast]
    simp
  simp only [disjT, disjLits, List.foldr_cons, List.foldr_nil, orT_B, Tm.B_blit,
    Bool.or_false, Bool.or_eq_true]
  left
  simp only [andT, Tm.B_bnot, orT_B, Bool.not_or, Bool.not_not, Bool.and_eq_true,
    Tm.B_br, evalBr, Tm.W_rop, evalR, Tm.W_lit, Bool.not_eq_true']
  rw [rawOut_eq head]
  exact ⟨order₁, order₂, order₃⟩

def rankRows : List (Path × Tm × Bool) :=
  (List.range 30).map fun i => (P0L, norm (disjT (slot (2040 + 8 * i)) rawOut 8 1), true)

theorem rankRows_sound : TabOk rankRows := by
  intro row member ρ holds
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
  have hi' := List.mem_range.mp hi
  exact (norm_B _ _).trans (slot_separated holds (by omega))

/-- Shape fields reread when re-establishing the left cut. Their loads miss
both the output cell and the aligned frame stores. -/
def shapeRows : List (Path × Tm × Bool) :=
  let stores := (rawOut, 1) :: (List.range 30).map (fun i => (slot (2040 + 8 * i), 8))
  ([36, 37, 38] : List Nat).flatMap fun p =>
    ([8, 12, 16] : List Nat).flatMap fun off =>
      stores.map fun (b, w) =>
        (P0L, norm (disjT (.rop .add (.var p) (.lit (BitVec.ofNat 64 off))) b 4 w), true)

theorem shapeRows_sound : TabOk shapeRows := by
  intro row member ρ holds
  obtain ⟨p, hp, member⟩ := List.mem_flatMap.mp member
  obtain ⟨off, ho, member⟩ := List.mem_flatMap.mp member
  obtain ⟨⟨b, w⟩, store, rfl⟩ := List.mem_map.mp member
  have pointers : ∀ p ∈ ([36, 37, 38] : List Nat),
      Tm.bnot (.br .bltu (.var p) (.rop .add (.var 2) (.lit 2408))) ∈ SL.C.facts ∧
      Tm.bnot (.br .bltu (.rop .add (.var p) (.lit 24)) (.var p)) ∈ SL.C.facts := by
    native_decide
  have h := pointers p hp
  have within : off + 4 ≤ 24 := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    omega
  have below : (b.W ρ).toNat + w ≤ (ρ.w 2).toNat + 2408 := by
    rcases List.mem_cons.mp store with eq | mem
    · cases eq
      rw [rawOut_eq holds]
      have out := (output_bounds holds).2
      omega
    · obtain ⟨i, hi, equality⟩ := List.mem_map.mp mem
      cases equality
      have hi' := List.mem_range.mp hi
      have sp : (ρ.w 2).toNat < 2 ^ 60 := BitVec.lt_def.mp (headW holds).sp
      simp only [slot, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := 2040 + 8 * i) (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  exact (norm_B _ _).trans (shape_separated holds below h.1 h.2 within)

end Person.Conv.FastPath.PairCell.Frame
