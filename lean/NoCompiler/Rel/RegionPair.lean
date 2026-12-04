import NoCompiler.Rel.SigPre
import NoCompiler.Mem

/-!
A relational entry identifies regions by their typed byte capabilities.
The regions' addresses are evaluated separately. Only the length and
corresponding bytes are compared.
-/
namespace NoCompiler.Rel
open NoCompiler.Typed

structure RegionPair where
  left : Nat
  right : Nat
  deriving Repr

/-- Look up the unguarded byte capability at the given signature index.
A token or a guarded capability needs its own proof of a live byte range. -/
def byteCapAt (sig : Sig) (index : Nat) : Option BytesCap :=
  sig.entryCaps[index]?.bind bytesOf

private theorem byteCapAt_lookup {sig : Sig} {index : Nat} {b : BytesCap}
    (selected : byteCapAt sig index = some b) :
    sig.entryCaps[index]? = some ⟨.tt, .bytes b⟩ := by
  unfold byteCapAt at selected
  cases lookup : sig.entryCaps[index]? with
  | none => simp [lookup] at selected
  | some cap =>
    simp only [lookup, Option.bind_some] at selected
    obtain ⟨guard, kind⟩ := bytesOf_some selected
    cases cap
    simp_all

theorem byteCapAt_mem {sig : Sig} {index : Nat} {b : BytesCap}
    (selected : byteCapAt sig index = some b) : (⟨.tt, .bytes b⟩ : Cap) ∈ sig.entryCaps :=
  List.mem_of_getElem? (byteCapAt_lookup selected)

/-- Address space and range facts come from the unary typed contract on
each side, including capabilities whose length is a symbolic parameter. -/
theorem byteCapAt_bounds {sig : Sig} {index : Nat} {b : BytesCap}
    {T : TokEnv} {ι : Val} {F : TokFp} {m : Mem}
    (selected : byteCapAt sig index = some b)
    (valid : ∀ cap ∈ sig.entryCaps, cap.valid T ι F m) :
    0 ≤ b.base.eval ι ∧ 0 ≤ b.len.eval ι ∧ b.base.eval ι + b.len.eval ι ≤ 2 ^ 64 := by
  have h := valid _ (byteCapAt_mem selected)
  have h := h (show Constr.holds ι Typed.Constr.tt from rfl)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem byteCapAt_read {sig : Sig} {index : Nat} {b : BytesCap}
    {ι : Val} {F : TokFp} (selected : byteCapAt sig index = some b) :
    b.region ι ∈ sig.readRegions ι F ++ sig.writeRegions ι F := by
  have h := byteCapAt_mem selected
  cases mode : b.mode with
  | ro =>
    apply List.mem_append_left
    unfold Sig.readRegions
    apply List.mem_flatMap.mpr
    exact ⟨⟨.tt, .bytes b⟩, List.mem_filter.mpr ⟨h, by simp [Cap.exclusive, mode]⟩,
      by simp [Cap.regions, Constr.eval]⟩
  | rw =>
    apply List.mem_append_right
    unfold Sig.writeRegions
    apply List.mem_flatMap.mpr
    exact ⟨⟨.tt, .bytes b⟩, List.mem_filter.mpr ⟨h, by simp [Cap.exclusive, mode]⟩,
      by simp [Cap.regions, Constr.eval]⟩

theorem byteCapAt_write {sig : Sig} {index : Nat} {b : BytesCap}
    {ι : Val} {F : TokFp} (selected : byteCapAt sig index = some b) (mode : b.mode = .rw) :
    b.region ι ∈ sig.writeRegions ι F := by
  unfold Sig.writeRegions
  exact List.mem_flatMap.mpr ⟨⟨.tt, .bytes b⟩,
    List.mem_filter.mpr ⟨byteCapAt_mem selected, by simp [Cap.exclusive, mode]⟩,
    by simp [Cap.regions, Constr.eval]⟩

/-- The signature separates a writable capability from every other
capability. This result applies independently in the two executions. -/
theorem byteCapAt_disjoint {sig : Sig} {i j : Nat} {b c : BytesCap}
    {ι : Val} {F : TokFp} (separated : Separated ι F sig.entryCaps)
    (ne : i ≠ j) (left : byteCapAt sig i = some b) (right : byteCapAt sig j = some c)
    (mode : b.mode = .rw) :
    ∀ x, (b.region ι).mem x → ¬ (c.region ι).mem x := by
  obtain ⟨hi, bi⟩ := List.getElem_of_getElem? (byteCapAt_lookup left)
  obtain ⟨hj, cj⟩ := List.getElem_of_getElem? (byteCapAt_lookup right)
  have disjoint := separated i j hi hj ne
  rw [bi, cj] at disjoint
  intro x hx hy
  apply disjoint (by simp [Cap.exclusive, mode]) x
  · exact ⟨b.region ι, by simp [Cap.regions, Constr.eval], hx⟩
  · exact ⟨c.region ι, by simp [Cap.regions, Constr.eval], hy⟩

namespace RegionPair

def Holds (pair : RegionPair) (sigL sigR : Sig) (valL valR : Val) (memL memR : Mem) : Prop :=
  ∃ capL capR, byteCapAt sigL pair.left = some capL ∧ byteCapAt sigR pair.right = some capR ∧
    (capL.region valL).size = (capR.region valR).size ∧
    BytesAgree memL memR (capL.region valL).base (capR.region valR).base (capL.region valL).size

theorem load_agrees {memL memR : Mem} {baseL baseR : Word} {size offset : Nat}
    (bytes : BytesAgree memL memR baseL baseR size) (op : LdOp) (fits : offset + op.width ≤ size) :
    loadVal op memL (baseL + BitVec.ofNat 64 offset) =
      loadVal op memR (baseR + BitVec.ofNat 64 offset) := by
  have reads := bytes.readLE_at fits
  cases op <;> simp_all [loadVal, read8, read16, read32, read64, LdOp.width]

/-- The same symbolic offset fits each concrete range. The two base
addresses occur only in their own side's coverage judgment. -/
theorem covers_at {r : Region} {offset width : Nat} (fits : offset + width ≤ r.size) :
    r.covers (r.base + BitVec.ofNat 64 offset) width := by
  unfold Region.covers
  rw [show r.base + BitVec.ofNat 64 offset - r.base = BitVec.ofNat 64 offset by bv_omega, BitVec.toNat_ofNat]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mod_le _ _) _) fits

theorem byteCapAt_canRead {sig : Sig} {index : Nat} {b : BytesCap} {ι : Val} {F : TokFp}
    {stack : List Region} (selected : byteCapAt sig index = some b) {offset width : Nat}
    (fits : offset + width ≤ (b.region ι).size) :
    (Perm.mk (sig.readRegions ι F) (sig.writeRegions ι F ++ stack)).canRead
      ((b.region ι).base + BitVec.ofNat 64 offset) width := by
  apply Perm.canRead_of_covers (r := b.region ι)
  · simp only [← List.append_assoc]
    exact List.mem_append_left _ (byteCapAt_read selected)
  · exact covers_at fits

theorem byteCapAt_canWrite {sig : Sig} {index : Nat} {b : BytesCap} {ι : Val} {F : TokFp}
    {stack : List Region} (selected : byteCapAt sig index = some b) (mode : b.mode = .rw)
    {offset width : Nat} (fits : offset + width ≤ (b.region ι).size) :
    (Perm.mk (sig.readRegions ι F) (sig.writeRegions ι F ++ stack)).canWrite
      ((b.region ι).base + BitVec.ofNat 64 offset) width :=
  Perm.canWrite_of_covers (List.mem_append_left _ (byteCapAt_write selected mode)) (covers_at fits)

/-- Same-offset loads supply an equality in the existing term language.
The address terms can be different expressions in the two segments. -/
theorem load_fact {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val}
    {ρ : Env} {leftMem rightMem leftAddr rightAddr : Tm} {capL capR : BytesCap}
    (related : pair.Holds sigL sigR valL valR (leftMem.M ρ) (rightMem.M ρ))
    (leftCap : byteCapAt sigL pair.left = some capL)
    (rightCap : byteCapAt sigR pair.right = some capR)
    (op : LdOp) {offset : Nat} (fits : offset + op.width ≤ (capL.region valL).size)
    (atLeft : leftAddr.W ρ = (capL.region valL).base + BitVec.ofNat 64 offset)
    (atRight : rightAddr.W ρ = (capR.region valR).base + BitVec.ofNat 64 offset) :
    (Tm.br .beq (.ld op leftMem leftAddr) (.ld op rightMem rightAddr)).B ρ = true := by
  obtain ⟨bL, bR, hL, hR, _, same⟩ := related
  rw [leftCap] at hL
  rw [rightCap] at hR
  cases hL
  cases hR
  change evalBr .beq (loadVal op (leftMem.M ρ) (leftAddr.W ρ))
    (loadVal op (rightMem.M ρ) (rightAddr.W ρ)) = true
  rw [atLeft, atRight, load_agrees same op fits]
  simp [evalBr]

/-- Add a load equality to the path used by the existing relational
decision procedure. The offset can be a symbolic expression (for example
an induction variable at a loop cut). -/
theorem load_path {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val}
    {ρ : Env} {P : Path} {leftMem rightMem leftAddr rightAddr offset : Tm} {capL capR : BytesCap}
    (path : P.Holds ρ)
    (related : pair.Holds sigL sigR valL valR (leftMem.M ρ) (rightMem.M ρ))
    (leftCap : byteCapAt sigL pair.left = some capL)
    (rightCap : byteCapAt sigR pair.right = some capR)
    (op : LdOp) (fits : (offset.W ρ).toNat + op.width ≤ (capL.region valL).size)
    (atLeft : leftAddr.W ρ = (capL.region valL).base + offset.W ρ)
    (atRight : rightAddr.W ρ = (capR.region valR).base + offset.W ρ) :
    (pushLit (.br .beq (.ld op leftMem leftAddr) (.ld op rightMem rightAddr)) true P).Holds ρ := by
  have off : BitVec.ofNat 64 (offset.W ρ).toNat = offset.W ρ := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact pushLit_holds path (load_fact related leftCap rightCap op fits
    (by rw [off]; exact atLeft) (by rw [off]; exact atRight))

/-- A paired store transports the relation to the next symbolic memory. -/
theorem store {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val} {memL memR : Mem}
    (related : pair.Holds sigL sigR valL valR memL memR) {capL capR : BytesCap}
    (leftCap : byteCapAt sigL pair.left = some capL)
    (rightCap : byteCapAt sigR pair.right = some capR) (offset value width : Nat) :
    pair.Holds sigL sigR valL valR
      (writeLE memL ((capL.region valL).base + BitVec.ofNat 64 offset) value width)
      (writeLE memR ((capR.region valR).base + BitVec.ofNat 64 offset) value width) := by
  obtain ⟨bL, bR, hL, hR, lengths, same⟩ := related
  rw [leftCap] at hL
  rw [rightCap] at hR
  cases hL
  cases hR
  exact ⟨capL, capR, leftCap, rightCap, lengths, same.writeLE_at offset value width⟩

/-- Recognize paired accesses on the existing symbolic path. Each address
must equal its own capability base plus the same offset, and the offset
must be at most the last valid start of the load. -/
def checkLoadAccess (dec : Path → Tm → Option Bool) (P : Path) (fuel : Nat)
    (leftAddr rightAddr leftBase rightBase offset limit : Tm) : Bool :=
  eqUnder dec fuel P leftAddr (.rop .add leftBase offset) &&
  eqUnder dec fuel P rightAddr (.rop .add rightBase offset) &&
  match norm (.br .bgeu limit offset) with
  | .blit value => value
  | bound => dec P bound == some true

theorem checkLoadAccess_sound {dec : Path → Tm → Option Bool} (sound : DecSound dec)
    {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val} {ρ : Env} {P : Path} {fuel : Nat}
    {leftMem rightMem leftAddr rightAddr leftBase rightBase offset limit : Tm} {capL capR : BytesCap}
    (path : P.Holds ρ)
    (related : pair.Holds sigL sigR valL valR (leftMem.M ρ) (rightMem.M ρ))
    (leftCap : byteCapAt sigL pair.left = some capL)
    (rightCap : byteCapAt sigR pair.right = some capR)
    (baseL : leftBase.W ρ = (capL.region valL).base)
    (baseR : rightBase.W ρ = (capR.region valR).base)
    (op : LdOp) (limitFits : (limit.W ρ).toNat + op.width ≤ (capL.region valL).size)
    (checked : checkLoadAccess dec P fuel leftAddr rightAddr leftBase rightBase offset limit = true) :
    (pushLit (.br .beq (.ld op leftMem leftAddr) (.ld op rightMem rightAddr)) true P).Holds ρ := by
  simp only [checkLoadAccess, Bool.and_eq_true] at checked
  obtain ⟨⟨L, R⟩, bound⟩ := checked
  have left := eqUnder_sound sound _ _ _ _ L path
  have right := eqUnder_sound sound _ _ _ _ R path
  change leftAddr.W ρ = leftBase.W ρ + offset.W ρ at left
  change rightAddr.W ρ = rightBase.W ρ + offset.W ρ at right
  rw [baseL] at left
  rw [baseR] at right
  have within : (Tm.br .bgeu limit offset).B ρ = true := by
    rw [← norm_B]
    generalize norm (Tm.br .bgeu limit offset) = term at bound ⊢
    cases term
    case blit => exact bound
    all_goals exact sound _ _ _ _ (beq_iff_eq.mp bound) path
  change evalBr .bgeu (limit.W ρ) (offset.W ρ) = true at within
  simp [evalBr, BitVec.ult] at within
  exact load_path path related leftCap rightCap op (by omega) left right

/-- Apply the store rule to existing symbolic store terms. Address and
value equalities are obligations of the symbolic path, not assumed from
the choice of capability pair. -/
theorem store_fact {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val}
    {ρ : Env} {mL mR addrL addrR valueL valueR : Tm} {capL capR : BytesCap}
    (related : pair.Holds sigL sigR valL valR (mL.M ρ) (mR.M ρ))
    (leftCap : byteCapAt sigL pair.left = some capL)
    (rightCap : byteCapAt sigR pair.right = some capR)
    {offset : Nat} (width : Nat)
    (atLeft : addrL.W ρ = (capL.region valL).base + BitVec.ofNat 64 offset)
    (atRight : addrR.W ρ = (capR.region valR).base + BitVec.ofNat 64 offset)
    (value : valueL.W ρ = valueR.W ρ) :
    pair.Holds sigL sigR valL valR ((Tm.st width mL addrL valueL).M ρ)
      ((Tm.st width mR addrR valueR).M ρ) := by
  change pair.Holds sigL sigR valL valR
    (writeLE (mL.M ρ) (addrL.W ρ) (valueL.W ρ).toNat width)
    (writeLE (mR.M ρ) (addrR.W ρ) (valueR.W ρ).toNat width)
  rw [atLeft, atRight, ← value]
  exact store related leftCap rightCap offset (valueL.W ρ).toNat width

end RegionPair
end NoCompiler.Rel
