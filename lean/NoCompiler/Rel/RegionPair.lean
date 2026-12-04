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

/-- The two selected ranges exist and have the same length, including
output ranges whose initial contents may differ. -/
def Layout (pair : RegionPair) (sigL sigR : Sig) (valL valR : Val) : Prop :=
  ∃ bL bR, byteCapAt sigL pair.left = some bL ∧ byteCapAt sigR pair.right = some bR ∧
    (bL.region valL).size = (bR.region valR).size

/-- Agreement of an initialized prefix inside two paired ranges. -/
def Prefix (pair : RegionPair) (sigL sigR : Sig) (valL valR : Val) (mL mR : Mem) (n : Nat) : Prop :=
  ∃ bL bR, byteCapAt sigL pair.left = some bL ∧ byteCapAt sigR pair.right = some bR ∧
    n ≤ (bL.region valL).size ∧ n ≤ (bR.region valR).size ∧
    BytesAgree mL mR (bL.region valL).base (bR.region valR).base n

theorem Layout.emptyPrefix {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val} {mL mR : Mem}
    (layout : pair.Layout sigL sigR valL valR) : pair.Prefix sigL sigR valL valR mL mR 0 := by
  obtain ⟨bL, bR, left, right, _⟩ := layout
  exact ⟨bL, bR, left, right, Nat.zero_le _, Nat.zero_le _, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

/-- Once the initialized prefix reaches the capability length, the output
satisfies the same relation as a completely initialized input. -/
theorem Prefix.full {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val} {mL mR : Mem}
    {bL : BytesCap} (layout : pair.Layout sigL sigR valL valR)
    (selected : byteCapAt sigL pair.left = some bL)
    (done : pair.Prefix sigL sigR valL valR mL mR (bL.region valL).size) :
    pair.Holds sigL sigR valL valR mL mR := by
  obtain ⟨cL, cR, left, right, sizes⟩ := layout
  obtain ⟨dL, dR, left', right', _, _, same⟩ := done
  rw [selected] at left left'
  rw [right] at right'
  cases left
  cases left'
  cases right'
  exact ⟨bL, cR, selected, right, sizes, same⟩

theorem Prefix.store_extend {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val} {mL mR : Mem}
    {bL bR : BytesCap} {n width : Nat} (prior : pair.Prefix sigL sigR valL valR mL mR n)
    (left : byteCapAt sigL pair.left = some bL) (right : byteCapAt sigR pair.right = some bR)
    (fitsL : n + width ≤ (bL.region valL).size) (fitsR : n + width ≤ (bR.region valR).size)
    (addressable : width ≤ 2^64) (value : Nat) :
    pair.Prefix sigL sigR valL valR
      (writeLE mL ((bL.region valL).base + BitVec.ofNat 64 n) value width)
      (writeLE mR ((bR.region valR).base + BitVec.ofNat 64 n) value width) (n + width) := by
  obtain ⟨cL, cR, hL, hR, _, _, same⟩ := prior
  rw [left] at hL
  rw [right] at hR
  cases hL
  cases hR
  exact ⟨bL, bR, left, right, fitsL, fitsR, same.writeLE_extend value width addressable⟩

/-- A window can be expressed using the actual pointer words from each
side's typed entry contract. This step is shared by both ISAs. -/
theorem readWindow {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val}
    {mL mR : Mem} {bL bR : BytesCap} {baseL baseR : Word} {size : Nat}
    (left : byteCapAt sigL pair.left = some bL) (right : byteCapAt sigR pair.right = some bR)
    (ptrL : HasInt valL baseL bL.base) (ptrR : HasInt valR baseR bR.base)
    (related : pair.Holds sigL sigR valL valR mL mR) (within : size ≤ (bL.region valL).size) :
    BytesAgree mL mR baseL baseR size := by
  have address {v : Val} {w : Word} {b : BytesCap} (h : HasInt v w b.base) : (b.region v).base = w := by
    unfold HasInt at h
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofInt 64 (b.base.eval v)).toNat = w.toNat
    rw [BitVec.toNat_ofInt]
    have := w.isLt
    omega
  obtain ⟨a, b, selL, selR, _, same⟩ := related
  rw [left] at selL
  rw [right] at selR
  cases selL
  cases selR
  rw [← address (b := bL) ptrL, ← address (b := bR) ptrR]
  intro i hi
  exact same i (Nat.lt_of_lt_of_le hi within)

theorem load_agrees {memL memR : Mem} {baseL baseR : Word} {size offset : Nat}
    (bytes : BytesAgree memL memR baseL baseR size) (op : LdOp) (fits : offset + op.width ≤ size) :
    loadVal op memL (baseL + BitVec.ofNat 64 offset) =
      loadVal op memR (baseR + BitVec.ofNat 64 offset) := by
  have reads := bytes.readLE_at fits
  cases op <;> simp_all [loadVal, read8, read16, read32, read64, LdOp.width]

/-- Readable input windows keyed by the entry register that holds each base. -/
abbrev ReadWindows := List (Nat × Nat)

def windowFits (windows : ReadWindows) (base : Nat) (offset : Word) (op : LdOp) : Bool :=
  windows.any fun w => w.1 == base && decide (offset.toNat + op.width ≤ w.2)

theorem windowFits_sound {windows : ReadWindows} {mL mR : Mem} {rL rR : Nat → Word}
    {base : Nat} {offset : Word} {op : LdOp}
    (memory : ∀ w ∈ windows, BytesAgree mL mR (rL w.1) (rR w.1) w.2)
    (fits : windowFits windows base offset op = true) :
    loadVal op mL (rL base + offset) = loadVal op mR (rR base + offset) := by
  simp only [windowFits, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fits
  obtain ⟨⟨reg, size⟩, member, rfl, inside⟩ := fits
  have read := load_agrees (memory (reg, size) member) op inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at read
  exact read

/-- The same symbolic offset fits each concrete range. The two base
addresses occur only in their own side's coverage judgment. -/
theorem covers_at {r : Region} {offset width : Nat} (fits : offset + width ≤ r.size) :
    r.covers (r.base + BitVec.ofNat 64 offset) width := by
  unfold Region.covers
  rw [show r.base + BitVec.ofNat 64 offset - r.base = BitVec.ofNat 64 offset by bv_omega, BitVec.toNat_ofNat]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mod_le _ _) _) fits

/-- A matched in-bounds store leaves all paired regions outside the
writable destination related, even if their bases are different. -/
theorem store_frame {dest : RegionPair} {sigL sigR : Sig} {valL valR : Val} {mL mR : Mem}
    {fpL fpR : TokFp} {bL bR : BytesCap} {offset value width : Nat}
    (left : byteCapAt sigL dest.left = some bL) (right : byteCapAt sigR dest.right = some bR)
    (modeL : bL.mode = .rw) (modeR : bR.mode = .rw)
    (sepL : Separated valL fpL sigL.entryCaps) (sepR : Separated valR fpR sigR.entryCaps)
    (fitsL : offset + width ≤ (bL.region valL).size)
    (fitsR : offset + width ≤ (bR.region valR).size) :
    ∀ other : RegionPair, dest.left ≠ other.left → dest.right ≠ other.right →
      other.Holds sigL sigR valL valR mL mR →
      other.Holds sigL sigR valL valR
        (writeLE mL ((bL.region valL).base + BitVec.ofNat 64 offset) value width)
        (writeLE mR ((bR.region valR).base + BitVec.ofNat 64 offset) value width) := by
  intro other neL neR prior
  obtain ⟨cL, cR, hL, hR, sizes, same⟩ := prior
  refine ⟨cL, cR, hL, hR, sizes, ?_⟩
  intro i hi
  have inside {r : Region} (bound : i < r.size) : r.mem (r.base + BitVec.ofNat 64 i) := by
    unfold Region.mem
    rw [show r.base + BitVec.ofNat 64 i - r.base = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) bound
  have outsideL := fun bad => byteCapAt_disjoint sepL neL left hL modeL _ bad (inside hi)
  have outsideR := fun bad => byteCapAt_disjoint sepR neR right hR modeR _ bad (inside (sizes ▸ hi))
  rw [writeLE_of_not_mem (covers_at fitsL) outsideL, writeLE_of_not_mem (covers_at fitsR) outsideR]
  exact same i hi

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

/-- A successful paired-access check supplies both affine addresses and
the unsigned bound under the current path. -/
theorem checkAccess_sound {dec : Path → Tm → Option Bool} (sound : DecSound dec)
    {ρ : Env} {P : Path} {fuel : Nat} {addrL addrR baseL baseR offset limit : Tm}
    (path : P.Holds ρ)
    (checked : checkLoadAccess dec P fuel addrL addrR baseL baseR offset limit = true) :
    addrL.W ρ = baseL.W ρ + offset.W ρ ∧ addrR.W ρ = baseR.W ρ + offset.W ρ ∧
    (offset.W ρ).toNat ≤ (limit.W ρ).toNat := by
  simp only [checkLoadAccess, Bool.and_eq_true] at checked
  obtain ⟨⟨L, R⟩, bound⟩ := checked
  have left := eqUnder_sound sound _ _ _ _ L path
  have right := eqUnder_sound sound _ _ _ _ R path
  change addrL.W ρ = baseL.W ρ + offset.W ρ at left
  change addrR.W ρ = baseR.W ρ + offset.W ρ at right
  have within : (Tm.br .bgeu limit offset).B ρ = true := by
    rw [← norm_B]
    generalize norm (Tm.br .bgeu limit offset) = term at bound ⊢
    cases term
    case blit => exact bound
    all_goals exact sound _ _ _ _ (beq_iff_eq.mp bound) path
  change evalBr .bgeu (limit.W ρ) (offset.W ρ) = true at within
  simp [evalBr, BitVec.ult] at within
  exact ⟨left, right, within⟩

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
  obtain ⟨left, right, bound⟩ := checkAccess_sound sound path checked
  rw [baseL] at left
  rw [baseR] at right
  exact load_path path related leftCap rightCap op (by omega) left right

/-- Add a candidate load fact only after the existing path solver verifies
the two addresses and the offset bound. -/
def extendLoadPath (dec : Path → Tm → Option Bool) (P : Path) (fuel : Nat)
    (leftMem rightMem leftAddr rightAddr leftBase rightBase offset limit : Tm) (op : LdOp) :
    Option Path :=
  if checkLoadAccess dec P fuel leftAddr rightAddr leftBase rightBase offset limit then
    some (pushLit (.br .beq (.ld op leftMem leftAddr) (.ld op rightMem rightAddr)) true P)
  else none

theorem extendLoadPath_sound {dec : Path → Tm → Option Bool} (sound : DecSound dec)
    {pair : RegionPair} {sigL sigR : Sig} {valL valR : Val} {ρ : Env} {P newPath : Path} {fuel : Nat}
    {leftMem rightMem leftAddr rightAddr leftBase rightBase offset limit : Tm} {capL capR : BytesCap}
    (path : P.Holds ρ)
    (related : pair.Holds sigL sigR valL valR (leftMem.M ρ) (rightMem.M ρ))
    (leftCap : byteCapAt sigL pair.left = some capL)
    (rightCap : byteCapAt sigR pair.right = some capR)
    (baseL : leftBase.W ρ = (capL.region valL).base)
    (baseR : rightBase.W ρ = (capR.region valR).base)
    (op : LdOp) (limitFits : (limit.W ρ).toNat + op.width ≤ (capL.region valL).size)
    (checked : extendLoadPath dec P fuel leftMem rightMem leftAddr rightAddr
      leftBase rightBase offset limit op = some newPath) : newPath.Holds ρ := by
  unfold extendLoadPath at checked
  split at checked
  · rename_i accepted
    cases checked
    exact checkLoadAccess_sound sound path related leftCap rightCap baseL baseR op limitFits accepted
  · cases checked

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

/-- Check a store pair at a common symbolic offset using the same
address decisions as for a load, then compare the values to be stored. -/
def checkStoreAccess (dec : Path → Tm → Option Bool) (P : Path) (fuel : Nat)
    (addrL addrR baseL baseR offset limit valueL valueR : Tm) : Bool :=
  checkLoadAccess dec P fuel addrL addrR baseL baseR offset limit &&
    eqUnder dec fuel P valueL valueR

/-- The accepted stores extend the agreed output prefix and preserve every
other paired region separated from the writable destination. Bounds and
write permissions come from the existing capability judgments. -/
theorem checkStoreAccess_sound {dec : Path → Tm → Option Bool} (sound : DecSound dec)
    {dest : RegionPair} {sigL sigR : Sig} {valL valR : Val} {fpL fpR : TokFp}
    {ρ : Env} {P : Path} {fuel width : Nat}
    {mL mR addrL addrR baseL baseR offset limit valueL valueR : Tm} {bL bR : BytesCap}
    (path : P.Holds ρ)
    (left : byteCapAt sigL dest.left = some bL) (right : byteCapAt sigR dest.right = some bR)
    (ptrL : baseL.W ρ = (bL.region valL).base) (ptrR : baseR.W ρ = (bR.region valR).base)
    (modeL : bL.mode = .rw) (modeR : bR.mode = .rw)
    (sepL : Separated valL fpL sigL.entryCaps) (sepR : Separated valR fpR sigR.entryCaps)
    (fitsL : (limit.W ρ).toNat + width ≤ (bL.region valL).size)
    (fitsR : (limit.W ρ).toNat + width ≤ (bR.region valR).size)
    (addressable : width ≤ 2^64)
    (prior : dest.Prefix sigL sigR valL valR (mL.M ρ) (mR.M ρ) (offset.W ρ).toNat)
    (checked : checkStoreAccess dec P fuel addrL addrR baseL baseR offset limit valueL valueR = true) :
    let afterL := (Tm.st width mL addrL valueL).M ρ
    let afterR := (Tm.st width mR addrR valueR).M ρ
    dest.Prefix sigL sigR valL valR afterL afterR ((offset.W ρ).toNat + width) ∧
    ∀ other : RegionPair, dest.left ≠ other.left → dest.right ≠ other.right →
      other.Holds sigL sigR valL valR (mL.M ρ) (mR.M ρ) →
      other.Holds sigL sigR valL valR afterL afterR := by
  obtain ⟨access, values⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨addrLeft, addrRight, bound⟩ := checkAccess_sound sound path access
  have equal := eqUnder_sound sound _ _ _ _ values path
  have off : BitVec.ofNat 64 (offset.W ρ).toNat = offset.W ρ := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [ptrL, ← off] at addrLeft
  rw [ptrR, ← off] at addrRight
  have inL : (offset.W ρ).toNat + width ≤ (bL.region valL).size := by omega
  have inR : (offset.W ρ).toNat + width ≤ (bR.region valR).size := by omega
  change _ ∧ ∀ other : RegionPair, dest.left ≠ other.left → dest.right ≠ other.right → _
  simp only [Tm.M, Tm.eval, V.M]
  rw [show (Tm.eval ρ addrL).W = _ from addrLeft, show (Tm.eval ρ addrR).W = _ from addrRight,
    show (Tm.eval ρ valueR).W = (Tm.eval ρ valueL).W from equal.symm]
  exact ⟨Prefix.store_extend prior left right inL inR addressable _,
    store_frame left right modeL modeR sepL sepR inL inR⟩

end RegionPair
end NoCompiler.Rel
