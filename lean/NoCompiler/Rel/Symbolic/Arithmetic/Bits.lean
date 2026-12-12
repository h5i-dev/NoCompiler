import NoCompiler.Rel.Symbolic.Arithmetic.BvEquiv
import NoCompiler.Rel.Symbolic.DecSound

/-!
# Branches on combined flags

A compiled bounds test computes its flags into a register and branches on it: `t = slti(a, 0) |
(slt(a, H) ^ 1)`, then `bnez t`. `decBits d` answers `t == 0` / `t != 0` for such `t` (`b2w`
flags, `xor 1`, `or`, `and` of flags) from `d`'s answers on the flags' conditions.
-/
namespace NoCompiler.Rel
open NoCompiler

/-- A term whose value is `0` or `1`. -/
def isBit : Tm → Bool
  | .b2w _ => true
  | .rop .xor a (.lit w) => w == 1 && isBit a
  | .rop .or a b => isBit a && isBit b
  | .rop .and a b => isBit a && isBit b
  | _ => false

/-- One combining step of `bz`. -/
def bzOp (op : ROp) (a b : Tm) (ra rb : Option Bool) : Option Bool :=
  match op with
  | .xor => if b == .lit 1 && isBit a then ra.map (!·) else none
  | .or => match ra, rb with
    | some true, some true => some true
    | some false, _ => some false
    | _, some false => some false
    | _, _ => none
  | .and => if isBit a && isBit b then
      match ra, rb with
      | some true, _ => some true
      | _, some true => some true
      | some false, some false => some false
      | _, _ => none
    else none
  | _ => none

/-- Whether `t` is `0`, from `d` on the flags' conditions. -/
def bz (d : Path → Tm → Option Bool) (P : Path) : Tm → Option Bool
  | .b2w c => (d P c).map (!·)
  | .rop op a b => bzOp op a b (bz d P a) (bz d P b)
  | _ => none

def decBits0 (d : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option Bool :=
  match c with
  | .br .beq (.rop .add t (.lit k)) (.lit z) =>
    if z == k then (match bz d P t with | some b => some b | none => d P c) else d P c
  | .br .beq t (.lit z) => if z == 0 then (match bz d P t with | some b => some b | none => d P c) else d P c
  | .br .bne t (.lit z) => if z == 0 then (match bz d P t with | some b => some (!b) | none => d P c) else d P c
  | _ => d P c

/-- `decBits0`, also under one negation. -/
def decBits (d : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option Bool :=
  match c with
  | .bnot c' => match decBits0 d P c' with
    | some b => some (!b)
    | none => d P c
  | _ => decBits0 d P c

section
variable {ρ : Env}

theorem isBit_W : ∀ t : Tm, isBit t = true → t.W ρ = 0 ∨ t.W ρ = 1
  | .b2w c, _ => by rw [Tm.W_b2w]; unfold bool64; split <;> simp
  | .rop .xor a (.lit w), h => by
    simp only [isBit, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, ha⟩ := h
    rw [Tm.W_rop, Tm.W_lit]; simp only [evalR]
    rcases isBit_W a ha with e | e <;> rw [e] <;> decide
  | .rop .or a b, h => by
    simp only [isBit, Bool.and_eq_true] at h
    rw [Tm.W_rop]; simp only [evalR]
    rcases isBit_W a h.1 with e | e <;> rcases isBit_W b h.2 with f | f <;> rw [e, f] <;> decide
  | .rop .and a b, h => by
    simp only [isBit, Bool.and_eq_true] at h
    rw [Tm.W_rop]; simp only [evalR]
    rcases isBit_W a h.1 with e | e <;> rcases isBit_W b h.2 with f | f <;> rw [e, f] <;> decide

theorem bzOp_sound (op : ROp) (a b : Tm) (ra rb : Option Bool)
    (ha : ∀ r, ra = some r → decide (a.W ρ = 0) = r) (hb : ∀ r, rb = some r → decide (b.W ρ = 0) = r)
    (r : Bool) (h : bzOp op a b ra rb = some r) : decide ((Tm.rop op a b).W ρ = 0) = r := by
  rw [Tm.W_rop]
  have hA : ∀ v, ra = some v → (a.W ρ = 0 ↔ v = true) := fun v hv => by
    have := ha v hv; cases v <;> simpa using this
  have hB : ∀ v, rb = some v → (b.W ρ = 0 ↔ v = true) := fun v hv => by
    have := hb v hv; cases v <;> simpa using this
  have bA := isBit_W (ρ := ρ) a
  have bB := isBit_W (ρ := ρ) b
  clear ha hb
  cases op <;> simp only [bzOp] at h <;> try cases h
  · -- xor
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, hbit⟩ := hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r', hr, rfl⟩ := h
      have e := hA r' hr
      rw [show evalR .xor (a.W ρ) ((Tm.lit 1).W ρ) = a.W ρ ^^^ 1 from rfl]
      generalize a.W ρ = x at *
      rcases bA hbit with rfl | rfl <;> cases r' <;> simp at e ⊢
    · cases h
  · -- or
    rw [show evalR .or (a.W ρ) (b.W ρ) = a.W ρ ||| b.W ρ from rfl]
    generalize a.W ρ = x at *
    generalize b.W ρ = y at *
    have o0 : (x ||| y = 0) ↔ (x = 0 ∧ y = 0) := ⟨fun e => ⟨by bv_decide, by bv_decide⟩, fun ⟨e1, e2⟩ => by subst e1 e2; rfl⟩
    rcases ra with _ | _ | _ <;> rcases rb with _ | _ | _ <;> simp at h <;> subst h <;>
      (have A := hA; have B := hB; simp only [o0]; simp_all)
  · -- and
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      rw [show evalR .and (a.W ρ) (b.W ρ) = a.W ρ &&& b.W ρ from rfl]
      have h1 := bA hc.1
      have h2 := bB hc.2
      generalize a.W ρ = x at *
      generalize b.W ρ = y at *
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      rcases ra with _ | _ | _ <;> rcases rb with _ | _ | _ <;> simp at h <;> subst h <;>
        first
        | decide
        | (have A := hA; have B := hB; simp_all)
    · cases h

theorem bz_sound {d : Path → Tm → Option Bool} (hd : DecSound d) {P : Path} (hP : P.Holds ρ) :
    ∀ (t : Tm) (b : Bool), bz d P t = some b → decide (t.W ρ = 0) = b := by
  intro t
  induction t with
  | b2w c _ =>
    intro b h
    simp only [bz, Option.map_eq_some_iff] at h
    obtain ⟨b', hb, rfl⟩ := h
    have := hd ρ P c b' hb hP
    rw [Tm.W_b2w]; unfold bool64; rw [this]; cases b' <;> decide
  | rop op a b iha ihb => intro r h; exact bzOp_sound op a b _ _ iha ihb r h
  | _ => intro b h; simp [bz] at h

theorem decBits0_sound {d : Path → Tm → Option Bool} (hd : DecSound d) : DecSound (decBits0 d) := by
  intro ρ P c b h hP
  unfold decBits0 at h
  split at h
  · rename_i t k z
    split at h
    · rename_i hz
      simp only [beq_iff_eq] at hz; subst hz
      split at h
      · rename_i b' hb'
        cases h
        have := bz_sound hd hP t _ hb'
        rw [Tm.B_br, Tm.W_rop, Tm.W_lit]; simp only [evalBr, evalR]; rw [← this]
        by_cases hx : Tm.W ρ t = 0#64
        · simp [hx]
        · have : Tm.W ρ t + z ≠ z := fun e => hx (by bv_decide)
          simp [hx, this]
      · exact hd ρ P _ b h hP
    · exact hd ρ P _ b h hP
  · 
    split at h
    · rename_i hz
      simp only [beq_iff_eq] at hz; subst hz
      split at h
      · rename_i b' hb'
        cases h
        have := bz_sound hd hP _ _ hb'
        rw [Tm.B_br, Tm.W_lit]; simp only [evalBr]; rw [← this]
        first
        | (generalize Tm.W ρ _ = x; by_cases hx : x = 0#64 <;> simp [hx])
        | (generalize Tm.W ρ _ = x at *; by_cases hx : x = 0#64 <;> simp [hx])
      · exact hd ρ P _ b h hP
    · exact hd ρ P _ b h hP
  · 
    split at h
    · rename_i hz
      simp only [beq_iff_eq] at hz; subst hz
      split at h
      · rename_i b' hb'
        cases h
        have := bz_sound hd hP _ _ hb'
        rw [Tm.B_br, Tm.W_lit]; simp only [evalBr]; rw [← this]
        first
        | (generalize Tm.W ρ _ = x; by_cases hx : x = 0#64 <;> simp [hx])
        | (generalize Tm.W ρ _ = x at *; by_cases hx : x = 0#64 <;> simp [hx])
      · exact hd ρ P _ b h hP
    · exact hd ρ P _ b h hP
  · exact hd ρ P c b h hP

theorem decBits_sound {d : Path → Tm → Option Bool} (hd : DecSound d) : DecSound (decBits d) := by
  intro ρ P c b h hP
  unfold decBits at h
  split at h
  · rename_i c'
    split at h
    · rename_i b' hb'
      cases h
      have := decBits0_sound hd ρ P c' b' hb' hP
      rw [Tm.B_bnot, this]
    · exact hd ρ P _ b h hP
  · exact decBits0_sound hd ρ P c b h hP

end
end NoCompiler.Rel
