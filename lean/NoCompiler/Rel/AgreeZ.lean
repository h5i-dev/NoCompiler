import NoCompiler.Rel.Agree
/-!
Agreement up to a zone of memory. After a replaced function returns, `Obs.Eq` gives memory
equal only outside the `zone` bytes below the entry `sp` (the two functions' frames). `AgreeZ V z`
is `Agree V` with memory equal outside the region `z`. An instruction keeps it if it is not a
load that reads a byte of `z` (`exec_agreeZ`): stores write the same bytes at the same address
on both sides, and the zone stays where it is (an absolute region; the walker re-expresses it
relative to `sp`, `Walk.zAbs`).
-/
namespace NoCompiler.Rel.Agree
open NoCompiler

/-- Two states agree on control, events, the registers `V` and memory outside `z`. -/
structure AgreeZ (V : Reg → Bool) (z : Region) (s t : State) : Prop where
  pc : s.pc = t.pc
  mem : ∀ x, ¬ z.mem x → s.mem x = t.mem x
  trace : s.trace = t.trace
  exit : s.exit = t.exit
  reg : ∀ r, V r = true → s.reg r = t.reg r

namespace AgreeZ
variable {V : Reg → Bool} {z : Region} {s t : State}

theorem of_agree (h : Agree V s t) (z : Region) : AgreeZ V z s t :=
  ⟨h.pc, fun x _ => congrFun h.mem x, h.trace, h.exit, h.reg⟩

theorem agree (h : AgreeZ V z s t) (h0 : z.size = 0) : Agree V s t :=
  ⟨h.pc, funext fun x => h.mem x (by simp [Region.mem, h0]), h.trace, h.exit, h.reg⟩

theorem mono {W : Reg → Bool} (h : AgreeZ V z s t) (sub : ∀ r, W r = true → V r = true) :
    AgreeZ W z s t :=
  ⟨h.pc, h.mem, h.trace, h.exit, fun r hr => h.reg r (sub r hr)⟩

theorem widen {z' : Region} (h : AgreeZ V z s t) (cov : ∀ x, z.mem x → z'.mem x) :
    AgreeZ V z' s t :=
  ⟨h.pc, fun x hx => h.mem x (fun h' => hx (cov x h')), h.trace, h.exit, h.reg⟩

theorem symm (h : AgreeZ V z s t) : AgreeZ V z t s :=
  ⟨h.pc.symm, fun x hx => (h.mem x hx).symm, h.trace.symm, h.exit.symm,
    fun r hr => (h.reg r hr).symm⟩

theorem setPc (h : AgreeZ V z s t) (p : Word) : AgreeZ V z (s.setPc p) (t.setPc p) :=
  ⟨rfl, h.mem, h.trace, h.exit, fun r hr => by simpa using h.reg r hr⟩

theorem setReg (h : AgreeZ V z s t) (rd : Reg) (v : Word) :
    AgreeZ (add V rd) z (s.setReg rd v) (t.setReg rd v) := by
  have a := (Agree.setReg (V := V) (s := s) (t := t.setMem s.mem)
    ⟨by simpa using h.pc, rfl, h.trace, h.exit, fun r hr => by simpa using h.reg r hr⟩ rd v)
  refine ⟨by simpa using a.pc, fun x hx => ?_, by simpa using a.trace, by simpa using a.exit,
    fun r hr => ?_⟩
  · have := h.mem x hx
    unfold State.setReg; split <;> simpa using this
  · have := a.reg r hr
    unfold State.setReg at this ⊢; split <;> simp_all [State.reg, State.setMem]

/-- Both sides store the same bytes at the same address. -/
theorem writeLE_congr {m m' : Word → Byte} {P : Word → Prop} (h : ∀ x, P x → m x = m' x) :
    ∀ (n : Nat) (a : Word) (v : Nat) x, P x → writeLE m a v n x = writeLE m' a v n x := by
  intro n
  induction n with
  | zero => intro a v x hx; exact h x hx
  | succ n ih =>
    intro a v x hx
    simp only [writeLE]
    split
    · rfl
    · exact ih _ _ x hx

theorem write (h : AgreeZ V z s t) (a : Word) (v n : Nat) :
    AgreeZ V z (s.setMem (writeLE s.mem a v n)) (t.setMem (writeLE t.mem a v n)) :=
  ⟨by simpa using h.pc, fun x hx => writeLE_congr h.mem n a v x hx, h.trace, h.exit,
    fun r hr => by simpa using h.reg r hr⟩

end AgreeZ

theorem readLE_congr {m m' : Word → Byte} :
    ∀ (n : Nat) (a : Word), (∀ k < n, m (a + BitVec.ofNat 64 k) = m' (a + BitVec.ofNat 64 k)) →
      readLE m a n = readLE m' a n := by
  intro n
  induction n with
  | zero => intro a _; rfl
  | succ n ih =>
    intro a h
    simp only [readLE]
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    rw [h0, ih (a + 1) fun k hk => by
      have := h (k + 1) (by omega)
      rwa [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by
        rw [BitVec.add_assoc]; congr 1; rw [BitVec.ofNat_add]; bv_omega] at this]

theorem loadVal_congr {m m' : Word → Byte} (op : LdOp) (a : Word)
    (h : ∀ k < op.width, m (a + BitVec.ofNat 64 k) = m' (a + BitVec.ofNat 64 k)) :
    loadVal op m a = loadVal op m' a := by
  cases op <;> simp only [loadVal, read8, read16, read32, read64, LdOp.width] at h ⊢ <;>
    rw [readLE_congr _ _ h]

/-- The bytes a load reads miss the zone (the walker's Bool check gives this). -/
def LoadMiss (z : Region) (s : State) (i : Instr) : Prop :=
  ∀ op rd rs1 off, i = .load op rd rs1 off → ∀ k < op.width, ¬ z.mem (ea s rs1 off + BitVec.ofNat 64 k)

/-- One instruction on states agreeing outside `z`; a load must miss `z`. -/
theorem exec_agreeZ {V : Reg → Bool} {z : Region} {i : Instr} {s t s' : State} (h : AgreeZ V z s t)
    (ok : readsOk V i = true) (miss : LoadMiss z s i) (hx : exec i s = some s') :
    ∃ t', exec i t = some t' ∧ AgreeZ (after V i) z s' t' := by
  have hr : ∀ r ∈ reads i, s.reg r = t.reg r := fun r hr' => h.reg r (List.all_eq_true.1 ok r hr')
  have hpc := h.pc
  cases i with
  | lui rd imm =>
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [hpc]; exact (h.setReg rd _).setPc _⟩
  | auipc rd imm =>
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [hpc]; exact (h.setReg rd _).setPc _⟩
  | jal rd off =>
    simp only [exec, jumpTo] at hx ⊢
    by_cases ha : aligned (s.pc + off.signExtend 64) 4
    · rw [if_pos ha] at hx; cases hx
      rw [← hpc, if_pos ha]
      exact ⟨_, rfl, (h.setReg rd _).setPc _⟩
    · rw [if_neg ha] at hx; cases hx
  | jalr rd rs1 off =>
    have e : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    simp only [exec, jumpTo] at hx ⊢
    by_cases ha : aligned ((s.reg rs1 + off.signExtend 64) &&& ~~~1) 4
    · rw [if_pos ha] at hx; cases hx
      rw [← e, ← hpc, if_pos ha]
      exact ⟨_, rfl, (h.setReg rd _).setPc _⟩
    · rw [if_neg ha] at hx; cases hx
  | branch op rs1 rs2 off =>
    have e1 : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    have e2 : s.reg rs2 = t.reg rs2 := hr rs2 (by simp [reads])
    simp only [exec, jumpTo] at hx ⊢
    rw [← e1, ← e2, ← hpc]
    by_cases hb : evalBr op (s.reg rs1) (s.reg rs2) = true
    · rw [if_pos hb] at hx ⊢
      by_cases ha : aligned (s.pc + off.signExtend 64) 4
      · rw [if_pos ha] at hx ⊢; cases hx; exact ⟨_, rfl, h.setPc _⟩
      · rw [if_neg ha] at hx; cases hx
    · rw [if_neg hb] at hx ⊢; cases hx; exact ⟨_, rfl, h.setPc _⟩
  | load op rd rs1 off =>
    have e : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    have ea' : ea t rs1 off = ea s rs1 off := by simp [ea, e]
    have lv : loadVal op t.mem (ea s rs1 off) = loadVal op s.mem (ea s rs1 off) :=
      loadVal_congr op _ fun k hk => (h.mem _ (miss op rd rs1 off rfl k hk)).symm
    simp only [exec] at hx ⊢
    by_cases ha : aligned (ea s rs1 off) op.width
    · rw [if_pos ha] at hx; cases hx
      rw [if_pos (ea' ▸ ha), ea', lv, ← hpc]
      exact ⟨_, rfl, (h.setReg rd _).setPc _⟩
    · rw [if_neg ha] at hx; cases hx
  | store op rs1 rs2 off =>
    have e1 : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    have e2 : s.reg rs2 = t.reg rs2 := hr rs2 (by simp [reads])
    have ea' : ea t rs1 off = ea s rs1 off := by simp [ea, e1]
    simp only [exec] at hx ⊢
    by_cases ha : aligned (ea s rs1 off) op.width
    · rw [if_pos ha] at hx; cases hx
      rw [if_pos (ea' ▸ ha), ea', ← e2, ← hpc]
      exact ⟨_, rfl, (h.write _ _ _).setPc _⟩
    · rw [if_neg ha] at hx; cases hx
  | iop op rd rs1 imm =>
    have e : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e, hpc]; exact (h.setReg rd _).setPc _⟩
  | addiw rd rs1 imm =>
    have e : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e, hpc]; exact (h.setReg rd _).setPc _⟩
  | shift op rd rs1 sh =>
    have e : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e, hpc]; exact (h.setReg rd _).setPc _⟩
  | shiftw op rd rs1 sh =>
    have e : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e, hpc]; exact (h.setReg rd _).setPc _⟩
  | rop op rd rs1 rs2 =>
    have e1 : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    have e2 : s.reg rs2 = t.reg rs2 := hr rs2 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e1, e2, hpc]; exact (h.setReg rd _).setPc _⟩
  | rwop op rd rs1 rs2 =>
    have e1 : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    have e2 : s.reg rs2 = t.reg rs2 := hr rs2 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e1, e2, hpc]; exact (h.setReg rd _).setPc _⟩
  | uop op rd rs1 =>
    have e : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    simp only [exec] at hx; cases hx
    exact ⟨_, by simp only [exec]; rfl, by rw [e, hpc]; exact (h.setReg rd _).setPc _⟩
  | ecall => simp [exec] at hx
  | unimp => simp [exec] at hx

theorem instrOk_agreeZ {V : Reg → Bool} {z : Region} {P : Perm} {i : Instr} {s t : State}
    (h : AgreeZ V z s t) (ok : readsOk V i = true) (ne : i ≠ .ecall) (hi : InstrOk P i s) :
    InstrOk P i t := by
  have hr : ∀ r ∈ reads i, s.reg r = t.reg r := fun r hr' => h.reg r (List.all_eq_true.1 ok r hr')
  cases i with
  | load op rd rs1 off =>
    have e : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    simpa [InstrOk, ea, e] using hi
  | store op rs1 rs2 off =>
    have e : s.reg rs1 = t.reg rs1 := hr rs1 (by simp [reads])
    simpa [InstrOk, ea, e] using hi
  | ecall => exact absurd rfl ne
  | _ => trivial

/-- A step of a shared non-ECALL instruction on states agreeing outside `z`. -/
theorem step_agreeZ {L R : Code} {P : Perm} {V : Reg → Bool} {z : Region} {s t s' : State}
    {i : Instr} (h : AgreeZ V z s t) (hiL : L.instr s.pc = some i) (hiR : R.instr t.pc = some i)
    (ok : readsOk V i = true) (miss : LoadMiss z s i) (ne : i ≠ .ecall) (st : Step L P s s') :
    ∃ t', Step R P t t' ∧ AgreeZ (after V i) z s' t' ∧
      ∀ t'', Step R P t t'' → t'' = t' := by
  cases st with
  | exec live hi okI hx =>
    rw [hiL] at hi; cases hi
    obtain ⟨t', ht, ha⟩ := exec_agreeZ h ok miss hx
    refine ⟨t', .exec (h.exit ▸ live) hiR (instrOk_agreeZ h ok ne okI) ht, ha, fun t'' st'' => ?_⟩
    cases st'' with
    | exec _ hi'' _ hx'' => rw [hiR] at hi''; cases hi''; rw [ht] at hx''; exact (Option.some.inj hx'').symm
    | sys _ hi'' _ _ => rw [hiR] at hi''; cases hi''; exact absurd rfl ne
  | sys _ hi _ _ => rw [hiL] at hi; cases hi; exact absurd rfl ne

/-! ## Zones relative to `sp` (the walker's per-pc table) -/

/-- The zone `(lo, len)` relative to the left state's `sp`: `len` bytes from `sp + lo`. -/
def zAbs (z : Int × Nat) (u : State) : Region := ⟨u.reg 2 + BitVec.ofInt 64 z.1, z.2⟩

/-- `a` (relative) lies inside `b` (relative, same `sp`). -/
def zcover (b a : Int × Nat) : Bool :=
  a.2 == 0 || decide ((BitVec.ofInt 64 a.1 - BitVec.ofInt 64 b.1).toNat + a.2 ≤ b.2)

theorem zcover_sound {a b : Int × Nat} (h : zcover b a = true) (sp : Word) :
    ∀ x, (Region.mk (sp + BitVec.ofInt 64 a.1) a.2).mem x →
      (Region.mk (sp + BitVec.ofInt 64 b.1) b.2).mem x := by
  intro x hx
  simp only [zcover, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  simp only [Region.mem] at hx ⊢
  rcases h with h | h
  · omega
  · have e : x - (sp + BitVec.ofInt 64 b.1) =
        (x - (sp + BitVec.ofInt 64 a.1)) + (BitVec.ofInt 64 a.1 - BitVec.ofInt 64 b.1) := by
      bv_omega
    rw [e, BitVec.toNat_add]
    have := Nat.mod_le ((x - (sp + BitVec.ofInt 64 a.1)).toNat +
      (BitVec.ofInt 64 a.1 - BitVec.ofInt 64 b.1).toNat) (2 ^ 64)
    omega

/-- The load at offset `off` (width `w`) from `sp` misses the relative zone `z`. -/
def loadMiss (z : Int × Nat) (off : BitVec 12) (w : Nat) : Bool :=
  let A := (off.signExtend 64 - BitVec.ofInt 64 z.1).toNat
  decide (z.2 ≤ A ∧ A + w ≤ 2 ^ 64)

theorem loadMiss_sound {z : Int × Nat} {off : BitVec 12} {w : Nat} (h : loadMiss z off w = true)
    (u : State) : ∀ k < w, ¬ (zAbs z u).mem (u.reg 2 + off.signExtend 64 + BitVec.ofNat 64 k) := by
  intro k hk hm
  simp only [loadMiss, decide_eq_true_eq] at h
  simp only [zAbs, Region.mem] at hm
  have e : u.reg 2 + off.signExtend 64 + BitVec.ofNat 64 k - (u.reg 2 + BitVec.ofInt 64 z.1) =
      (off.signExtend 64 - BitVec.ofInt 64 z.1) + BitVec.ofNat 64 k := by bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat] at hm
  have hk' : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  rw [hk', Nat.mod_eq_of_lt (by omega)] at hm
  omega

/-- The `n` bytes below `sp` lie in the `N ≥ n` bytes below it. -/
theorem below_widen {n N : Nat} (h : n ≤ N) (hN : N < 2 ^ 64) (sp : Word) :
    ∀ x, (Region.mk (sp - BitVec.ofNat 64 n) n).mem x → (Region.mk (sp - BitVec.ofNat 64 N) N).mem x := by
  intro x hx
  simp only [Region.mem] at hx ⊢
  have hN' : BitVec.ofNat 64 N = BitVec.ofNat 64 n + BitVec.ofNat 64 (N - n) := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  have e : x - (sp - BitVec.ofNat 64 N) = (x - (sp - BitVec.ofNat 64 n)) + BitVec.ofNat 64 (N - n) := by
    rw [hN']; bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show N - n < 2 ^ 64 by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end NoCompiler.Rel.Agree
