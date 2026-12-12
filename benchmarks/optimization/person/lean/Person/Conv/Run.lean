import NoCompiler.ISA.RV64.Rel.Checker.Soundness
open NoCompiler.ISA.RV64

/-! # Running straight code and loops of a linked RV64 image, by hand

The one-sided facts of the ConvPerChannel proof (`Person.Conv.FastPath.Equiv`): code `ws` placed at `T`
(`Has`), one instruction at a time (`stepAt`, the generic `NoCompiler.ISA.RV64.Reach.exec_step` with the word
decoded), loops by `Core.Reach.wf` on a counter.
-/

namespace Person.Conv.Run
open NoCompiler

/-- The words `ws` sit at `T` in `c`. -/
def Has (c : Code) (T : Word) (ws : List (BitVec 32)) : Prop :=
  ∀ k (h : k < ws.length), c.fetch (T + BitVec.ofNat 64 (4 * k)) = some ws[k]

/-- The instructions `is` sit at `T` in `c`. -/
def HasI (c : Code) (T : Word) (is : List Instr) : Prop :=
  ∀ k (h : k < is.length), c.instr (T + BitVec.ofNat 64 (4 * k)) = some is[k]

/-- From the words, when they decode to `is` (checked by `decide`). -/
theorem HasI.of {c : Code} {T : Word} {ws : List (BitVec 32)} {is : List Instr}
    (h : Has c T ws) (hd : ws.map decode = is.map some) : HasI c T is := by
  intro k hk
  have hl : ws.length = is.length := by simpa using congrArg List.length hd
  have e : decode ws[k] = some is[k] := by
    have := congrArg (fun l => l[k]?) hd
    simpa [List.getElem?_map, List.getElem?_eq_getElem (hl ▸ hk), List.getElem?_eq_getElem hk]
      using this
  simp [Code.instr, h k (hl ▸ hk), e]

/-- The domain `[(T, n)]` holds every instruction address below `n`. -/
theorem mem_at {T : Word} {n k : Nat} (hk : 4 * k < n) (hn : n < 2 ^ 64) :
    Machine.Dom.mem ([(T, n)] : Dom) (T + BitVec.ofNat 64 (4 * k)) := by
  simp only [Machine.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
  rw [show T + BitVec.ofNat 64 (4 * k) - T = BitVec.ofNat 64 (4 * k) by bv_omega,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hk

/-- One instruction: `NoCompiler.ISA.RV64.Reach.exec_step` at `T + 4k`, inside any domain that holds the code. -/
theorem stepAt {c : Code} {T : Word} {is : List Instr} {P : Perm} {D : Dom}
    {Q : State → Prop} {s : State} (h : HasI c T is) (hD : Machine.Dom.sub ([(T, 4 * is.length)] : Dom) D)
    (hlen : 4 * is.length < 2 ^ 64) (k : Nat) (hk : k < is.length)
    (pc : s.pc = T + BitVec.ofNat 64 (4 * k))
    (live : s.exit = none) (ok : InstrOk P is[k] s) (nx : NoCompiler.ISA.RV64.Reach.opt c P D Q (exec is[k] s)) :
    Reach c P D Q s :=
  NoCompiler.ISA.RV64.Reach.exec_step (pc ▸ hD _ (mem_at (by omega) hlen)) live (pc ▸ h k hk) ok nx

/-- `x + a + b` with literal offsets, as one offset. -/
theorem add_ofNat (x : Word) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- The same with a literal second offset (`s.pc + 4`, a load's offset). -/
theorem add_lit (x : Word) (a b : Nat) :
    x + BitVec.ofNat 64 a + (no_index (OfNat.ofNat b : Word)) = x + BitVec.ofNat 64 (a + b) :=
  add_ofNat x a b

/-- Writes to `x0` are discarded. -/
theorem setReg_zero (s : State) (v : Word) : s.setReg 0 v = s := by simp [NoCompiler.ISA.RV64.State.setReg]

/-- A literal offset as `BitVec.ofNat` (the normal form of the step simp set). -/
theorem add_lit0 (x : Word) (b : Nat) :
    x + (no_index (OfNat.ofNat b : Word)) = x + BitVec.ofNat 64 b := rfl

/-- An aligned base plus a multiple of the width. -/
theorem aligned_add {x : Word} {o n : Nat} (ha : aligned x n) (ho : o % n = 0)
    (hn : 2 ^ 64 % n = 0) : aligned (x + BitVec.ofNat 64 o) n := by
  unfold aligned at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : ∀ m, m % 2 ^ 64 % n = m % n := fun m => Nat.mod_mod_of_dvd m (Nat.dvd_of_mod_eq_zero hn)
  rw [h1, Nat.add_mod, ha, h1, ho]; simp

/-- Every byte access is aligned. -/
theorem aligned_one (a : Word) : aligned a 1 := Nat.mod_one _

/-- A return address that is 4-aligned survives `jalr`'s low-bit clear. -/
theorem and_not_one {a : Word} (h : aligned a 4) : a &&& ~~~(1 : Word) = a := by
  show a &&& ~~~1#64 = a
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  by_cases h0 : i = 0
  · subst h0
    have : a.getLsbD 0 = false := by
      simp only [BitVec.getLsbD, Nat.testBit_zero]
      unfold aligned at h
      simp only [decide_eq_false_iff_not]; omega
    simp only [BitVec.getLsbD_ofNat, Nat.testBit_zero]
    simpa using this
  · simp only [BitVec.getLsbD_ofNat]
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    simp [Nat.testBit_succ]

/-- The tail of the instructions, `4·|l₁|` bytes on. -/
theorem HasI.append {c : Code} {T : Word} {l₁ l₂ : List Instr} (h : HasI c T (l₁ ++ l₂)) :
    HasI c (T + BitVec.ofNat 64 (4 * l₁.length)) l₂ := by
  intro k hk
  have := h (l₁.length + k) (by simp; omega)
  rw [add_ofNat, show 4 * l₁.length + 4 * k = 4 * (l₁.length + k) by omega, this,
    List.getElem_append_right (by omega)]
  simp

/-- The head of the instructions. -/
theorem HasI.prefix {c : Code} {T : Word} {l₁ l₂ : List Instr} (h : HasI c T (l₁ ++ l₂)) :
    HasI c T l₁ := by
  intro k hk
  rw [h k (by simp; omega), List.getElem_append_left hk]

/-- A load after a store that misses it. -/
theorem read_write {m : Word → Byte} {a b : Word} {v n k : Nat}
    (h : ∀ i < k, ∀ j < n, b + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j) :
    Machine.readLE (Machine.writeLE m a v n) b k = Machine.readLE m b k := by
  apply Machine.readLE_congr
  intro i hi
  apply Machine.writeLE_other
  apply Nat.le_of_not_lt
  intro hlt
  apply h i hi _ hlt
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  bv_omega

/-- A write inside a writable range. -/
theorem canWrite_off {P : Perm} {B : Word} {N o n : Nat}
    (h : ∀ i < N, P.writable (B + BitVec.ofNat 64 i)) (ho : o + n ≤ N) :
    P.canWrite (B + BitVec.ofNat 64 o) n := by
  intro i hi
  rw [add_ofNat]; exact h _ (by omega)

/-- A read inside a readable range. -/
theorem canRead_off {P : Perm} {B : Word} {N o n : Nat}
    (h : ∀ i < N, P.readable (B + BitVec.ofNat 64 i)) (ho : o + n ≤ N) :
    P.canRead (B + BitVec.ofNat 64 o) n := by
  intro i hi
  rw [add_ofNat]; exact h _ (by omega)

/-! ## Ranges that miss each other -/

/-- The `n` bytes from `x` and the `k` bytes from `y` are different bytes. -/
def Sep (x : Word) (n : Nat) (y : Word) (k : Nat) : Prop :=
  ∀ i < n, ∀ j < k, x + BitVec.ofNat 64 i ≠ y + BitVec.ofNat 64 j

theorem Sep.symm {x y : Word} {n k : Nat} (h : Sep x n y k) : Sep y k x n :=
  fun i hi j hj e => h j hj i hi e.symm

/-- Parts of separate ranges. -/
theorem Sep.sub {x y : Word} {n k o o' n' k' : Nat} (h : Sep x n y k) (ho : o + n' ≤ n)
    (ho' : o' + k' ≤ k) : Sep (x + BitVec.ofNat 64 o) n' (y + BitVec.ofNat 64 o') k' := by
  intro i hi j hj; rw [add_ofNat, add_ofNat]; exact h _ (by omega) _ (by omega)
theorem Sep.sub_l {x y : Word} {n k o n' k' : Nat} (h : Sep x n y k) (ho : o + n' ≤ n)
    (hk : k' ≤ k) : Sep (x + BitVec.ofNat 64 o) n' y k' := by
  intro i hi j hj; rw [add_ofNat]; exact h _ (by omega) _ (by omega)
theorem Sep.sub_r {x y : Word} {n k o' n' k' : Nat} (h : Sep x n y k) (hn : n' ≤ n)
    (ho' : o' + k' ≤ k) : Sep x n' (y + BitVec.ofNat 64 o') k' := by
  intro i hi j hj; rw [add_ofNat]; exact h _ (by omega) _ (by omega)
theorem Sep.sub_0 {x y : Word} {n k n' k' : Nat} (h : Sep x n y k) (hn : n' ≤ n)
    (hk : k' ≤ k) : Sep x n' y k' :=
  fun i hi j hj => h _ (by omega) _ (by omega)

/-- Two ranges off one base that do not overlap (and do not wrap). -/
theorem Sep.same {B : Word} {o n o' k : Nat} (h : o + n ≤ o' ∨ o' + k ≤ o)
    (hb : o + n ≤ 2 ^ 64 ∧ o' + k ≤ 2 ^ 64) :
    Sep (B + BitVec.ofNat 64 o) n (B + BitVec.ofNat 64 o') k := by
  intro i hi j hj e
  rw [add_ofNat, add_ofNat] at e
  have := congrArg BitVec.toNat ((BitVec.add_right_inj B).mp e)
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega
theorem Sep.same_l {B : Word} {n o' k : Nat} (h : n ≤ o') (hb : n ≤ 2 ^ 64 ∧ o' + k ≤ 2 ^ 64) :
    Sep B n (B + BitVec.ofNat 64 o') k := by
  have := Sep.same (B := B) (o := 0) (n := n) (o' := o') (k := k) (Or.inl (by omega)) (by omega)
  simpa using this
theorem Sep.same_r {B : Word} {o n k : Nat} (h : k ≤ o) (hb : o + n ≤ 2 ^ 64 ∧ k ≤ 2 ^ 64) :
    Sep (B + BitVec.ofNat 64 o) n B k := (Sep.same_l (B := B) h ⟨hb.2, hb.1⟩).symm

/-- A load after a store that misses it, as `exec` writes it. -/
theorem loadVal_write {op : LdOp} {m : Word → Byte} {a b : Word} {v n : Nat}
    (h : Sep b op.width a n) :
    loadVal op (Machine.writeLE m a v n) b = loadVal op m b := by
  cases op <;> simp only [loadVal, read8, read16, read32, read64, LdOp.width] at h ⊢ <;>
    rw [read_write h]

/-- A doubleword load of the doubleword just stored. -/
theorem loadVal_ld_same (m : Word → Byte) (a x : Word) :
    loadVal .ld (Machine.writeLE m a x.toNat 8) a = x := by
  simp only [loadVal, read64]
  rw [Machine.readLE_writeLE_same _ _ _ (by decide), Nat.mod_eq_of_lt (by have := x.isLt; simpa using this)]
  simp

/-- A doubleword load of a small constant just stored. -/
theorem loadVal_ld_same_nat (m : Word → Byte) (a : Word) (v : Nat) (h : v < 2 ^ 64) :
    loadVal .ld (Machine.writeLE m a v 8) a = BitVec.ofNat 64 v := by
  simp only [loadVal, read64]
  rw [Machine.readLE_writeLE_same _ _ _ (by decide), Nat.mod_eq_of_lt (by simpa using h)]

/-! ## Memory outside a frame -/

/-- `m` agrees with `Mo` at least `N` bytes past `B` (outside the frame `[B, B + N)`). -/
def Keep (B : Word) (N : Nat) (Mo m : Word → Byte) : Prop :=
  ∀ x, N ≤ (x - B).toNat → m x = Mo x

theorem Keep.refl (B : Word) (N : Nat) (Mo : Word → Byte) : Keep B N Mo Mo := fun _ _ => rfl

/-- A store inside the frame keeps what is outside. -/
theorem Keep.write {B : Word} {N : Nat} {Mo m : Word → Byte} {o n v : Nat} (h : o + n ≤ N)
    (hN : N < 2 ^ 64) (hk : Keep B N Mo m) : Keep B N Mo (Machine.writeLE m (B + BitVec.ofNat 64 o) v n) := by
  intro x hx
  rw [Machine.writeLE_other]
  · exact hk x hx
  · have : (x - (B + BitVec.ofNat 64 o)).toNat = (x - B).toNat - o := by
      rw [show x - (B + BitVec.ofNat 64 o) = (x - B) - BitVec.ofNat 64 o by
        rw [BitVec.sub_sub]]
      rw [BitVec.toNat_sub_of_le]
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    omega
theorem Keep.write0 {B : Word} {N : Nat} {Mo m : Word → Byte} {n v : Nat} (h : n ≤ N)
    (hN : N < 2 ^ 64) (hk : Keep B N Mo m) : Keep B N Mo (Machine.writeLE m B v n) := by
  have := Keep.write (o := 0) (n := n) (v := v) (by omega) hN hk
  simpa using this

/-- A load outside the frame reads the outside memory. -/
theorem loadVal_keep {B x : Word} {N L : Nat} {Mo m : Word → Byte} (op : LdOp) (k : Nat)
    (hk : Keep B N Mo m) (hx : ∀ i < L, N ≤ (x + BitVec.ofNat 64 i - B).toNat)
    (hl : k + op.width ≤ L) :
    loadVal op m (x + BitVec.ofNat 64 k) = loadVal op Mo (x + BitVec.ofNat 64 k) := by
  have hr : ∀ n, n ≤ op.width →
      Machine.readLE m (x + BitVec.ofNat 64 k) n = Machine.readLE Mo (x + BitVec.ofNat 64 k) n :=
    fun n hn => Machine.readLE_congr fun i hi => by
      rw [add_ofNat]; exact hk _ (hx _ (by omega))
  cases op <;> simp only [loadVal, read8, read16, read32, read64] <;>
    rw [hr _ (by simp [LdOp.width])]

/-! ## A flat state

`St s R p m`: `s` with registers `R`, pc `p` and memory `m`. The setters of `exec` fold into it,
so a run of straight code stays one `St` with a chain of register updates and one chain of
stores, instead of nested setters that each hold the whole store chain. -/

def St (s : State) (R : Reg → Word) (p : Word) (m : Word → Byte) : State :=
  { s with regs := R, pc := p, mem := m }

theorem st_eta (s : State) : s = St s s.regs s.pc s.mem := rfl

/-- One register update. -/
def upd (R : Reg → Word) (r : Reg) (v : Word) : Reg → Word := fun q => if q = r then v else R q

@[simp] theorem St_setReg (s : State) (R p m) (r : Reg) (v : Word) (h : r ≠ 0) :
    (St s R p m).setReg r v = St s (upd R r v) p m := by
  simp only [NoCompiler.ISA.RV64.State.setReg, h, ite_false, St]
  rfl
@[simp] theorem St_setReg0 (s : State) (R p m) (v : Word) : (St s R p m).setReg 0 v = St s R p m := by
  simp [NoCompiler.ISA.RV64.State.setReg]
@[simp] theorem St_setPc (s : State) (R p m) (q : Word) : (St s R p m).setPc q = St s R q m := rfl
@[simp] theorem St_setMem (s : State) (R p m) (m' : Word → Byte) :
    (St s R p m).setMem m' = St s R p m' := rfl
@[simp] theorem St_pc (s : State) (R p m) : (St s R p m).pc = p := rfl
@[simp] theorem St_regs (s : State) (R p m) : (St s R p m).regs = R := rfl
@[simp] theorem St_mem (s : State) (R p m) : (St s R p m).mem = m := rfl
@[simp] theorem St_exit (s : State) (R p m) : (St s R p m).exit = s.exit := rfl
@[simp] theorem St_reg (s : State) (R p m) (r : Reg) (h : r ≠ 0) : (St s R p m).reg r = R r := by
  simp [NoCompiler.ISA.RV64.State.reg, h, St]
@[simp] theorem upd_same (R : Reg → Word) (r : Reg) (v : Word) : upd R r v r = v := by simp [upd]
@[simp] theorem upd_other (R : Reg → Word) (r q : Reg) (v : Word) (h : q ≠ r) :
    upd R r v q = R q := by simp [upd, h]
@[simp] theorem upd_upd (R : Reg → Word) (r : Reg) (v v' : Word) :
    upd (upd R r v) r v' = upd R r v' := by
  funext q; simp only [upd]; split <;> rfl

/-- Part of a readable range. -/
theorem canRead_sub {P : Perm} {x : Word} {N o n : Nat} (h : P.canRead x N) (ho : o + n ≤ N) :
    P.canRead (x + BitVec.ofNat 64 o) n := by
  intro i hi; rw [add_ofNat]; exact h _ (by omega)
theorem canRead_sub0 {P : Perm} {x : Word} {N n : Nat} (h : P.canRead x N) (ho : n ≤ N) :
    P.canRead x n := fun i hi => h i (by omega)
/-- Part of a writable range. -/
theorem canWrite_sub {P : Perm} {x : Word} {N o n : Nat} (h : P.canWrite x N) (ho : o + n ≤ N) :
    P.canWrite (x + BitVec.ofNat 64 o) n := by
  intro i hi; rw [add_ofNat]; exact h _ (by omega)
theorem canWrite_sub0 {P : Perm} {x : Word} {N n : Nat} (h : P.canWrite x N) (ho : n ≤ N) :
    P.canWrite x n := fun i hi => h i (by omega)

theorem regs_eq (s : State) (r : Reg) (h : r ≠ 0) : s.regs r = s.reg r := by simp [NoCompiler.ISA.RV64.State.reg, h]

end Person.Conv.Run
