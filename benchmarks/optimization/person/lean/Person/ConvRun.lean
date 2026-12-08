import NoCompiler.Rel.Main

/-! # Running straight code and loops of a linked RV64 image, by hand

The one-sided facts of the ConvPerChannel proof (`Person.ConvFast`): code `ws` placed at `T`
(`Has`), one instruction at a time (`stepAt`, the generic `Reach.exec_step` with the word
decoded), loops by `Core.Reach.wf` on a counter.
-/

namespace Person.ConvRun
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
    Shared.Dom.mem ([(T, n)] : Dom) (T + BitVec.ofNat 64 (4 * k)) := by
  simp only [Shared.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
  rw [show T + BitVec.ofNat 64 (4 * k) - T = BitVec.ofNat 64 (4 * k) by bv_omega,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hk

/-- One instruction: `Reach.exec_step` at `T + 4k`, inside any domain that holds the code. -/
theorem stepAt {c : Code} {T : Word} {is : List Instr} {P : Perm} {D : Dom}
    {Q : State → Prop} {s : State} (h : HasI c T is) (hD : Shared.Dom.sub ([(T, 4 * is.length)] : Dom) D)
    (hlen : 4 * is.length < 2 ^ 64) (k : Nat) (hk : k < is.length)
    (pc : s.pc = T + BitVec.ofNat 64 (4 * k))
    (live : s.exit = none) (ok : InstrOk P is[k] s) (nx : Reach.opt c P D Q (exec is[k] s)) :
    Reach c P D Q s :=
  Reach.exec_step (pc ▸ hD _ (mem_at (by omega) hlen)) live (pc ▸ h k hk) ok nx

/-- `x + a + b` with literal offsets, as one offset. -/
theorem add_ofNat (x : Word) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- The same with a literal second offset (`s.pc + 4`, a load's offset). -/
theorem add_lit (x : Word) (a b : Nat) :
    x + BitVec.ofNat 64 a + (no_index (OfNat.ofNat b : Word)) = x + BitVec.ofNat 64 (a + b) :=
  add_ofNat x a b

/-- Writes to `x0` are discarded. -/
theorem setReg_zero (s : State) (v : Word) : s.setReg 0 v = s := by simp [State.setReg]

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
    Shared.readLE (Shared.writeLE m a v n) b k = Shared.readLE m b k := by
  apply Shared.readLE_congr
  intro i hi
  apply Shared.writeLE_other
  apply Nat.le_of_not_lt
  intro hlt
  apply h i hi _ hlt
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  bv_omega

end Person.ConvRun
