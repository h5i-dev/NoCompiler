import Person.Conv.Run
open NoCompiler.ISA.RV64

/-! # `nc_pair_dot`, run on its own

`nc_pair_dot(x, w, n)` returns `Σ_{i < 8n} w[i] · (x[i] + 128)` (64-bit, `w` the packed int64
weights). Proved for any placement `T` of its words: the code is position-independent.
-/

namespace Person.Conv.FastPath.PairDot
open NoCompiler Person.Conv.Run

/-- The words of `nc_pair_dot.s` (rv64g, no compressed instructions). -/
def words : List (BitVec 32) := [0x00000693#32, 0x00050703#32, 0x0005b783#32, 0x08070713#32, 0x02e787b3#32, 0x00f686b3#32, 0x00150703#32, 0x0085b783#32, 0x08070713#32, 0x02e787b3#32, 0x00f686b3#32, 0x00250703#32, 0x0105b783#32, 0x08070713#32, 0x02e787b3#32, 0x00f686b3#32, 0x00350703#32, 0x0185b783#32, 0x08070713#32, 0x02e787b3#32, 0x00f686b3#32, 0x00450703#32, 0x0205b783#32, 0x08070713#32, 0x02e787b3#32, 0x00f686b3#32, 0x00550703#32, 0x0285b783#32, 0x08070713#32, 0x02e787b3#32, 0x00f686b3#32, 0x00650703#32, 0x0305b783#32, 0x08070713#32, 0x02e787b3#32, 0x00f686b3#32, 0x00750703#32, 0x0385b783#32, 0x08070713#32, 0x02e787b3#32, 0x00f686b3#32, 0x00850513#32, 0x04058593#32, 0xfff60613#32, 0xf4061ae3#32, 0x00068513#32, 0x00008067#32]

/-- The sum of the first `n` terms. -/
def pd (M : Word → Byte) (x w : Word) : Nat → Word
  | 0 => 0
  | n + 1 => pd M x w n + loadVal .ld M (w + BitVec.ofNat 64 (8 * n)) *
      (loadVal .lb M (x + BitVec.ofNat 64 n) + 128#64)

/-- Eight more terms, with the addresses as the loop body forms them. -/
theorem pd8 (M : Word → Byte) (x w : Word) (j : Nat) :
    pd M x w (8 * (j + 1)) = pd M x w (8 * j)
      + loadVal .ld M (w + BitVec.ofNat 64 (64 * j)) * (loadVal .lb M (x + BitVec.ofNat 64 (8 * j)) + 128#64)
      + loadVal .ld M (w + BitVec.ofNat 64 (64 * j + 8)) * (loadVal .lb M (x + BitVec.ofNat 64 (8 * j + 1)) + 128#64)
      + loadVal .ld M (w + BitVec.ofNat 64 (64 * j + 16)) * (loadVal .lb M (x + BitVec.ofNat 64 (8 * j + 2)) + 128#64)
      + loadVal .ld M (w + BitVec.ofNat 64 (64 * j + 24)) * (loadVal .lb M (x + BitVec.ofNat 64 (8 * j + 3)) + 128#64)
      + loadVal .ld M (w + BitVec.ofNat 64 (64 * j + 32)) * (loadVal .lb M (x + BitVec.ofNat 64 (8 * j + 4)) + 128#64)
      + loadVal .ld M (w + BitVec.ofNat 64 (64 * j + 40)) * (loadVal .lb M (x + BitVec.ofNat 64 (8 * j + 5)) + 128#64)
      + loadVal .ld M (w + BitVec.ofNat 64 (64 * j + 48)) * (loadVal .lb M (x + BitVec.ofNat 64 (8 * j + 6)) + 128#64)
      + loadVal .ld M (w + BitVec.ofNat 64 (64 * j + 56)) * (loadVal .lb M (x + BitVec.ofNat 64 (8 * j + 7)) + 128#64) := by
  rw [show 8 * (j + 1) = 8 * j + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [pd, Nat.add_assoc, Nat.reduceAdd, Nat.mul_add, ← Nat.mul_assoc, Nat.reduceMul,
    Nat.add_zero]

/-- What the words decode to. -/
def instrs : List Instr := [Instr.iop IOp.addi 13 0 0x000#12, Instr.load LdOp.lb 14 10 0x000#12, Instr.load LdOp.ld 15 11 0x000#12, Instr.iop IOp.addi 14 14 0x080#12, Instr.rop ROp.mul 15 15 14, Instr.rop ROp.add 13 13 15, Instr.load LdOp.lb 14 10 0x001#12, Instr.load LdOp.ld 15 11 0x008#12, Instr.iop IOp.addi 14 14 0x080#12, Instr.rop ROp.mul 15 15 14, Instr.rop ROp.add 13 13 15, Instr.load LdOp.lb 14 10 0x002#12, Instr.load LdOp.ld 15 11 0x010#12, Instr.iop IOp.addi 14 14 0x080#12, Instr.rop ROp.mul 15 15 14, Instr.rop ROp.add 13 13 15, Instr.load LdOp.lb 14 10 0x003#12, Instr.load LdOp.ld 15 11 0x018#12, Instr.iop IOp.addi 14 14 0x080#12, Instr.rop ROp.mul 15 15 14, Instr.rop ROp.add 13 13 15, Instr.load LdOp.lb 14 10 0x004#12, Instr.load LdOp.ld 15 11 0x020#12, Instr.iop IOp.addi 14 14 0x080#12, Instr.rop ROp.mul 15 15 14, Instr.rop ROp.add 13 13 15, Instr.load LdOp.lb 14 10 0x005#12, Instr.load LdOp.ld 15 11 0x028#12, Instr.iop IOp.addi 14 14 0x080#12, Instr.rop ROp.mul 15 15 14, Instr.rop ROp.add 13 13 15, Instr.load LdOp.lb 14 10 0x006#12, Instr.load LdOp.ld 15 11 0x030#12, Instr.iop IOp.addi 14 14 0x080#12, Instr.rop ROp.mul 15 15 14, Instr.rop ROp.add 13 13 15, Instr.load LdOp.lb 14 10 0x007#12, Instr.load LdOp.ld 15 11 0x038#12, Instr.iop IOp.addi 14 14 0x080#12, Instr.rop ROp.mul 15 15 14, Instr.rop ROp.add 13 13 15, Instr.iop IOp.addi 10 10 0x008#12, Instr.iop IOp.addi 11 11 0x040#12, Instr.iop IOp.addi 12 12 0xfff#12, Instr.branch BrOp.bne 12 0 0x1f54#13, Instr.iop IOp.addi 10 13 0x000#12, Instr.jalr 0 1 0x000#12]

theorem decodes : words.map decode = instrs.map some := by decide

/-- The loop head (`.Lchunk`, `T + 4`) after `j` chunks of 8 terms. -/
structure Inv (T x w : Word) (n : Nat) (M : Word → Byte) (R : Reg → Word) (j : Nat)
    (s : State) : Prop where
  pc : s.pc = T + BitVec.ofNat 64 (4 * 1)
  live : s.exit = none
  mem : s.mem = M
  r10 : s.reg 10 = x + BitVec.ofNat 64 (8 * j)
  r11 : s.reg 11 = w + BitVec.ofNat 64 (64 * j)
  r12 : s.reg 12 = BitVec.ofNat 64 (n - j)
  r13 : s.reg 13 = pd M x w (8 * j)
  frame : ∀ r : Reg, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 → s.reg r = R r

/-- The simp set of one symbolic step. -/
macro "rvsimp" : tactic => `(tactic| simp -failIfUnchanged only [exec, ea, evalI, evalR, LdOp.width, aligned_one,
  ite_true, NoCompiler.ISA.RV64.Reach.opt_some, NoCompiler.ISA.RV64.State.setPc_pc, NoCompiler.ISA.RV64.State.setReg_pc, NoCompiler.ISA.RV64.State.setPc_reg,
  NoCompiler.ISA.RV64.State.setPc_mem, NoCompiler.ISA.RV64.State.setReg_mem, NoCompiler.ISA.RV64.State.setPc_exit, NoCompiler.ISA.RV64.State.setReg_exit,
  NoCompiler.ISA.RV64.State.reg_setReg_same, NoCompiler.ISA.RV64.State.reg_setReg_other, ne_eq, Fin.reduceEq, not_false_eq_true,
  BitVec.reduceSignExtend, add_ofNat, add_lit, Nat.reduceAdd, Nat.reduceMul, Nat.add_zero,
  BitVec.add_zero, setReg_zero])

set_option hygiene false in
/-- Step over instruction `k` of `instrs` (`hI`, `hD` in scope). -/
macro "rv " k:num : tactic => `(tactic| (
  refine stepAt hI hD (by decide) ($k) (by decide)
    (by rvsimp <;> simp -failIfUnchanged only [*, add_ofNat, add_lit])
    (by rvsimp <;> simp -failIfUnchanged only [*]) ?_ ?_
  · simp only [instrs, List.getElem_cons_succ, List.getElem_cons_zero, InstrOk]
    try trivial
    try (rvsimp <;> simp -failIfUnchanged only [*, add_ofNat, add_lit] <;>
         first | exact rdx _ (by omega) | exact rdw _ (by omega) (by omega))
  simp only [instrs, List.getElem_cons_succ, List.getElem_cons_zero]
  rvsimp
  try simp only [*, add_ofNat, add_lit]
  try rw [if_pos (al _ (by omega))]
  try simp only [NoCompiler.ISA.RV64.Reach.opt_some]))

/-- After the last chunk: at `mv a0, a3` (instruction 45). -/
structure Done (T x w : Word) (n : Nat) (M : Word → Byte) (R : Reg → Word) (s : State) : Prop where
  pc : s.pc = T + BitVec.ofNat 64 (4 * 45)
  live : s.exit = none
  mem : s.mem = M
  r13 : s.reg 13 = pd M x w (8 * n)
  frame : ∀ r : Reg, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 → s.reg r = R r

/-- The counter's decrement. -/
theorem dec (n j : Nat) (hj : j < n) :
    BitVec.ofNat 64 (n - j) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - (j + 1)) := by
  rw [show n - j = n - (j + 1) + 1 by omega, BitVec.ofNat_add, BitVec.add_assoc]
  simp only [BitVec.reduceAdd, BitVec.add_zero]

theorem ofNat_ne_zero (m : Nat) (h0 : 0 < m) (hm : m < 2 ^ 64) : BitVec.ofNat 64 m ≠ 0#64 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm] at this
  exact absurd this (by rw [BitVec.toNat_ofNat]; omega)

set_option maxHeartbeats 4000000 in
/-- One chunk of 8 terms, from the loop head. -/
theorem chunk {c : Code} {T x w : Word} {n : Nat} {M : Word → Byte} {R : Reg → Word} {P : Perm}
    {D : Dom} {j : Nat} {s : State} (hj : j < n) (hn : n < 2 ^ 32)
    (rdx : ∀ i, i < 8 * n → P.canRead (x + BitVec.ofNat 64 i) 1)
    (rdw : ∀ i, i < 64 * n → i % 8 = 0 → P.canRead (w + BitVec.ofNat 64 i) 8)
    (al : ∀ i, i % 8 = 0 → aligned (w + BitVec.ofNat 64 i) 8)
    (alT : aligned (T + 4#64) 4)
    (hI : HasI c T instrs) (hD : Machine.Dom.sub ([(T, 4 * instrs.length)] : Dom) D)
    (h : Inv T x w n M R j s) :
    Reach c P D (fun t => (j + 1 < n ∧ Inv T x w n M R (j + 1) t) ∨
      (j + 1 = n ∧ Done T x w n M R t)) s := by
  obtain ⟨pc, live, mem, r10, r11, r12, r13, frame⟩ := h
  rv 1
  rv 2
  rv 3
  rv 4
  rv 5
  rv 6
  rv 7
  rv 8
  rv 9
  rv 10
  rv 11
  rv 12
  rv 13
  rv 14
  rv 15
  rv 16
  rv 17
  rv 18
  rv 19
  rv 20
  rv 21
  rv 22
  rv 23
  rv 24
  rv 25
  rv 26
  rv 27
  rv 28
  rv 29
  rv 30
  rv 31
  rv 32
  rv 33
  rv 34
  rv 35
  rv 36
  rv 37
  rv 38
  rv 39
  rv 40
  rv 41
  rv 42
  rv 43
  refine stepAt hI hD (by decide) 44 (by decide)
    (by rvsimp <;> simp -failIfUnchanged only [*, add_ofNat, add_lit])
    (by rvsimp <;> simp -failIfUnchanged only [*]) trivial ?_
  simp only [instrs, List.getElem_cons_succ, List.getElem_cons_zero]
  rvsimp
  simp only [r12, evalBr, dec n j hj, Nat.reduceAdd, NoCompiler.ISA.RV64.State.reg_zero]
  by_cases hm : j + 1 < n
  · rw [if_pos (by simpa [bne_iff_ne] using ofNat_ne_zero (n - (j + 1)) (by omega) (by omega))]
    simp only [jumpTo, BitVec.reduceOfNat, if_pos alT, NoCompiler.ISA.RV64.Reach.opt_some]
    refine .done (Or.inl ⟨hm, ?_⟩)
    constructor
    all_goals (rvsimp <;> simp -failIfUnchanged only [*, add_ofNat, add_lit, Nat.mul_add, Nat.mul_one])
    · rw [show 8 * j + 8 = 8 * (j + 1) by omega, pd8]
    · intro r h10 h11 h12 h13 h14 h15
      simp only [NoCompiler.ISA.RV64.State.setPc_reg, NoCompiler.ISA.RV64.State.reg_setReg_other, h10, h11, h12, h13, h14, h15, ne_eq,
        not_false_eq_true]
      exact frame r h10 h11 h12 h13 h14 h15
  · rw [if_neg (by simp [show n - (j + 1) = 0 by omega])]
    rw [NoCompiler.ISA.RV64.Reach.opt_some]
    refine .done (Or.inr ⟨by omega, ?_⟩)
    have hn' : n = j + 1 := by omega
    subst hn'
    constructor
    all_goals (rvsimp <;> simp -failIfUnchanged only [*, add_ofNat, add_lit, Nat.mul_add, Nat.mul_one])
    · rw [show 8 * j + 8 = 8 * (j + 1) by omega, pd8]
    · intro r h10 h11 h12 h13 h14 h15
      simp only [NoCompiler.ISA.RV64.State.setPc_reg, NoCompiler.ISA.RV64.State.reg_setReg_other, h10, h11, h12, h13, h14, h15, ne_eq,
        not_false_eq_true]
      exact frame r h10 h11 h12 h13 h14 h15

/-- `nc_pair_dot` from its entry at `T`: it returns `pd M x w (8n)` in `a0`, writes no memory, and
    keeps every register but `a0..a5`. -/
theorem pair_dot {c : Code} {T x w : Word} {n : Nat} {M : Word → Byte} {P : Perm} {D : Dom}
    {s : State} (hn0 : 0 < n) (hn : n < 2 ^ 32)
    (rdx : ∀ i, i < 8 * n → P.canRead (x + BitVec.ofNat 64 i) 1)
    (rdw : ∀ i, i < 64 * n → i % 8 = 0 → P.canRead (w + BitVec.ofNat 64 i) 8)
    (al : ∀ i, i % 8 = 0 → aligned (w + BitVec.ofNat 64 i) 8)
    (alT : aligned (T + 4#64) 4)
    (hI : HasI c T instrs) (hD : Machine.Dom.sub ([(T, 4 * instrs.length)] : Dom) D)
    (pc : s.pc = T) (live : s.exit = none) (mem : s.mem = M) (r10 : s.reg 10 = x)
    (r11 : s.reg 11 = w) (r12 : s.reg 12 = BitVec.ofNat 64 n) (ra : aligned (s.reg 1) 4) :
    Reach c P D (fun t => t.pc = s.reg 1 ∧ t.exit = none ∧ t.mem = M ∧
      t.reg 10 = pd M x w (8 * n) ∧
      ∀ r : Reg, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 → t.reg r = s.reg r) s := by
  have frame0 : ∀ r : Reg, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 →
      s.reg r = s.reg r := fun _ _ _ _ _ _ _ => rfl
  -- `li a3, 0`, into the loop head with no chunk done
  refine stepAt hI hD (by decide) 0 (by decide) (by simp [pc]) live trivial ?_
  simp only [instrs, List.getElem_cons_zero]
  rvsimp
  simp only [NoCompiler.ISA.RV64.State.reg_zero, BitVec.zero_add]
  -- the loop
  have loop : ∀ j t, (j < n ∧ Inv T x w n M (fun r => s.reg r) j t) →
      Reach c P D (Done T x w n M (fun r => s.reg r)) t := by
    refine Core.Reach.wf (measure (fun j => n - j)).wf _ ?_
    rintro j t ⟨hj, inv⟩
    refine Core.Reach.mono ?_ (chunk hj hn rdx rdw al alT hI hD inv)
    rintro t' (⟨hm, inv'⟩ | ⟨_, done⟩)
    · exact Or.inr ⟨j + 1, ⟨hm, inv'⟩, show n - (j + 1) < n - j by omega⟩
    · exact Or.inl done
  refine Core.Reach.trans (loop 0 _ ⟨hn0, ?_⟩) ?_
  · constructor
    all_goals (rvsimp <;> simp -failIfUnchanged only [*, add_ofNat, add_lit, Nat.mul_zero,
      Nat.sub_zero, BitVec.add_zero, pd, BitVec.ofNat_eq_ofNat])
    · intro r h10 h11 h12 h13 h14 h15
      simp -failIfUnchanged only [NoCompiler.ISA.RV64.State.setPc_reg, NoCompiler.ISA.RV64.State.reg_setReg_other, h13, ne_eq,
        not_false_eq_true]
  rintro t ⟨tpc, tlive, tmem, t13, tframe⟩
  refine stepAt hI hD (by decide) 45 (by decide) tpc tlive trivial ?_
  simp only [instrs, List.getElem_cons_succ, List.getElem_cons_zero]
  rvsimp
  refine stepAt hI hD (by decide) 46 (by decide)
    (by rvsimp <;> simp -failIfUnchanged only [tpc, add_ofNat, add_lit]) (by rvsimp <;> simp [tlive]) trivial ?_
  simp only [instrs, List.getElem_cons_succ, List.getElem_cons_zero]
  rvsimp
  have r1 := tframe 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [jumpTo, NoCompiler.ISA.RV64.State.setPc_reg, NoCompiler.ISA.RV64.State.reg_setReg_other, ne_eq, Fin.reduceEq,
    not_false_eq_true, r1, and_not_one ra, if_pos ra, NoCompiler.ISA.RV64.Reach.opt_some]
  refine .done ⟨by simp, by simp [tlive], by simp [tmem], by simp [t13], ?_⟩
  intro r h10 h11 h12 h13 h14 h15
  simp only [NoCompiler.ISA.RV64.State.setPc_reg, NoCompiler.ISA.RV64.State.reg_setReg_other, h10, ne_eq, not_false_eq_true]
  exact tframe r h10 h11 h12 h13 h14 h15

end Person.Conv.FastPath.PairDot
