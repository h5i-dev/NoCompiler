import Person.Conv.FastPath.Folds
import Person.Conv.RequantCall
import Person.Conv.Arithmetic.Cell
import Person.Conv.Arithmetic.Basic
import Person.Conv.Arithmetic.Swap
open NoCompiler.ISA.RV64

/-! # `nc_conv_body`, run on its own

The patch's fast path (conv/src/conv_fast.s), followed in the image by `nc_pair_dot`. Proved for any
placement `T`; the two requantization calls (`auipc`/`jalr` at 102 and 131) keep their immediates
as parameters, since they depend on where the patch is placed.
-/

namespace Person.Conv.FastPath.Body
open NoCompiler Person.Conv.Run Person.Conv.RequantCall Person.Conv.Arithmetic.Basic

set_option maxRecDepth 8000

/-- The body's words with the two requantization calls' `auipc`/`jalr` pairs left out. -/
def words : List (BitVec 32) := [0x81010113#32, 0x7e113423#32, 0x7e813023#32, 0x7c913c23#32, 0x7d213823#32, 0x7d313423#32, 0x7d413023#32, 0x7b513c23#32, 0x7b613823#32, 0x7b713423#32, 0x7b813023#32, 0x79913c23#32, 0x79a13823#32, 0x79b13423#32, 0xf0010113#32, 0x0047a783#32, 0x02e13823#32, 0x02c13423#32, 0x02b13023#32, 0x08f13023#32, 0x1ef05463#32, 0x04013c23#32, 0x000015b7#32, 0x9005859b#32, 0x00b105b3#32, 0x0005b583#32, 0x00001637#32, 0x8f06061b#32, 0x00c10633#32, 0x00063c03#32, 0x01c52c83#32, 0x0106e703#32, 0x00c6a603#32, 0x0086a683#32, 0x02852d83#32, 0x02c52483#32, 0x00070d1b#32, 0x02d6063b#32, 0x41f7551b#32, 0x01d5551b#32, 0x00e13c23#32, 0x00a7053b#32, 0x4035551b#32, 0x06a13823#32, 0x00100513#32, 0x04c13023#32, 0x0aa67533#32, 0x00a13823#32, 0x001d1513#32, 0x02a13c23#32, 0x00158513#32, 0x04a13823#32, 0x0300006f#32, 0x05813583#32, 0x00258593#32, 0x04813803#32, 0x03813503#32, 0x00a80833#32, 0x05013503#32, 0x00250513#32, 0x04a13823#32, 0x08013503#32, 0x04b13c23#32, 0x12a5de63#32, 0x03a05c63#32, 0x08810513#32, 0x01813583#32, 0x00080613#32, 0x01a606b3#32, 0x00068683#32, 0x00060703#32, 0x01869693#32, 0x00e686b3#32, 0x00d53023#32, 0x00850513#32, 0xfff58593#32, 0x00160613#32, 0xfc059ee3#32, 0x05013423#32, 0x04013503#32, 0xf8050ae3#32, 0x05813503#32, 0x00251513#32, 0x00ac05b3#32, 0x06b13423#32, 0x02013603#32, 0x00a605b3#32, 0x06b13c23#32, 0x02813583#32, 0x00a58933#32, 0x00456513#32, 0x00ac06b3#32, 0x06d13023#32, 0x00a60b33#32, 0x00a589b3#32, 0x03013a83#32, 0x05013b83#32, 0x01013a03#32, 0x03c0006f#32, 0x000b2583#32, 0x0009a603#32, 0x0004051b#32, 0xfffff097#32, 0xc80080e7#32, 0x0195053b#32, 0x0bb56533#32, 0x0a954533#32, 0x00ab8023#32, 0xfffa0a13#32, 0x08013503#32, 0x00ab8bb3#32, 0x01aa8ab3#32, 0xf00a0ae3#32, 0x08810593#32, 0x000a8513#32, 0x07013603#32, 0x00000097#32, 0x0a8080e7#32, 0x02851593#32, 0x4285d713#32, 0x00070693#32, 0x000c0863#32, 0x06813583#32, 0x0005a583#32, 0x00e586bb#32, 0x07813583#32, 0x0005a583#32, 0x00092603#32, 0x40e50533#32, 0x01855413#32, 0x00068513#32, 0xfffff097#32, 0xc0c080e7#32, 0x0195053b#32, 0x0bb56533#32, 0x0a954533#32, 0xfeab8fa3#32, 0xf60c04e3#32, 0x06013503#32, 0x00052503#32, 0x0085043b#32, 0xf59ff06f#32, 0x10010113#32, 0x7e813083#32, 0x7e013403#32, 0x7d813483#32, 0x7d013903#32, 0x7c813983#32, 0x7c013a03#32, 0x7b813a83#32, 0x7b013b03#32, 0x7a813b83#32, 0x7a013c03#32, 0x79813c83#32, 0x79013d03#32, 0x78813d83#32, 0x7f010113#32, 0x00008067#32]

/-- What the words decode to, the requantization calls as given. -/
def instrs (h1 : BitVec 20) (l1 : BitVec 12) (h2 : BitVec 20) (l2 : BitVec 12) : List Instr := [
  Instr.iop IOp.addi 2 2 0x810#12,
  Instr.store StOp.sd 2 1 0x7e8#12,
  Instr.store StOp.sd 2 8 0x7e0#12,
  Instr.store StOp.sd 2 9 0x7d8#12,
  Instr.store StOp.sd 2 18 0x7d0#12,
  Instr.store StOp.sd 2 19 0x7c8#12,
  Instr.store StOp.sd 2 20 0x7c0#12,
  Instr.store StOp.sd 2 21 0x7b8#12,
  Instr.store StOp.sd 2 22 0x7b0#12,
  Instr.store StOp.sd 2 23 0x7a8#12,
  Instr.store StOp.sd 2 24 0x7a0#12,
  Instr.store StOp.sd 2 25 0x798#12,
  Instr.store StOp.sd 2 26 0x790#12,
  Instr.store StOp.sd 2 27 0x788#12,
  Instr.iop IOp.addi 2 2 0xf00#12,
  Instr.load LdOp.lw 15 15 0x004#12,
  Instr.store StOp.sd 2 14 0x030#12,
  Instr.store StOp.sd 2 12 0x028#12,
  Instr.store StOp.sd 2 11 0x020#12,
  Instr.store StOp.sd 2 15 0x080#12,
  Instr.branch BrOp.bge 0 15 0x01e8#13,
  Instr.store StOp.sd 2 0 0x058#12,
  Instr.lui 11 0x00001#20,
  Instr.addiw 11 11 0x900#12,
  Instr.rop ROp.add 11 2 11,
  Instr.load LdOp.ld 11 11 0x000#12,
  Instr.lui 12 0x00001#20,
  Instr.addiw 12 12 0x8f0#12,
  Instr.rop ROp.add 12 2 12,
  Instr.load LdOp.ld 24 12 0x000#12,
  Instr.load LdOp.lw 25 10 0x01c#12,
  Instr.load LdOp.lwu 14 13 0x010#12,
  Instr.load LdOp.lw 12 13 0x00c#12,
  Instr.load LdOp.lw 13 13 0x008#12,
  Instr.load LdOp.lw 27 10 0x028#12,
  Instr.load LdOp.lw 9 10 0x02c#12,
  Instr.addiw 26 14 0x000#12,
  Instr.rwop RWOp.mulw 12 12 13,
  Instr.shiftw ShWOp.sraiw 10 14 0x1f#5,
  Instr.shiftw ShWOp.srliw 10 10 0x1d#5,
  Instr.store StOp.sd 2 14 0x018#12,
  Instr.rwop RWOp.addw 10 14 10,
  Instr.shiftw ShWOp.sraiw 10 10 0x03#5,
  Instr.store StOp.sd 2 10 0x070#12,
  Instr.iop IOp.addi 10 0 0x001#12,
  Instr.store StOp.sd 2 12 0x040#12,
  Instr.rop ROp.maxu 10 12 10,
  Instr.store StOp.sd 2 10 0x010#12,
  Instr.shift ShOp.slli 10 26 0x01#6,
  Instr.store StOp.sd 2 10 0x038#12,
  Instr.iop IOp.addi 10 11 0x001#12,
  Instr.store StOp.sd 2 10 0x050#12,
  Instr.jal 0 0x000030#21,
  Instr.load LdOp.ld 11 2 0x058#12,
  Instr.iop IOp.addi 11 11 0x002#12,
  Instr.load LdOp.ld 16 2 0x048#12,
  Instr.load LdOp.ld 10 2 0x038#12,
  Instr.rop ROp.add 16 16 10,
  Instr.load LdOp.ld 10 2 0x050#12,
  Instr.iop IOp.addi 10 10 0x002#12,
  Instr.store StOp.sd 2 10 0x050#12,
  Instr.load LdOp.ld 10 2 0x080#12,
  Instr.store StOp.sd 2 11 0x058#12,
  Instr.branch BrOp.bge 11 10 0x013c#13,
  Instr.branch BrOp.bge 0 26 0x0038#13,
  Instr.iop IOp.addi 10 2 0x088#12,
  Instr.load LdOp.ld 11 2 0x018#12,
  Instr.iop IOp.addi 12 16 0x000#12,
  Instr.rop ROp.add 13 12 26,
  Instr.load LdOp.lb 13 13 0x000#12,
  Instr.load LdOp.lb 14 12 0x000#12,
  Instr.shift ShOp.slli 13 13 0x18#6,
  Instr.rop ROp.add 13 13 14,
  Instr.store StOp.sd 10 13 0x000#12,
  Instr.iop IOp.addi 10 10 0x008#12,
  Instr.iop IOp.addi 11 11 0xfff#12,
  Instr.iop IOp.addi 12 12 0x001#12,
  Instr.branch BrOp.bne 11 0 0x1fdc#13,
  Instr.store StOp.sd 2 16 0x048#12,
  Instr.load LdOp.ld 10 2 0x040#12,
  Instr.branch BrOp.beq 10 0 0x1f94#13,
  Instr.load LdOp.ld 10 2 0x058#12,
  Instr.shift ShOp.slli 10 10 0x02#6,
  Instr.rop ROp.add 11 24 10,
  Instr.store StOp.sd 2 11 0x068#12,
  Instr.load LdOp.ld 12 2 0x020#12,
  Instr.rop ROp.add 11 12 10,
  Instr.store StOp.sd 2 11 0x078#12,
  Instr.load LdOp.ld 11 2 0x028#12,
  Instr.rop ROp.add 18 11 10,
  Instr.iop IOp.ori 10 10 0x004#12,
  Instr.rop ROp.add 13 24 10,
  Instr.store StOp.sd 2 13 0x060#12,
  Instr.rop ROp.add 22 12 10,
  Instr.rop ROp.add 19 11 10,
  Instr.load LdOp.ld 21 2 0x030#12,
  Instr.load LdOp.ld 23 2 0x050#12,
  Instr.load LdOp.ld 20 2 0x010#12,
  Instr.jal 0 0x00003c#21,
  Instr.load LdOp.lw 11 22 0x000#12,
  Instr.load LdOp.lw 12 19 0x000#12,
  Instr.addiw 10 8 0x000#12,
  Instr.auipc 1 h1,
  Instr.jalr 1 1 l1,
  Instr.rwop RWOp.addw 10 10 25,
  Instr.rop ROp.max 10 10 27,
  Instr.rop ROp.min 10 10 9,
  Instr.store StOp.sb 23 10 0x000#12,
  Instr.iop IOp.addi 20 20 0xfff#12,
  Instr.load LdOp.ld 10 2 0x080#12,
  Instr.rop ROp.add 23 23 10,
  Instr.rop ROp.add 21 21 26,
  Instr.branch BrOp.beq 20 0 0x1f14#13,
  Instr.iop IOp.addi 11 2 0x088#12,
  Instr.iop IOp.addi 10 21 0x000#12,
  Instr.load LdOp.ld 12 2 0x070#12,
  Instr.auipc 1 0x00000#20,
  Instr.jalr 1 1 0x0a8#12,
  Instr.shift ShOp.slli 11 10 0x28#6,
  Instr.shift ShOp.srai 14 11 0x28#6,
  Instr.iop IOp.addi 13 14 0x000#12,
  Instr.branch BrOp.beq 24 0 0x0010#13,
  Instr.load LdOp.ld 11 2 0x068#12,
  Instr.load LdOp.lw 11 11 0x000#12,
  Instr.rwop RWOp.addw 13 11 14,
  Instr.load LdOp.ld 11 2 0x078#12,
  Instr.load LdOp.lw 11 11 0x000#12,
  Instr.load LdOp.lw 12 18 0x000#12,
  Instr.rop ROp.sub 10 10 14,
  Instr.shift ShOp.srli 8 10 0x18#6,
  Instr.iop IOp.addi 10 13 0x000#12,
  Instr.auipc 1 h2,
  Instr.jalr 1 1 l2,
  Instr.rwop RWOp.addw 10 10 25,
  Instr.rop ROp.max 10 10 27,
  Instr.rop ROp.min 10 10 9,
  Instr.store StOp.sb 23 10 0xfff#12,
  Instr.branch BrOp.beq 24 0 0x1f68#13,
  Instr.load LdOp.ld 10 2 0x060#12,
  Instr.load LdOp.lw 10 10 0x000#12,
  Instr.rwop RWOp.addw 8 10 8,
  Instr.jal 0 0x1fff58#21,
  Instr.iop IOp.addi 2 2 0x100#12,
  Instr.load LdOp.ld 1 2 0x7e8#12,
  Instr.load LdOp.ld 8 2 0x7e0#12,
  Instr.load LdOp.ld 9 2 0x7d8#12,
  Instr.load LdOp.ld 18 2 0x7d0#12,
  Instr.load LdOp.ld 19 2 0x7c8#12,
  Instr.load LdOp.ld 20 2 0x7c0#12,
  Instr.load LdOp.ld 21 2 0x7b8#12,
  Instr.load LdOp.ld 22 2 0x7b0#12,
  Instr.load LdOp.ld 23 2 0x7a8#12,
  Instr.load LdOp.ld 24 2 0x7a0#12,
  Instr.load LdOp.ld 25 2 0x798#12,
  Instr.load LdOp.ld 26 2 0x790#12,
  Instr.load LdOp.ld 27 2 0x788#12,
  Instr.iop IOp.addi 2 2 0x7f0#12,
  Instr.jalr 0 1 0x000#12]

theorem length_instrs (h1 l1 h2 l2) : (instrs h1 l1 h2 l2).length = 158 := rfl

/-- The simp set of one symbolic step. -/
macro "bsimp" : tactic => `(tactic| simp -failIfUnchanged only [exec, ea, evalI, evalR, evalRW,
  evalSh, evalShW, w32, sext32, LdOp.width, StOp.width, aligned_one, ite_true, NoCompiler.ISA.RV64.Reach.opt_some,
  St_setReg, St_setReg0, St_setPc, St_setMem, St_pc, St_regs, St_mem, St_exit, St_reg, upd_same,
  upd_other, NoCompiler.ISA.RV64.State.reg_zero, ne_eq,
  Fin.reduceEq, not_false_eq_true, BitVec.reduceSignExtend, BitVec.reduceSetWidth,
  BitVec.reduceShiftLeft, BitVec.reduceHShiftLeft, BitVec.reduceHShiftRight,
  BitVec.reduceSShiftRight, BitVec.reduceMul, BitVec.reduceSub, BitVec.reduceAnd, BitVec.reduceNot,
  BitVec.reduceSLT, BitVec.reduceULT, BitVec.reduceAdd, BitVec.reduceOfNat, upd_upd, add_ofNat, add_lit, add_lit0,
  Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.add_zero, BitVec.add_zero, evalBr, jumpTo,
  BitVec.reduceToNat,
  Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false])

/-- Two ranges miss: off one base, or parts of ranges known (by a hypothesis) to miss. -/
macro "sep_tac" : tactic => `(tactic| (
  simp only [LdOp.width]
  first
  | (apply Sep.same <;> omega) | (apply Sep.same_l <;> omega)
  | (apply Sep.same_r <;> omega)
  | (apply Sep.sub <;> first | assumption | omega)
  | (apply Sep.sub_l <;> first | assumption | omega)
  | (apply Sep.sub_r <;> first | assumption | omega)
  | (apply Sep.sub_0 <;> first | assumption | omega)
  | (apply Sep.symm; apply Sep.sub <;> first | assumption | omega)
  | (apply Sep.symm; apply Sep.sub_l <;> first | assumption | omega)
  | (apply Sep.symm; apply Sep.sub_r <;> first | assumption | omega)
  | (apply Sep.symm; apply Sep.sub_0 <;> first | assumption | omega)
  | fail "sep_tac"))

set_option hygiene false in
/-- Step over instruction `k` (`hI`, `hD` in scope). -/
macro "rb " k:num : tactic => `(tactic| (
  refine stepAt hI hD (by rw [length_instrs]; decide) ($k) (by rw [length_instrs]; decide)
    (by bsimp <;> simp -failIfUnchanged only [*, add_ofNat, add_lit, add_lit0])
    (by bsimp <;> simp -failIfUnchanged only [*]) ?_ ?_
  · simp only [instrs, List.getElem_cons_succ, List.getElem_cons_zero, InstrOk]
    try trivial
    try (bsimp <;> simp -failIfUnchanged only [*, add_ofNat, add_lit, add_lit0] <;>
      first
      | (apply canWrite_sub <;> first | assumption | omega)
      | (apply canRead_sub <;> first | assumption | omega)
      | (apply canWrite_sub0 <;> first | assumption | omega)
      | (apply canRead_sub0 <;> first | assumption | omega)
      | fail "perm")
  simp only [instrs, List.getElem_cons_succ, List.getElem_cons_zero]
  bsimp
  try simp -failIfUnchanged only [*, add_ofNat, add_lit, add_lit0]
  try simp only [loadVal_ld_same]
  try simp (disch := sep_tac) only [loadVal_write]
  try simp only [loadVal_ld_same]
  try simp -failIfUnchanged only [*]
  try simp (disch := first | assumption | bv_omega | fail "arith") only [sx, mulw, ofNat_mul]
  try simp (disch := first | assumption | decide | omega | fail "al") only [aligned_add, ite_true,
    NoCompiler.ISA.RV64.Reach.opt_some, zero_slt, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
    St_setPc]))

/-- What the body is run with: the code, the frame base `B` (the entry `sp` is `B + 2288`), the
arguments, the dimensions read at entry, and what the guard and the entry precondition give. -/
structure Hyp (c : Code) (P : Perm) (Dm : Dom) (T B : Word) (h1 : BitVec 20) (l1 : BitVec 12)
    (h2 : BitVec 20) (l2 : BitVec 12) (M0 : Word → Byte)
    (prm mlt shf ish inp fsh flt bias out oo mn mx : Word) (D OD H W : Nat) : Prop where
  code : HasI c T (instrs h1 l1 h2 l2 ++ Person.Conv.FastPath.PairDot.instrs)
  dom : Machine.Dom.sub ([(T, 4 * (instrs h1 l1 h2 l2 ++ Person.Conv.FastPath.PairDot.instrs).length)] : Dom) Dm
  -- the dimensions (guard)
  hD : 8 ≤ D ∧ D ≤ 256 ∧ D % 8 = 0
  hOD : 2 ≤ OD ∧ OD ≤ 256 ∧ OD % 2 = 0
  hH : 1 ≤ H ∧ H ≤ 128
  hW : 1 ≤ W ∧ W ≤ 128
  -- what the prologue loads
  mOD : loadVal .lw M0 (fsh + 4#64) = BitVec.ofNat 64 OD
  mD : loadVal .lwu M0 (ish + 16#64) = BitVec.ofNat 64 D
  mW : loadVal .lw M0 (ish + 12#64) = BitVec.ofNat 64 W
  mH : loadVal .lw M0 (ish + 8#64) = BitVec.ofNat 64 H
  mO : loadVal .lw M0 (prm + 28#64) = oo
  mMn : loadVal .lw M0 (prm + 40#64) = mn
  mMx : loadVal .lw M0 (prm + 44#64) = mx
  mBias : loadVal .ld M0 (B + 2288#64) = bias
  mOut : loadVal .ld M0 (B + 2304#64) = out
  -- alignment
  aB : aligned B 8
  aP : aligned prm 4
  aI : aligned ish 4
  aF : aligned fsh 4
  aM : aligned mlt 4
  aS : aligned shf 4
  aBias : aligned bias 4
  -- permissions
  wZ : P.canWrite B 2384
  rZ : P.canRead B 2384
  rP : P.canRead prm 48
  rI : P.canRead ish 24
  rF : P.canRead fsh 24
  -- the frame misses every argument structure
  sP : Sep prm 48 B 2384
  sI : Sep ish 24 B 2384
  sF : Sep fsh 24 B 2384
  -- the filter, read in place
  rFl : P.canRead flt (D * OD)
  sFl : ∀ i < D * OD, 2384 ≤ (flt + BitVec.ofNat 64 i - B).toNat

/-- Every loop head of the body: the frame, the registers the loops keep, and the stack slots the
prologue wrote, after `j` channel pairs. -/
structure Fr (B : Word) (R0 : Reg → Word) (Mo : Word → Byte) (mlt shf inp flt bias out oo mn mx : Word)
    (D OD H W j : Nat) (s : State) : Prop where
  live : s.exit = none
  sp : s.reg 2 = B
  s1 : s.reg 9 = mx
  s8 : s.reg 24 = bias
  s9 : s.reg 25 = oo
  s10 : s.reg 26 = BitVec.ofNat 64 D
  s11 : s.reg 27 = mn
  gp : s.reg 3 = R0 3
  tp : s.reg 4 = R0 4
  m16 : loadVal .ld s.mem (B + 16#64) = BitVec.ofNat 64 (W * H)
  m24 : loadVal .ld s.mem (B + 24#64) = BitVec.ofNat 64 D
  m32 : loadVal .ld s.mem (B + 32#64) = mlt
  m40 : loadVal .ld s.mem (B + 40#64) = shf
  m48 : loadVal .ld s.mem (B + 48#64) = inp
  m56 : loadVal .ld s.mem (B + 56#64) = BitVec.ofNat 64 (2 * D)
  m64 : loadVal .ld s.mem (B + 64#64) = BitVec.ofNat 64 (W * H)
  m80 : loadVal .ld s.mem (B + 80#64) = out + BitVec.ofNat 64 (2 * j + 1)
  m88 : loadVal .ld s.mem (B + 88#64) = BitVec.ofNat 64 (2 * j)
  m112 : loadVal .ld s.mem (B + 112#64) = BitVec.ofNat 64 (D / 8)
  m128 : loadVal .ld s.mem (B + 128#64) = BitVec.ofNat 64 OD
  ra : loadVal .ld s.mem (B + 2280#64) = R0 1
  r8 : loadVal .ld s.mem (B + 2272#64) = R0 8
  r9 : loadVal .ld s.mem (B + 2264#64) = R0 9
  r18 : loadVal .ld s.mem (B + 2256#64) = R0 18
  r19 : loadVal .ld s.mem (B + 2248#64) = R0 19
  r20 : loadVal .ld s.mem (B + 2240#64) = R0 20
  r21 : loadVal .ld s.mem (B + 2232#64) = R0 21
  r22 : loadVal .ld s.mem (B + 2224#64) = R0 22
  r23 : loadVal .ld s.mem (B + 2216#64) = R0 23
  r24 : loadVal .ld s.mem (B + 2208#64) = R0 24
  r25 : loadVal .ld s.mem (B + 2200#64) = R0 25
  r26 : loadVal .ld s.mem (B + 2192#64) = R0 26
  r27 : loadVal .ld s.mem (B + 2184#64) = R0 27
  keep : Keep B 2384 Mo s.mem

/-- The packed weights of pair `j`, entry `i`: `w0[i] + (w1[i] << 24)` as the loop forms it. -/
def packed (Mo : Word → Byte) (flt : Word) (D j i : Nat) : Word :=
  (loadVal .lb Mo (flt + BitVec.ofNat 64 (2 * j * D + i + D)) <<< 24) +
    loadVal .lb Mo (flt + BitVec.ofNat 64 (2 * j * D + i))

/-- The packing loop's head (instruction 68): pair `j`, `c` weights packed. -/
structure Pk (T B : Word) (R0 : Reg → Word) (Mo : Word → Byte)
    (mlt shf inp flt bias out oo mn mx : Word) (D OD H W j c : Nat) (s : State) : Prop where
  fr : Fr B R0 Mo mlt shf inp flt bias out oo mn mx D OD H W j s
  pc : s.pc = T + BitVec.ofNat 64 (4 * 68)
  a0 : s.reg 10 = B + BitVec.ofNat 64 (136 + 8 * c)
  a1 : s.reg 11 = BitVec.ofNat 64 (D - c)
  a2 : s.reg 12 = flt + BitVec.ofNat 64 (2 * j * D + c)
  a6 : s.reg 16 = flt + BitVec.ofNat 64 (2 * j * D)
  buf : ∀ i < c, loadVal .ld s.mem (B + BitVec.ofNat 64 (136 + 8 * i)) = packed Mo flt D j i

/-- After the packing loop of pair `j` (instruction 78): all `D` packed weights in the buffer. -/
structure PkDone (T B : Word) (R0 : Reg → Word) (Mo : Word → Byte)
    (mlt shf inp flt bias out oo mn mx : Word) (D OD H W j : Nat) (s : State) : Prop where
  fr : Fr B R0 Mo mlt shf inp flt bias out oo mn mx D OD H W j s
  pc : s.pc = T + BitVec.ofNat 64 (4 * 78)
  a6 : s.reg 16 = flt + BitVec.ofNat 64 (2 * j * D)
  buf : ∀ i < D, loadVal .ld s.mem (B + BitVec.ofNat 64 (136 + 8 * i)) = packed Mo flt D j i

set_option maxHeartbeats 4000000 in
/-- The prologue: from the entry to the packing loop of the first pair. -/
theorem prologue {c : Code} {P : Perm} {Dm : Dom} {T B : Word} {h1 l1 h2 l2} {M0 : Word → Byte}
    {prm mlt shf ish inp fsh flt bias out oo mn mx : Word} {D OD H W : Nat} {s : State}
    (hy : Hyp c P Dm T B h1 l1 h2 l2 M0 prm mlt shf ish inp fsh flt bias out oo mn mx D OD H W)
    (aT : aligned T 4)
    (pc : s.pc = T) (live : s.exit = none) (mem : s.mem = M0) (sp : s.reg 2 = B + 2288#64)
    (r10 : s.reg 10 = prm) (r11 : s.reg 11 = mlt) (r12 : s.reg 12 = shf) (r13 : s.reg 13 = ish)
    (r14 : s.reg 14 = inp) (r15 : s.reg 15 = fsh) (r16 : s.reg 16 = flt) :
    Reach c P Dm (Pk T B s.regs M0 mlt shf inp flt bias out oo mn mx D OD H W 0 0) s := by
  obtain ⟨hI, hD, ⟨hD8, hD256, hDm⟩, ⟨hO2, hO256, hOm⟩, ⟨hH1, hH128⟩, ⟨hW1, hW128⟩, mOD, mD, mW, mH,
    mO, mMn, mMx, mBias, mOut, aB, aP, aI, aF, aM, aS, aBias, wZ, rZ, rP, rI, rF, sP, sI, sF, rFl, sFl⟩ := hy
  have hI := hI.prefix
  have hD : Machine.Dom.sub ([(T, 4 * (instrs h1 l1 h2 l2).length)] : Dom) Dm := fun x hx =>
    hD x (by
      simp only [Machine.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq,
        List.length_append, length_instrs] at hx ⊢
      simp only [Person.Conv.FastPath.PairDot.instrs, List.length_cons, List.length_nil]; omega)
  rw [st_eta s]
  simp only [NoCompiler.ISA.RV64.State.reg, Fin.reduceEq, ite_false] at r10 r11 r12 r13 r14 r15 r16 sp
  rb 0
  rb 1
  rb 2
  rb 3
  rb 4
  rb 5
  rb 6
  rb 7
  rb 8
  rb 9
  rb 10
  rb 11
  rb 12
  rb 13
  rb 14
  rb 15
  rb 16
  rb 17
  rb 18
  rb 19
  rb 20
  rb 21
  rb 22
  rb 23
  rb 24
  rb 25
  rb 26
  rb 27
  rb 28
  rb 29
  rb 30
  rb 31
  rb 32
  rb 33
  rb 34
  rb 35
  rb 36
  rb 37
  rb 38
  rb 39
  rb 40
  rb 41
  rb 42
  rb 43
  rb 44
  rb 45
  rb 46
  rb 47
  rb 48
  rb 49
  rb 50
  rb 51
  rb 52
  rb 64
  rb 65
  rb 66
  rb 67
  have hWH : 1 ≤ W * H := Nat.mul_pos hW1 hH1
  have hWH' : W * H < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul hW128 hH128) (by decide)
  simp only [max1 (W * H) hWH hWH', shl1' D (by omega), div8' D (by omega)]
  refine .done ?_
  clear hI hD
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [St_reg, St_mem, St_pc, St_regs, St_exit, upd_same, upd_other,
      ne_eq, Fin.reduceEq, not_false_eq_true, NoCompiler.ISA.RV64.State.reg, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
      BitVec.add_zero, Nat.reduceMul, Nat.reduceAdd, ite_false, live, r16, Nat.not_lt_zero, Nat.zero_mul,
      BitVec.ofNat_eq_ofNat,
      false_imp_iff, implies_true, forall_const] <;>
    simp -failIfUnchanged (disch := sep_tac) only [loadVal_write, loadVal_ld_same] <;>
    simp -failIfUnchanged (disch := decide) only [loadVal_ld_same_nat] <;>
    simp -failIfUnchanged only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.reduceOfNat]
  -- what is outside the frame
  repeat (refine Keep.write ?_ (by decide) ?_; omega)
  exact Keep.refl _ _ _

theorem add_ofNat_congr {x : Word} {a b : Nat} (h : a = b) :
    x + BitVec.ofNat 64 a = x + BitVec.ofNat 64 b := by rw [h]

/-- The buffer after storing packed weight `k`. -/
theorem buf_step {m Mo : Word → Byte} {B flt : Word} {q D j k L : Nat} (hq : 2 * j * D = q)
    (hkeep : Keep B 2384 Mo m) (sFl : ∀ i < L, 2384 ≤ (flt + BitVec.ofNat 64 i - B).toNat)
    (hL : q + k + D + 1 ≤ L) (hk : k < 256)
    (buf : ∀ i < k, loadVal .ld m (B + BitVec.ofNat 64 (136 + 8 * i)) = packed Mo flt D j i) :
    ∀ i < k + 1, loadVal .ld (Machine.writeLE m (B + BitVec.ofNat 64 (136 + 8 * k))
      (BitVec.toNat (loadVal .lb m (flt + BitVec.ofNat 64 (q + k + D)) <<< 24 +
        loadVal .lb m (flt + BitVec.ofNat 64 (q + k)))) 8)
      (B + BitVec.ofNat 64 (136 + 8 * i)) = packed Mo flt D j i := by
  intro i hi
  by_cases hik : i < k
  · rw [loadVal_write (Sep.same (by simp only [LdOp.width]; omega) (by simp only [LdOp.width]; omega))]
    exact buf i hik
  · obtain rfl : i = k := by omega
    rw [loadVal_ld_same, packed, hq,
      loadVal_keep .lb (q + i + D) hkeep sFl (by simp only [LdOp.width]; omega),
      loadVal_keep .lb (q + i) hkeep sFl (by simp only [LdOp.width]; omega)]

set_option maxHeartbeats 4000000 in
/-- One iteration of the packing loop: weight `c` of pair `j` packed into the buffer. -/
theorem pack_step {c : Code} {P : Perm} {Dm : Dom} {T B : Word} {h1 l1 h2 l2} {M0 : Word → Byte}
    {prm mlt shf ish inp fsh flt bias out oo mn mx : Word} {D OD H W : Nat}
    {R0 : Reg → Word} {Mo : Word → Byte} {j k : Nat} {s : State}
    (hy : Hyp c P Dm T B h1 l1 h2 l2 M0 prm mlt shf ish inp fsh flt bias out oo mn mx D OD H W)
    (aT : aligned T 4)
    (hj : 2 * j * D + 2 * D ≤ D * OD) (hk : k < D)
    (h : Pk T B R0 Mo mlt shf inp flt bias out oo mn mx D OD H W j k s) :
    Reach c P Dm (fun t => (k + 1 < D ∧ Pk T B R0 Mo mlt shf inp flt bias out oo mn mx D OD H W j (k + 1) t) ∨
      (k + 1 = D ∧ PkDone T B R0 Mo mlt shf inp flt bias out oo mn mx D OD H W j t)) s := by
  obtain ⟨hI, hD, ⟨hD8, hD256, hDm⟩, -, -, -, -, -, -, -, -, -, -, -, -, aB, -, -, -, -, -, -, wZ, rZ,
    -, -, -, -, -, -, rFl, sFl⟩ := hy
  have hI := hI.prefix
  have hD : Machine.Dom.sub ([(T, 4 * (instrs h1 l1 h2 l2).length)] : Dom) Dm := fun x hx =>
    hD x (by
      simp only [Machine.Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq,
        List.length_append, length_instrs] at hx ⊢
      simp only [Person.Conv.FastPath.PairDot.instrs, List.length_cons, List.length_nil]; omega)
  obtain ⟨⟨live, sp, f1, f8, f9, s10, f11, gp, tp, m16, m24, m32, m40, m48, m56, m64, m80, m88, m112,
    m128, sra, s8r, s9r, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, hkeep⟩,
    pc, a0, a1, a2, a6, buf⟩ := h
  have hdec := Person.Conv.FastPath.PairDot.dec D k hk
  generalize hq : 2 * j * D = q at *
  rw [st_eta s]
  simp only [NoCompiler.ISA.RV64.State.reg, Fin.reduceEq, ite_false] at a0 a1 a2 a6 s10 sp f1 f8 f9 f11 gp tp
  rb 68
  rb 69
  rb 70
  rb 71
  rb 72
  rb 73
  rb 74
  rb 75
  rb 76
  by_cases hm : k + 1 < D
  · have hne : BitVec.ofNat 64 (D - (k + 1)) ≠ 0#64 := Person.Conv.FastPath.PairDot.ofNat_ne_zero _ (by omega) (by omega)
    rb 77
    simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, decide_true, decide_false, ite_true,
      bne_self_eq_false, Bool.false_eq_true, ite_false, NoCompiler.ISA.RV64.Reach.opt_some, true_and, false_and,
      false_or, BitVec.ofNat_eq_ofNat]
    refine .done ?_
    refine Or.inl ?_
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [St_reg, St_mem, St_pc, St_regs, St_exit, upd_same, upd_other,
        ne_eq, Fin.reduceEq, not_false_eq_true, NoCompiler.ISA.RV64.State.reg, Nat.add_zero, BitVec.add_zero,
        ite_false, *] <;>
      simp -failIfUnchanged (disch := sep_tac) only [loadVal_write] <;>
      simp -failIfUnchanged only [*]
    all_goals try exact add_ofNat_congr (by omega)
    all_goals try (intro i hi; exact buf_step hq hkeep sFl (by omega) (by omega) buf i (by omega))
    all_goals try exact Keep.write (by omega) (by decide) hkeep
  · have hne : D - (k + 1) = 0 := by omega
    rb 77
    simp only [bne_iff_ne, ne_eq, hne, not_false_eq_true, decide_true, decide_false, ite_true,
      bne_self_eq_false, Bool.false_eq_true, ite_false, NoCompiler.ISA.RV64.Reach.opt_some, true_and, false_and,
      false_or, BitVec.ofNat_eq_ofNat]
    refine .done ?_
    refine ⟨by omega, ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp only [St_reg, St_mem, St_pc, St_regs, St_exit, upd_same, upd_other,
        ne_eq, Fin.reduceEq, not_false_eq_true, NoCompiler.ISA.RV64.State.reg, Nat.add_zero, BitVec.add_zero,
        ite_false, *] <;>
      simp -failIfUnchanged (disch := sep_tac) only [loadVal_write] <;>
      simp -failIfUnchanged only [*]
    all_goals try exact add_ofNat_congr (by omega)
    all_goals try (intro i hi; exact buf_step hq hkeep sFl (by omega) (by omega) buf i (by omega))
    all_goals try exact Keep.write (by omega) (by decide) hkeep

/-- The packing loop of pair `j`: from its head with nothing packed to instruction 78 with the
whole buffer. -/
theorem pack_loop {c : Code} {P : Perm} {Dm : Dom} {T B : Word} {h1 l1 h2 l2} {M0 : Word → Byte}
    {prm mlt shf ish inp fsh flt bias out oo mn mx : Word} {D OD H W : Nat}
    {R0 : Reg → Word} {Mo : Word → Byte} {j : Nat} {s : State}
    (hy : Hyp c P Dm T B h1 l1 h2 l2 M0 prm mlt shf ish inp fsh flt bias out oo mn mx D OD H W)
    (aT : aligned T 4) (hj : 2 * j * D + 2 * D ≤ D * OD)
    (h : Pk T B R0 Mo mlt shf inp flt bias out oo mn mx D OD H W j 0 s) :
    Reach c P Dm (PkDone T B R0 Mo mlt shf inp flt bias out oo mn mx D OD H W j) s := by
  have hD0 : 0 < D := by have := hy.hD; omega
  refine Core.Reach.wf (measure (fun k => D - k)).wf
    (fun k t => k < D ∧ Pk T B R0 Mo mlt shf inp flt bias out oo mn mx D OD H W j k t) ?_ 0 s ⟨hD0, h⟩
  rintro k t ⟨hk, inv⟩
  refine Core.Reach.mono ?_ (pack_step hy aT hj hk inv)
  rintro t' (⟨hm, inv'⟩ | ⟨_, done⟩)
  · exact Or.inr ⟨k + 1, ⟨hm, inv'⟩, show D - (k + 1) < D - k by omega⟩
  · exact Or.inl done

/-- At the pair-dot entry the packed buffer produced by the packing loop gives
    the two rows of the accumulator. The input bytes are read in the call state. -/
theorem packed_call {c : Code} {P : Perm} {Dm : Dom} {T B input flt : Word}
    {h1 l1 h2 l2} {Mo : Word → Byte} {n j : Nat} {s : State}
    (code : HasI c T (instrs h1 l1 h2 l2 ++ Person.Conv.FastPath.PairDot.instrs))
    (dom : Machine.Dom.sub ([(T + 632#64, 4 * Person.Conv.FastPath.PairDot.instrs.length)] : Dom) Dm)
    (hn : 0 < n) (hn32 : n ≤ 32) (aT : aligned T 4) (aB : aligned B 8)
    (rdx : ∀ i, i < 8 * n → P.canRead (input + BitVec.ofNat 64 i) 1)
    (frame : P.canRead B 2384)
    (pc : s.pc = T + 632#64) (live : s.exit = none) (ra : aligned (s.reg 1) 4)
    (a0 : s.reg 10 = input) (a1 : s.reg 11 = B + 136#64) (a2 : s.reg 12 = BitVec.ofNat 64 n)
    (buf : ∀ i < 8 * n, loadVal .ld s.mem (B + BitVec.ofNat 64 (136 + 8 * i)) =
        packed Mo flt (8 * n) j i) :
    Reach c P Dm (fun t =>
      t.pc = s.reg 1 ∧ t.exit = none ∧ t.mem = s.mem ∧
      t.reg 10 = Person.Conv.FastPath.Compare.accR n
        (fun i => (Mo (flt + BitVec.ofNat 64 (2 * j * (8 * n) + i))).toInt)
        (fun i => (Mo (flt + BitVec.ofNat 64 (2 * j * (8 * n) + i + 8 * n))).toInt)
        (fun i => (s.mem (input + BitVec.ofNat 64 i)).toInt + 128) ∧
      ∀ r : Reg, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 →
        t.reg r = s.reg r) s := by
  have hc : HasI c (T + 632#64) Person.Conv.FastPath.PairDot.instrs := by
    simpa only [length_instrs] using code.append
  refine Person.Conv.FastPath.Folds.pair_dot_accR hn (by omega) rdx ?_ ?_ ?_ hc dom pc live a0 a1 a2 ra
    (fun _ _ => rfl) ?_
  · intro i hi _
    rw [add_ofNat]
    exact canRead_off frame (by omega)
  · intro i hi
    rw [add_ofNat]
    exact aligned_add (o := 136 + i) aB (by omega) (by decide)
  · rw [BitVec.add_assoc]
    exact aligned_add (o := 636) aT (by decide) (by decide)
  · intro i hi
    rw [add_ofNat, buf i hi, packed, Person.Conv.Arithmetic.Sum.lb_eq, Person.Conv.Arithmetic.Sum.lb_eq, BitVec.ofInt_add,
      BitVec.ofInt_mul, Person.Conv.FastPath.Folds.sext_ofInt64, Person.Conv.FastPath.Folds.sext_ofInt64,
      BitVec.shiftLeft_eq_mul_twoPow]
    rfl

set_option maxHeartbeats 800000 in
/-- The cell sets the three arguments, calls pair-dot and resumes at instruction 118. -/
theorem cell_dot {c : Code} {P : Perm} {Dm : Dom} {T B input flt : Word}
    {h1 l1 h2 l2} {Mo : Word → Byte} {n j : Nat} {s : State}
    (code : HasI c T (instrs h1 l1 h2 l2 ++ Person.Conv.FastPath.PairDot.instrs))
    (hD : Machine.Dom.sub ([(T, 4 * (instrs h1 l1 h2 l2).length)] : Dom) Dm)
    (dotDom : Machine.Dom.sub ([(T + 632#64, 4 * Person.Conv.FastPath.PairDot.instrs.length)] : Dom) Dm)
    (hn : 0 < n) (hn32 : n ≤ 32) (aT : aligned T 4) (aB : aligned B 8)
    (rdx : ∀ i, i < 8 * n → P.canRead (input + BitVec.ofNat 64 i) 1)
    (frame : P.canRead B 2384)
    (pc : s.pc = T + BitVec.ofNat 64 (4 * 113)) (live : s.exit = none)
    (sp : s.reg 2 = B) (pixel : s.reg 21 = input)
    (depth : loadVal .ld s.mem (B + 112#64) = BitVec.ofNat 64 n)
    (buf : ∀ i < 8 * n, loadVal .ld s.mem (B + BitVec.ofNat 64 (136 + 8 * i)) =
        packed Mo flt (8 * n) j i) :
    Reach c P Dm (fun t =>
      t.pc = T + 472#64 ∧ t.exit = none ∧ t.mem = s.mem ∧
      t.reg 10 = Person.Conv.FastPath.Compare.accR n
        (fun i => (Mo (flt + BitVec.ofNat 64 (2 * j * (8 * n) + i))).toInt)
        (fun i => (Mo (flt + BitVec.ofNat 64 (2 * j * (8 * n) + i + 8 * n))).toInt)
        (fun i => (s.mem (input + BitVec.ofNat 64 i)).toInt + 128) ∧
      ∀ r : Reg, r ≠ 1 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 →
        t.reg r = s.reg r) s := by
  have hI := code.prefix
  have readDepth : P.canRead (B + 112#64) 8 := canRead_off frame (by decide)
  have depthAligned : aligned (B + 112#64) 8 := aligned_add (o := 112) aB (by decide) (by decide)
  have callAligned : aligned (T + 632#64) 4 := aligned_add (o := 632) aT (by decide) (by decide)
  have callTarget : T + 632#64 &&& 0xfffffffffffffffe#64 = T + 632#64 :=
    and_not_one callAligned
  have returnAligned : aligned (T + 472#64) 4 := aligned_add (o := 472) aT (by decide) (by decide)
  rw [st_eta s]
  simp only [NoCompiler.ISA.RV64.State.reg, Fin.reduceEq, ite_false] at sp pixel
  rb 113
  rb 114
  rb 115
  rb 116
  rb 117
  let called := St s
    (upd (upd (upd (upd s.regs 11 (B + 136#64)) 10 input) 12 (BitVec.ofNat 64 n)) 1 (T + 472#64))
    (T + 632#64) s.mem
  have hcall := packed_call (s := called) code dotDom hn hn32 aT aB rdx frame
    rfl live returnAligned rfl rfl rfl buf
  refine Core.Reach.mono ?_ hcall
  rintro t ⟨ret, tlive, tmem, sum, regs⟩
  refine ⟨ret, tlive, tmem, sum, ?_⟩
  intro r h1 h10 h11 h12 h13 h14 h15
  rw [regs r h10 h11 h12 h13 h14 h15]
  simp only [called, NoCompiler.ISA.RV64.State.reg, St_regs, upd, h1, h10, h11, h12, if_false]

end Person.Conv.FastPath.Body
