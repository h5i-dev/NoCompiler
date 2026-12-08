import Person.ConvPairDot
import Person.ConvCall
import Person.ConvCell

/-! # `nc_conv_body`, run on its own

The patch's fast path (conv/conv_fast.s), followed in the image by `nc_pair_dot`. Proved for any
placement `T`; the two requantization calls (`auipc`/`jalr` at 102 and 131) keep their immediates
as parameters, since they depend on where the patch is placed.
-/

namespace Person.ConvBody
open NoCompiler Person.ConvRun Person.ConvCall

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
  evalSh, evalShW, w32, sext32, LdOp.width, StOp.width, aligned_one, ite_true, Reach.opt_some,
  St_setReg, St_setReg0, St_setPc, St_setMem, St_pc, St_mem, St_exit, St_reg, upd_same,
  upd_other, State.reg_zero, ne_eq,
  Fin.reduceEq, not_false_eq_true, BitVec.reduceSignExtend, BitVec.reduceSetWidth,
  BitVec.reduceShiftLeft, BitVec.reduceAdd, BitVec.reduceOfNat, upd_upd, add_ofNat, add_lit, add_lit0,
  Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.add_zero, BitVec.add_zero])

/-- Two ranges miss: off one base, or parts of ranges known (by a hypothesis) to miss. -/
macro "sep_tac" : tactic => `(tactic| (
  simp only [LdOp.width]
  first
  | (apply Sep.same <;> omega) | (apply Sep.same_l <;> omega) | (apply Sep.same_r <;> omega)
  | (apply Sep.sub (by assumption) <;> omega) | (apply Sep.sub_l (by assumption) <;> omega)
  | (apply Sep.sub_r (by assumption) <;> omega) | (apply Sep.sub_0 (by assumption) <;> omega)
  | (apply Sep.sub (Sep.symm (by assumption)) <;> omega)
  | (apply Sep.sub_l (Sep.symm (by assumption)) <;> omega)
  | (apply Sep.sub_r (Sep.symm (by assumption)) <;> omega)
  | (apply Sep.sub_0 (Sep.symm (by assumption)) <;> omega)))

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
      | (apply canWrite_sub (by assumption); omega)
      | (apply canRead_sub (by assumption); omega)
      | (apply canWrite_sub0 (by assumption); omega)
      | (apply canRead_sub0 (by assumption); omega))
  simp only [instrs, List.getElem_cons_succ, List.getElem_cons_zero]
  bsimp
  try simp -failIfUnchanged only [*, add_ofNat, add_lit, add_lit0]
  try simp (disch := sep_tac) only [loadVal_write]
  try simp -failIfUnchanged only [*]
  try simp (disch := first | assumption | decide | omega) only [aligned_add, ite_true,
    Reach.opt_some]))

example {c : Code} {T B prm mlt shf ish inp fsh flt : Word} {h1 l1 h2 l2} {P : Perm} {D : Dom}
    {Q : State → Prop} {s : State} {M0 : Word → Byte}
    (hI : HasI c T (instrs h1 l1 h2 l2))
    (hD : Shared.Dom.sub ([(T, 4 * (instrs h1 l1 h2 l2).length)] : Dom) D)
    (pc : s.pc = T) (live : s.exit = none) (mem : s.mem = M0)
    (wrF : P.canWrite B 2400) (rdF : P.canRead B 2400)
    (rdFS : P.canRead fsh 24) (rdIS : P.canRead ish 24) (rdPS : P.canRead prm 48)
    (alB : aligned B 8) (alF : aligned fsh 4) (alI : aligned ish 4) (alP : aligned prm 4)
    (sF : Sep fsh 24 B 2400) (sI : Sep ish 24 B 2400) (sP : Sep prm 48 B 2400)
    (sp : s.reg 2 = B + 2288#64) (r10 : s.reg 10 = prm) (r11 : s.reg 11 = mlt)
    (r12 : s.reg 12 = shf) (r13 : s.reg 13 = ish) (r14 : s.reg 14 = inp) (r15 : s.reg 15 = fsh)
    (r16 : s.reg 16 = flt) : Reach c P D Q s := by
  rw [st_eta s]
  simp only [State.reg, Fin.reduceEq, ite_false, reduceIte] at r10 r11 r12 r13 r14 r15 r16 sp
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
  trace_state
  sorry

end Person.ConvBody
