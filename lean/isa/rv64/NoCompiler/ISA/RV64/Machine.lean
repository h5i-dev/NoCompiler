import NoCompiler.ISA.RV64.Isa
import NoCompiler.Machine.Memory.Basic

/-
Machine state and the deterministic part of the semantics: what one
instruction other than ECALL does to the registers, the program counter and
memory. ECALL is given meaning by the environment model (NoCompiler/Env.lean).

Part of the trusted base, together with NoCompiler/Isa.lean and NoCompiler/Env.lean. The
semantics follow the RISC-V unprivileged specification (version 20240411) for
RV64I, M, Zba and Zbb, restricted to user mode. Two choices narrow it
(docs/README.md):

* A misaligned load or store has no successor. The hardware may trap or may
  perform it slowly; the profile excludes it, so a proof has to show every
  access is naturally aligned.
* A jump or taken branch to an address that is not a multiple of 4 has no
  successor (instruction-address-misaligned, since C is not enabled).
-/
namespace NoCompiler.ISA.RV64

/-- An observable interaction with the environment, in program order. -/
inductive Event
  | write (fd : Word) (bytes : List Byte)
  | read (fd : Word) (bytes : List Byte)
  | exit (code : Word)
  deriving DecidableEq, Repr

structure State where
  regs : Reg → Word
  pc : Word
  mem : Word → Byte
  /-- Events so far, oldest first. -/
  trace : List Event
  /-- `some c` once the process has called exit with status `c`. -/
  exit : Option Word

namespace State

/-- Register read; x0 always reads as zero. -/
def reg (s : State) (r : Reg) : Word := if r = 0 then 0 else s.regs r

def upd {α : Type} (f : Reg → α) (r : Reg) (v : α) : Reg → α :=
  fun x => if x = r then v else f x

/-- Register write; writes to x0 are discarded. -/
def setReg (s : State) (r : Reg) (v : Word) : State :=
  if r = 0 then s else { s with regs := upd s.regs r v }

def setPc (s : State) (p : Word) : State := { s with pc := p }
def setMem (s : State) (m : Word → Byte) : State := { s with mem := m }
def emit (s : State) (e : Event) : State := { s with trace := s.trace ++ [e] }
def halt (s : State) (code : Word) : State := { s with exit := some code }

end State

/-! The memory reads (`read8` … `read64`, `loadVal`), the arithmetic helpers and the operation
    meanings (`evalR` … `evalBr`) are in `isa/shared/NoCompiler/Machine/Word64.lean`. -/

/-- The effective address of a load or store. -/
def ea (s : State) (rs1 : Reg) (off : BitVec 12) : Word := s.reg rs1 + off.signExtend 64

/-- Continue at `t`, which must be 4-byte aligned. -/
def jumpTo (s : State) (t : Word) : Option State :=
  if aligned t 4 then some (s.setPc t) else none

/-- One step of every instruction except ECALL, which returns `none` here. -/
def exec (i : Instr) (s : State) : Option State :=
  let next := s.pc + 4
  match i with
  | .lui rd imm => some ((s.setReg rd ((imm.setWidth 32 <<< 12).signExtend 64)).setPc next)
  | .auipc rd imm =>
    some ((s.setReg rd (s.pc + (imm.setWidth 32 <<< 12).signExtend 64)).setPc next)
  | .jal rd off => jumpTo (s.setReg rd next) (s.pc + off.signExtend 64)
  | .jalr rd rs1 off =>
    -- The target is computed from rs1 before rd is written (rd may equal rs1).
    let t := (s.reg rs1 + off.signExtend 64) &&& ~~~1
    jumpTo (s.setReg rd next) t
  | .branch op rs1 rs2 off =>
    if evalBr op (s.reg rs1) (s.reg rs2) then jumpTo s (s.pc + off.signExtend 64)
    else some (s.setPc next)
  | .load op rd rs1 off =>
    let a := ea s rs1 off
    if aligned a op.width then some ((s.setReg rd (loadVal op s.mem a)).setPc next)
    else none
  | .store op rs1 rs2 off =>
    let a := ea s rs1 off
    if aligned a op.width then
      some ((s.setMem (writeLE s.mem a (s.reg rs2).toNat op.width)).setPc next)
    else none
  | .iop op rd rs1 imm => some ((s.setReg rd (evalI op (s.reg rs1) (imm.signExtend 64))).setPc next)
  | .addiw rd rs1 imm =>
    some ((s.setReg rd (sext32 (s.reg rs1 + imm.signExtend 64))).setPc next)
  | .shift op rd rs1 sh => some ((s.setReg rd (evalSh op (s.reg rs1) sh.toNat)).setPc next)
  | .shiftw op rd rs1 sh => some ((s.setReg rd (evalShW op (s.reg rs1) sh.toNat)).setPc next)
  | .rop op rd rs1 rs2 => some ((s.setReg rd (evalR op (s.reg rs1) (s.reg rs2))).setPc next)
  | .rwop op rd rs1 rs2 => some ((s.setReg rd (evalRW op (s.reg rs1) (s.reg rs2))).setPc next)
  | .uop op rd rs1 => some ((s.setReg rd (evalU op (s.reg rs1))).setPc next)
  | .ecall => none
  -- A trap: the process dies (SIGILL). No step, as every fault.
  | .unimp => none

-- Rewritten by its equation lemmas only (simp [exec]), never unfolded by
-- unification; see NoCompiler/Step.lean at `NoCompiler.ISA.RV64.Reach.opt`.
attribute [irreducible] exec

end NoCompiler.ISA.RV64

