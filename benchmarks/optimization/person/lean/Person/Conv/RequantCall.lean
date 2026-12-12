import Person.Conv.Run
open NoCompiler.ISA.RV64

/-! # What a call of the requantization at `0x8dbf4` does

`RqCall c P D rq`: from the entry `0x8dbf4` with a 4-aligned return address, the code returns
there with `rq a0 a1 a2` in `a0`, memory and every register outside the caller-saved ones as on
entry. The ConvPerChannel proofs (`Person.Conv.FastPath.Equiv`) take it as a hypothesis, and each image
proves it for its own code at `0x8dbf4` (GCC's in person-orig, `requant_fast` in the optimized
image).
-/

namespace Person.Conv.RequantCall
open NoCompiler

/-- The registers a callee may change (RISC-V calling convention): `t0..t6`, `a0..a7`. -/
def callerSaved (r : Reg) : Prop :=
  r = 5 ∨ r = 6 ∨ r = 7 ∨ (10 ≤ r.val ∧ r.val ≤ 17) ∨ 28 ≤ r.val

instance (r : Reg) : Decidable (callerSaved r) := by unfold callerSaved; infer_instance

/-- The requantization's contract, in continuation form. -/
def RqCall (c : Code) (P : Perm) (D : Dom) (rq : Word → Word → Word → Word) : Prop :=
  ∀ (Q : State → Prop) (s : State), s.pc = 0x8dbf4#64 → s.exit = none →
    aligned (s.reg 1) 4 →
    (∀ t : State, t.pc = s.reg 1 → t.exit = none → t.mem = s.mem →
      t.reg 10 = rq (s.reg 10) (s.reg 11) (s.reg 12) →
      (∀ r : Reg, ¬ callerSaved r → t.reg r = s.reg r) → Reach c P D Q t) →
    Reach c P D Q s

end Person.Conv.RequantCall
