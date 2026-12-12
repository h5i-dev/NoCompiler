import NoCompiler.Machine.Memory.Basic

/-!
Layer 1 of `docs/implementation/soundness.md`: the shared micro-operation language and the
per-ISA lowering obligation.

An ISA lowers each instruction to a list of `MOp w R X`, run on `MState w R A` by the exact,
deterministic `MOp.run`, which also returns the access trace. `IsaLowering` is the whole ISA
obligation: an injective view of the ISA state, and for every lowered instruction

1. `lower_exact`: the ISA step *is* the lowered run (success and failure, both directions);
2. `lower_access`: the ISA permission judgement for a nonfaulting run accounts for the trace
   and the environment permission at any handoff;
3. `lower_sys`: a trap reached by the run hands exactly the ISA's state to the environment.

The checkers' transfer functions are proved against `MOp.run` once; the consequences of
1–3 that they need (`IsaLowering.exec_of_run_ok`, `exec_none_iff`, `safe_iff`) are proved here
once. This file states what instructions do, never why a checker is right.
-/
namespace NoCompiler.Machine
/-! ### Expressions -/

inductive BinOp
  | add | sub | mul | udiv | sdiv | and | or | xor | shl | lshr | ashr
  deriving DecidableEq, Repr

def BinOp.eval {w : Nat} : BinOp → BitVec w → BitVec w → BitVec w
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .udiv, a, b => a / b
  | .sdiv, a, b => a.sdiv b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< b.toNat
  | .lshr, a, b => a >>> b.toNat
  | .ashr, a, b => a.sshiftRight b.toNat

/-- The flags. `q` is ARMv7E-M's sticky saturation flag (false elsewhere). -/
structure Flags where
  n : Bool := false
  z : Bool := false
  c : Bool := false
  v : Bool := false
  q : Bool := false
  deriving DecidableEq, Repr

inductive FlagBit | n | z | c | v | q
  deriving DecidableEq, Repr

def Flags.get (f : Flags) : FlagBit → Bool
  | .n => f.n | .z => f.z | .c => f.c | .v => f.v | .q => f.q

/-- Pure bit-vector expressions over registers, pc and flags. -/
inductive VExp (w : Nat) (R : Type) where
  | lit (v : BitVec w)
  | reg (r : R)
  | pc
  | bin (op : BinOp) (a b : VExp w R)
  | not (a : VExp w R)
  /-- Interpret the low `bits` as an unsigned value in the machine width. -/
  | zext (bits : Nat) (a : VExp w R)
  /-- Interpret the low `bits` as a signed value in the machine width. -/
  | sext (bits : Nat) (a : VExp w R)
  /-- `1` if the flag is set, else `0` (carry-in, `cset`). -/
  | flag (f : FlagBit)
  deriving DecidableEq

/-- Conditions. -/
inductive CExp (w : Nat) (R : Type) where
  | tt
  | eq (a b : VExp w R)
  | ult (a b : VExp w R)
  | slt (a b : VExp w R)
  | flag (f : FlagBit)
  | not (c : CExp w R)
  | and (c d : CExp w R)
  | or (c d : CExp w R)
  deriving DecidableEq

/-- How an instruction sets the flags. -/
inductive FlagExp (w : Nat) (R : Type) where
  /-- NZCV of `AddWithCarry a b cin` (`NoCompiler.ISA.Arm.awc`); `q` unchanged. -/
  | awc (a b : VExp w R) (cin : CExp w R)
  /-- AddWithCarry at the operand width, retaining the existing Q flag. -/
  | awcN (bits : Nat) (a b : VExp w R) (cin : CExp w R)
  /-- N, Z of the value; C from the condition; V, Q unchanged (logical ops, shifts). -/
  | nzc (v : VExp w R) (c : CExp w R)
  /-- Explicit flags (`msr`, `ccmp` defaults). -/
  | set (n z c v : CExp w R)

/-- One memory access. Little-endian for every ISA (`Machine.readLE`/`writeLE`). -/
structure Access where
  bytes : Nat
  /-- The alignment the ISA requires; a misaligned access faults. `1`: none. -/
  align : Nat := 1
  /-- Sign-extend a load to the register width. -/
  signed : Bool := false
  deriving DecidableEq, Repr

inductive MOp (w : Nat) (R X : Type) where
  | setReg (d : R) (e : VExp w R)
  | load (d : R) (acc : Access) (a : VExp w R)
  | store (acc : Access) (a : VExp w R) (v : VExp w R)
  | setFlags (f : FlagExp w R)
  | setPc (t : VExp w R)
  | branch (c : CExp w R) (t : VExp w R)
  /-- The ISA faults unless `c` (e.g. SP alignment after C2). -/
  | guard (c : CExp w R)
  /-- `ds := (I.opSem x) (values of srcs, flags, aux)`, the ISA's own concrete function. -/
  | opaque (x : X) (ds : List R) (srcs : List R)
  /-- Hand the state to the ISA's environment. -/
  | sys
  /-- `c ? t : e`, e.g. IT-block conditional execution (the condition computed by an `opaque`
      into a temporary register). -/
  | ite (c : CExp w R) (t e : List (MOp w R X))

/-! ### States and the run -/

structure MState (w : Nat) (R A : Type) where
  reg : R → BitVec w
  mem : BitVec w → Byte
  flags : Flags
  pc : BitVec w
  /-- ISA-local state (ITSTATE, exit status, the environment's trace) so `view` is injective. -/
  aux : A

inductive Out (w : Nat) (R A : Type) where
  | ok (s : MState w R A)
  | fault
  /-- Stopped at `sys`, in this state. -/
  | trap (s : MState w R A)

def Out.toOption {w : Nat} {R A : Type} : Out w R A → Option (MState w R A)
  | .ok s => some s
  | .fault => none
  | .trap _ => none

/-- The state to pass to the environment when execution reaches a system operation. -/
def Out.handoff {w : Nat} {R A : Type} : Out w R A → Option (MState w R A)
  | .trap s => some s
  | .ok _ | .fault => none

/-- An attempted access of the run: `n` bytes read or written from `a`. -/
inductive Ev (w : Nat)
  | rd (a : BitVec w) (n : Nat)
  | wr (a : BitVec w) (n : Nat)
  deriving DecidableEq, Repr

def Ev.allowedBy {w : Nat} (P : Perm w) : Ev w → Prop
  | .rd a n => P.canRead a n
  | .wr a n => P.canWrite a n

theorem Ev.allowedBy_mono {P Q : Perm w} (h : P.le Q) {e : Ev w}
    (he : e.allowedBy P) : e.allowedBy Q := by
  cases e with
  | rd => exact Perm.canRead_mono h he
  | wr => exact Perm.canWrite_mono h he

/-- ISA-local opaque operations and physical memory effects. -/
structure OpSem (w : Nat) (R X A : Type) where
  opSem : X → List (BitVec w) → Flags → A → List (BitVec w) × Flags × A
  /-- Physical permission at the evaluated address. Pass `true` for a store. -/
  accessOk : A → Bool → BitVec w → Nat → Bool := fun _ _ _ _ => true
  /-- Update memory metadata only after a successful store. Addresses wrap at width `w`. -/
  storeAux : A → BitVec w → Nat → A := fun aux _ _ => aux

end NoCompiler.Machine