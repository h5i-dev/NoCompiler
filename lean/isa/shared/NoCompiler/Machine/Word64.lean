import NoCompiler.Machine.Memory.Basic

/-
The 64-bit word vocabulary shared by the RV64 model and the relational checker's terms
(`Rel.Symbolic.Term`): words, bytes, a 32-entry register index, the operation enums and their
meanings, little-endian reads, and the 64-bit address notions shared by every 64-bit ISA's
code: regions, permissions, code regions (`Dom`) and the code image of 32-bit words (`Code`;
its RV64 decoding `Code.instr` stays in `ISA/RV64/Step.lean`).

Part of the trusted base of an RV64 result: these are the RV64 model's own definitions (moved
here unchanged from `isa/rv64/.../Isa.lean`, `Machine.lean` and `ISA/RV64/{Step,Adequacy}.lean`,
names unchanged), so their
meaning follows the RISC-V unprivileged specification (version 20240411) for RV64I, M, Zba and
Zbb, as there. Nothing here is RV64 *syntax* or *state*: the instruction type, its decoder, the
machine state and the step stay in `isa/rv64`. Other ISAs' relational checkers use these
operations as a term vocabulary and prove their lowering onto them; for them this file is a
definition of terms, not part of what their theorems say about their machine.
-/
namespace NoCompiler

abbrev Word := BitVec 64
abbrev Byte := BitVec 8

/-- An integer register index, x0 to x31. -/
abbrev Reg := Fin 32

inductive BrOp | beq | bne | blt | bge | bltu | bgeu
  deriving DecidableEq, Repr

inductive LdOp | lb | lh | lw | ld | lbu | lhu | lwu
  deriving DecidableEq, Repr

inductive StOp | sb | sh | sw | sd
  deriving DecidableEq, Repr

/-- Register-immediate operations with a 12-bit immediate. -/
inductive IOp | addi | slti | sltiu | xori | ori | andi
  deriving DecidableEq, Repr

/-- Shifts and rotates by a 6-bit immediate (RV64), plus Zba `slli.uw`. -/
inductive ShOp | slli | srli | srai | rori | slliuw
  deriving DecidableEq, Repr

/-- 32-bit shifts and rotates by a 5-bit immediate. -/
inductive ShWOp | slliw | srliw | sraiw | roriw
  deriving DecidableEq, Repr

/-- Register-register operations on 64 bits: base, M, Zba and Zbb. -/
inductive ROp
  | add | sub | sll | slt | sltu | xor | srl | sra | or | and
  | mul | mulh | mulhsu | mulhu | div | divu | rem | remu
  | sh1add | sh2add | sh3add
  | andn | orn | xnor | max | maxu | min | minu | rol | ror
  deriving DecidableEq, Repr

/-- Register-register operations on the low 32 bits, sign-extended result
    (except the Zba `.uw` forms, which zero-extend their first operand). -/
inductive RWOp
  | addw | subw | sllw | srlw | sraw
  | mulw | divw | divuw | remw | remuw
  | adduw | sh1adduw | sh2adduw | sh3adduw
  | rolw | rorw
  deriving DecidableEq, Repr

/-- One-operand Zbb operations. -/
inductive UOp
  | clz | ctz | cpop | clzw | ctzw | cpopw
  | sextb | sexth | zexth | rev8 | orcb
  deriving DecidableEq, Repr

/-! ## Memory, little-endian -/

/- `readLE m a n` (the `n` bytes from `a` as a natural number, least significant byte first)
    and `writeLE m a v n` (store the low `n` bytes of `v` at `a`) are the shared definitions
    of `isa/shared/NoCompiler/Shared/Mem.lean`, at width 64. -/
export Machine (readLE writeLE)

def read8 (m : Word → Byte) (a : Word) : Word := BitVec.ofNat 64 (readLE m a 1)
def read16 (m : Word → Byte) (a : Word) : Word := BitVec.ofNat 64 (readLE m a 2)
def read32 (m : Word → Byte) (a : Word) : Word := BitVec.ofNat 64 (readLE m a 4)
def read64 (m : Word → Byte) (a : Word) : Word := BitVec.ofNat 64 (readLE m a 8)

/-- `len` bytes from `a`, as a list. -/
def readBytes (m : Word → Byte) (a : Word) : Nat → List Byte
  | 0 => []
  | n + 1 => m a :: readBytes m (a + 1) n

/-- Store a list of bytes at `a`. -/
def writeBytes (m : Word → Byte) (a : Word) : List Byte → (Word → Byte)
  | [] => m
  | b :: bs =>
    let m' := writeBytes m (a + 1) bs
    fun x => if x = a then b else m' x

/-! ## Arithmetic helpers -/

/-- Sign-extend the low 32 bits. -/
def sext32 (x : Word) : Word := (x.setWidth 32).signExtend 64
def zext32 (x : Word) : Word := (x.setWidth 32).setWidth 64

def mulhSS (x y : Word) : Word := ((x.signExtend 128 * y.signExtend 128) >>> 64).setWidth 64
def mulhSU (x y : Word) : Word := ((x.signExtend 128 * y.setWidth 128) >>> 64).setWidth 64
def mulhUU (x y : Word) : Word := ((x.setWidth 128 * y.setWidth 128) >>> 64).setWidth 64

/-- RISC-V division: by zero gives all ones; `MIN / -1` gives `MIN`. -/
def rvDiv {n : Nat} (x y : BitVec n) : BitVec n := if y = 0 then BitVec.allOnes n else x.sdiv y
def rvDivu {n : Nat} (x y : BitVec n) : BitVec n := if y = 0 then BitVec.allOnes n else x / y
/-- RISC-V remainder: by zero gives the dividend; `MIN % -1` gives 0. -/
def rvRem {n : Nat} (x y : BitVec n) : BitVec n := if y = 0 then x else x.srem y
def rvRemu {n : Nat} (x y : BitVec n) : BitVec n := if y = 0 then x else x % y

/-- Apply a 32-bit operation to the low halves and sign-extend. -/
def w32 (f : BitVec 32 → BitVec 32 → BitVec 32) (x y : Word) : Word :=
  (f (x.setWidth 32) (y.setWidth 32)).signExtend 64

def bool64 (b : Bool) : Word := if b then 1 else 0

def orcb (x : Word) : Word :=
  BitVec.ofNat 64 <| (List.range 8).foldl
    (fun acc i => if (x >>> (8 * i)).setWidth 8 = 0 then acc else acc + 0xff * 256 ^ i) 0

def rev8 (x : Word) : Word :=
  BitVec.ofNat 64 <| (List.range 8).foldl
    (fun acc i => acc + ((x >>> (8 * i)).setWidth 8).toNat * 256 ^ (7 - i)) 0

def evalR : ROp → Word → Word → Word
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .sll, x, y => x <<< (y.toNat % 64)
  | .slt, x, y => bool64 (x.slt y)
  | .sltu, x, y => bool64 (x.ult y)
  | .xor, x, y => x ^^^ y
  | .srl, x, y => x >>> (y.toNat % 64)
  | .sra, x, y => x.sshiftRight (y.toNat % 64)
  | .or, x, y => x ||| y
  | .and, x, y => x &&& y
  | .mul, x, y => x * y
  | .mulh, x, y => mulhSS x y
  | .mulhsu, x, y => mulhSU x y
  | .mulhu, x, y => mulhUU x y
  | .div, x, y => rvDiv x y
  | .divu, x, y => rvDivu x y
  | .rem, x, y => rvRem x y
  | .remu, x, y => rvRemu x y
  | .sh1add, x, y => (x <<< 1) + y
  | .sh2add, x, y => (x <<< 2) + y
  | .sh3add, x, y => (x <<< 3) + y
  | .andn, x, y => x &&& ~~~y
  | .orn, x, y => x ||| ~~~y
  | .xnor, x, y => ~~~(x ^^^ y)
  | .max, x, y => if x.slt y then y else x
  | .maxu, x, y => if x.ult y then y else x
  | .min, x, y => if x.slt y then x else y
  | .minu, x, y => if x.ult y then x else y
  | .rol, x, y => x.rotateLeft (y.toNat % 64)
  | .ror, x, y => x.rotateRight (y.toNat % 64)

def evalRW : RWOp → Word → Word → Word
  | .addw, x, y => w32 (· + ·) x y
  | .subw, x, y => w32 (· - ·) x y
  | .sllw, x, y => w32 (fun a b => a <<< (b.toNat % 32)) x y
  | .srlw, x, y => w32 (fun a b => a >>> (b.toNat % 32)) x y
  | .sraw, x, y => w32 (fun a b => a.sshiftRight (b.toNat % 32)) x y
  | .mulw, x, y => w32 (· * ·) x y
  | .divw, x, y => w32 rvDiv x y
  | .divuw, x, y => w32 rvDivu x y
  | .remw, x, y => w32 rvRem x y
  | .remuw, x, y => w32 rvRemu x y
  | .adduw, x, y => zext32 x + y
  | .sh1adduw, x, y => (zext32 x <<< 1) + y
  | .sh2adduw, x, y => (zext32 x <<< 2) + y
  | .sh3adduw, x, y => (zext32 x <<< 3) + y
  | .rolw, x, y => w32 (fun a b => a.rotateLeft (b.toNat % 32)) x y
  | .rorw, x, y => w32 (fun a b => a.rotateRight (b.toNat % 32)) x y

def evalU : UOp → Word → Word
  | .clz, x => x.clz
  | .ctz, x => x.ctz
  | .cpop, x => x.cpop
  | .clzw, x => ((x.setWidth 32).clz).setWidth 64
  | .ctzw, x => ((x.setWidth 32).ctz).setWidth 64
  | .cpopw, x => ((x.setWidth 32).cpop).setWidth 64
  | .sextb, x => (x.setWidth 8).signExtend 64
  | .sexth, x => (x.setWidth 16).signExtend 64
  | .zexth, x => (x.setWidth 16).setWidth 64
  | .rev8, x => rev8 x
  | .orcb, x => orcb x

def evalI : IOp → Word → Word → Word
  | .addi, x, i => x + i
  | .slti, x, i => bool64 (x.slt i)
  | .sltiu, x, i => bool64 (x.ult i)
  | .xori, x, i => x ^^^ i
  | .ori, x, i => x ||| i
  | .andi, x, i => x &&& i

def evalSh : ShOp → Word → Nat → Word
  | .slli, x, n => x <<< n
  | .srli, x, n => x >>> n
  | .srai, x, n => x.sshiftRight n
  | .rori, x, n => x.rotateRight n
  | .slliuw, x, n => zext32 x <<< n

def evalShW : ShWOp → Word → Nat → Word
  | .slliw, x, n => ((x.setWidth 32) <<< n).signExtend 64
  | .srliw, x, n => ((x.setWidth 32) >>> n).signExtend 64
  | .sraiw, x, n => ((x.setWidth 32).sshiftRight n).signExtend 64
  | .roriw, x, n => ((x.setWidth 32).rotateRight n).signExtend 64

def evalBr : BrOp → Word → Word → Bool
  | .beq, x, y => x == y
  | .bne, x, y => x != y
  | .blt, x, y => x.slt y
  | .bge, x, y => !(x.slt y)
  | .bltu, x, y => x.ult y
  | .bgeu, x, y => !(x.ult y)

def LdOp.width : LdOp → Nat
  | .lb | .lbu => 1 | .lh | .lhu => 2 | .lw | .lwu => 4 | .ld => 8

def StOp.width : StOp → Nat
  | .sb => 1 | .sh => 2 | .sw => 4 | .sd => 8

/-- The loaded value, extended to 64 bits as the opcode says. -/
def loadVal (op : LdOp) (m : Word → Byte) (a : Word) : Word :=
  match op with
  | .lb => (BitVec.ofNat 8 (readLE m a 1)).signExtend 64
  | .lh => (BitVec.ofNat 16 (readLE m a 2)).signExtend 64
  | .lw => (BitVec.ofNat 32 (readLE m a 4)).signExtend 64
  | .ld => read64 m a
  | .lbu => read8 m a
  | .lhu => read16 m a
  | .lwu => read32 m a

def aligned (a : Word) (n : Nat) : Prop := a.toNat % n = 0

instance (a : Word) (n : Nat) : Decidable (aligned a n) := inferInstanceAs (Decidable (_ = _))

/-! ## Regions, permissions, code regions and the code image (64-bit addresses) -/

/-- Regions and permissions are the shared 64-bit ones (`isa/shared/NoCompiler/Shared/Mem.lean`). -/
abbrev Region := Machine.Region 64
abbrev Perm := Machine.Perm 64

/-- Everything; what the hardware allows a user process, as far as nocompiler models it. -/
abbrev Perm.top : Perm := Machine.Perm.top 64

/-- A code region, as a list of (start, length in bytes) ranges (`Machine.Dom`). Decidable,
    so `D pc` for a concrete pc is settled by `decide`. -/
abbrev Dom := Machine.Dom 64

/-- The `.text` of a binary: 32-bit words from `base`. -/
structure Code where
  base : Word
  words : Array (BitVec 32)

namespace Code
def fetch (c : Code) (pc : Word) : Option (BitVec 32) :=
  let off := (pc - c.base).toNat
  if off % 4 = 0 then c.words[off / 4]? else none

/-- `x` is one of the code bytes. -/
def mem (c : Code) (x : Word) : Prop := (x - c.base).toNat < 4 * c.words.size

/-- Memory holds the image: what the loader establishes before the first
    instruction runs. -/
def Loaded (c : Code) (m : Word → Byte) : Prop :=
  ∀ pc w, c.fetch pc = some w → (read32 m pc).setWidth 32 = w
theorem fetch_mem {c : Code} {pc : Word} {w : BitVec 32} (h : c.fetch pc = some w) :
    ∀ k, k < 4 → c.mem (pc + BitVec.ofNat 64 k) := by
  intro k hk
  unfold Code.fetch at h
  dsimp only at h
  split at h
  · rename_i hal
    have hlt : (pc - c.base).toNat / 4 < c.words.size := by
      refine Classical.byContradiction fun hn => ?_
      rw [Array.getElem?_eq_none (by omega)] at h; cases h
    unfold Code.mem
    have e : pc + BitVec.ofNat 64 k - c.base = (pc - c.base) + BitVec.ofNat 64 k := by bv_omega
    rw [e, BitVec.toNat_add]
    have : (BitVec.ofNat 64 k).toNat = k := by simp; omega
    rw [this]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  · cases h
end Code

def fetchMem (m : Word → Byte) (pc : Word) : BitVec 32 := (read32 m pc).setWidth 32

/-- Writable memory and code do not overlap. -/
def Protected (c : Code) (P : Perm) : Prop := ∀ x, P.writable x → ¬ c.mem x

/-! ## Lemmas (checked, not trusted): shared memory lemmas under their 64-bit names -/

export Machine (mod_pow_succ_256 readLE_writeLE_same writeLE_other readLE_congr add_ofNat_add add_ofNat_sub)

theorem read64_writeLE_same (m : Word → Byte) (a : Word) (v : Word) :
    read64 (writeLE m a v.toNat 8) a = v := by
  unfold read64
  rw [readLE_writeLE_same m a v.toNat (by omega)]
  apply BitVec.eq_of_toNat_eq
  have h64 : (256 : Nat) ^ 8 = 2 ^ 64 := rfl
  rw [BitVec.toNat_ofNat, h64, Nat.mod_mod, Nat.mod_eq_of_lt v.isLt]


theorem sub_succ_toNat (x a : Word) (h : x ≠ a) : (x - (a + 1)).toNat = (x - a).toNat - 1 := by
  have : x - a ≠ 0 := by intro h'; exact h (by bv_omega)
  have h0 : (x - a).toNat ≠ 0 := fun h' => this (BitVec.eq_of_toNat_eq (by simpa using h'))
  have : x - (a + 1) = (x - a) - 1 := by bv_omega
  rw [this]; bv_omega

theorem writeBytes_other (m : Word → Byte) (a : Word) (bs : List Byte) (x : Word)
    (h : bs.length ≤ (x - a).toNat) : writeBytes m a bs x = m x := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have hxa : x ≠ a := by intro e; subst e; simp at h
    simp only [writeBytes, hxa, ite_false]
    exact ih _ (by rw [sub_succ_toNat x a hxa]; simp only [List.length_cons] at h; omega)

theorem LdOp.width_pos (op : LdOp) : 0 < op.width := by cases op <;> decide
theorem StOp.width_pos (op : StOp) : 0 < op.width := by cases op <;> decide

end NoCompiler
