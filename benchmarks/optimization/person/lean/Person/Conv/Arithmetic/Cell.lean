import NoCompiler.ISA.RV64.Rel.Checker.Soundness

/-! # ConvPerChannel: the value of one output cell

The internal bridge of the ConvPerChannel proof (`Person.Conv.FastPath.Equiv`): under the guard both the
original's loop nest and the patch's fast path store, at `addr c p oc`, the byte `val rq c M p oc`.
The exported theorem compares the original with the patch; this definition is only where the two
proofs meet.

`rq` is what a call of the requantization at `0x8dbf4` returns for `a0, a1, a2`. Both sides call
the same code there with the same arguments, so the cell needs no description of it.

The original (`reference/integer_ops/conv.h`, int8 `ConvPerChannel`) under the guard: a 1×1 filter,
stride 1, no padding, one batch, `input_offset = 128`. `P` pixels, `D` input channels, `OD` output
channels. All arithmetic is 32-bit, as in the original's `int32_t acc`.
-/

namespace Person.Conv.Arithmetic.Cell
open NoCompiler

/-- The dimensions, pointers and parameters the function reads at entry. -/
structure Cfg where
  P : Nat
  D : Nat
  OD : Nat
  inp : Word
  flt : Word
  bias : Option Word
  mult : Word
  shift : Word
  out : Word
  outOff : BitVec 32
  actMin : BitVec 32
  actMax : BitVec 32

/-- A signed byte, sign-extended. -/
def s8 (M : Word → Byte) (a : Word) : BitVec 32 := (M a).signExtend 32

/-- A 32-bit word. -/
def w32 (M : Word → Byte) (a : Word) : BitVec 32 := BitVec.ofNat 32 (readLE M a 4)

/-- `Σ_{i<n} w[i]·(x[i] + 128)` for the filter row at `f` and the input pixel at `x`. -/
def dot (M : Word → Byte) (x f : Word) : Nat → BitVec 32
  | 0 => 0
  | n + 1 => dot M x f n + s8 M (f + BitVec.ofNat 64 n) * (s8 M (x + BitVec.ofNat 64 n) + 128)

/-- The accumulator of cell `(p, oc)`, bias included. -/
def acc (c : Cfg) (M : Word → Byte) (p oc : Nat) : BitVec 32 :=
  dot M (c.inp + BitVec.ofNat 64 (p * c.D)) (c.flt + BitVec.ofNat 64 (oc * c.D)) c.D +
    match c.bias with
    | none => 0
    | some b => w32 M (b + BitVec.ofNat 64 (4 * oc))

/-- The byte stored for cell `(p, oc)`: requantized, offset, clamped (`max` then `min`). -/
def val (rq : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32) (c : Cfg) (M : Word → Byte) (p oc : Nat) :
    Byte :=
  let a := rq (acc c M p oc) (w32 M (c.mult + BitVec.ofNat 64 (4 * oc)))
    (w32 M (c.shift + BitVec.ofNat 64 (4 * oc))) + c.outOff
  let a := if a.slt c.actMin then c.actMin else a
  let a := if c.actMax.slt a then c.actMax else a
  a.setWidth 8

/-- The address of cell `(p, oc)`. -/
def addr (c : Cfg) (p oc : Nat) : Word := c.out + BitVec.ofNat 64 (p * c.OD + oc)

end Person.Conv.Arithmetic.Cell
