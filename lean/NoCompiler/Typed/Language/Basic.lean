import NoCompiler.Machine.Word64
import NoCompiler.Typed.Language.ExitPolicy
import NoCompiler.Logic.Integer.Constraint

/-
The type language of typed RISC-V assembly, v0.

* Index variables range over the mathematical integers; a valuation gives each one a
  value (variables are numbers).
* Index expressions are linear: `c0 + c1·x1 + …`.
* Constraints are quantifier-free Presburger formulas: `≤`, `=`, `c ∣ e` under `∧ ∨ ¬`.
* A value type is `int(e)`: the 64-bit word is `e` modulo 2^64.
* Capabilities: `e ↦ bytes[n] ro|rw [heap] {k: int(e'), …}`, opaque tokens, and a
  guard `ψ ⇒ c`.
* A signature: universal parameters, entry registers, `borrow`, `take`, entry
  constraint, existential results, exit registers, `give`, exit constraint, stack bytes.

This file is syntax and evaluation only; the meaning of a signature is in
NoCompiler/Typed/Sem.lean. Both are part of what one reads to trust a result
(docs/trust.md).
-/
open NoCompiler.Logic

namespace NoCompiler.Typed

/-- `w : int(e)`: the word is `e` modulo 2^64 (the proof's D1). -/
def HasInt (ι : Val) (w : Word) (e : IExpr) : Prop :=
  (w.toNat : Int) % 2 ^ 64 = e.eval ι % 2 ^ 64

inductive Mode | ro | rw
  deriving DecidableEq, Repr

/-- A field: the 8-byte word `off` bytes from the capability's start is `int(ty)`; with
    `byte`, the byte there is exactly `ty`, an integer in `[0, 2^8)` (`u8(ty)`); with `w4` (and not
    `byte`), the aligned 4-byte word there is the signed 32-bit integer `ty` (`i32(ty)`). -/
structure Field where
  off : Nat
  ty : IExpr
  byte : Bool := false
  w4 : Bool := false
  deriving DecidableEq, Repr

/-- The bytes a field covers. -/
def Field.width (f : Field) : Nat := if f.byte then 1 else if f.w4 then 4 else 8

structure BytesCap where
  base : IExpr
  len : IExpr
  mode : Mode
  heap : Bool := false
  fields : List Field := []
  deriving DecidableEq, Repr

inductive CapKind
  | bytes (b : BytesCap)
  /-- An opaque token, by name (`Heap`). Its meaning is a `TokDef` (Sem.lean). -/
  | token (name : String)
  deriving DecidableEq, Repr

/-- A capability, usable when its guard holds (`p ≠ 0 ⇒ p ↦ bytes[n] rw heap`). -/
structure Cap where
  guard : Constr := .tt
  kind : CapKind
  deriving DecidableEq, Repr

/-- A `borrow` clause: the capability lent, and the fields it comes back with. -/
structure Borrow where
  cap : Cap
  outFields : List Field
  deriving DecidableEq, Repr

structure Sig where
  /-- `[…]`: universal on entry. -/
  params : List Var
  inRegs : List (Reg × IExpr)
  borrow : List Borrow := []
  take : List Cap := []
  pre : Constr := .tt
  /-- Variables new in `out`: existential on exit. -/
  outVars : List Var := []
  outRegs : List (Reg × IExpr) := []
  give : List Cap := []
  post : Constr := .tt
  /-- `stack`: bytes below the entry `sp` the function may use. -/
  stack : Nat := 0
  /-- `partial`: termination is not promised; the meaning is `MeetsP`. -/
  isPartial : Bool := false
  /-- `exits`: a run may end the process (`exit`) instead of returning (`ExitPolicy.mayExit`).
      Default: every run that stops has returned. -/
  exits : ExitPolicy := .returns
  deriving DecidableEq, Repr

/-- A callee that never returns: no exit state meets `false`, so a run that calls it
    ends inside it (by `exit`) and a call needs no edge to its return point. -/
def Sig.noReturn (σ : Sig) : Bool := σ.post == .ff

end NoCompiler.Typed
