import NoCompiler.Typed.Semantics.Capability
import NoCompiler.Typed.Semantics.Signature
import NoCompiler.ISA.RV64.Typed.Sem
import NoCompiler.Typed.Checker.State
open NoCompiler.ISA.RV64

open NoCompiler.Logic
open NoCompiler.Typed NoCompiler.ISA.RV64.Typed

/-
The type checker, part 1: substitution, state types, subtyping, edges, the shared helpers of
the rules (the rules themselves are in Check.lean and ArithExt.lean).

The type checker for safe functions, run on the decoded code image.

A function is checked against a record of state types, one per instruction (the proof's
D8; the Rust checker exports it, docs/implementation/typed.md). The record is a hint: every rule
is re-checked here, locally, instruction by instruction and edge by edge (T1), against
the instructions `Code.instr` decodes from the image — never against assembly text.

* Entry (T0): the type built from the signature must be a subtype of the record's type at
  the entry.
* Each instruction: its rule gives the type after it, with
  fresh variables above every variable of the type before; for each edge the result must
  be a subtype of the record at the target, under an instantiation θ of the target's new
  variables (D7).
* Loops: a backward edge must go to a declared head and come from inside its interval;
  intervals nest; the head's measure is nonnegative and decreases on each backward edge
  (T2). θ never rebinds the variables of a measure of a loop that contains both ends of an
  edge (other than the loop's own backward edge), and never the protected variables (the
  parameters and the entry values of the preserved registers).
* Return: preserved registers as on entry, `out` registers and exit constraint, borrowed
  capabilities back with their exit fields.

Entailments `Ψ ⊢ ψ` go to `Query.decide` (sound by `Query.decide_sound`).

Not yet: calls, frames, syscalls, tokens, `take`/`give` (functions using them are
rejected), `partial`.
-/
namespace NoCompiler.ISA.RV64.Typed
open NoCompiler.Typed NoCompiler.ISA.RV64.Typed

/-- What the checker needs about one function. -/
structure Fn where
  sig : Sig
  /-- Entry address and number of instructions. -/
  entry : Word
  size : Nat
  /-- The variable standing for the entry value of each preserved register (ra, sp, gp,
      tp, s0–s11): index 0 is `ra`, then `preservedRegs` order. -/
  regVar : List (Reg × Var)
  loops : List Loop := []
  /-- The record: the type before each instruction, by index. -/
  types : List (Nat × STy)
  /-- Fresh variables are allocated from here up. -/
  fresh : Nat
  frame : Option Frame := none
  /-- The order τ of the points (word indices) from the export; not used by
      the checker yet. -/
  tau : List Nat := []
  /-- Instantiations per edge `(source or none for the entry, target, θ)`, e.g. the record's
      (untrusted: `edgeOk` checks whatever θ it gets); else `STy.instantiate` finds one. -/
  hints : List (Option Nat × Nat × List (Var × IExpr)) := []
  /-- Bit counts `k` for which an `xor` result also gets `2^k ∣ x ⇔ 2^k ∣ a − b` (the
      xor-then-mask idiom). A hint from the record; sound for any list (U). -/
  xorBits : List Nat := []
  /-- Bit counts `k` at which an `or` is tried as a sum of operands with disjoint bits
      (`disjLow`). A hint from the record; sound for any list. -/
  orAddBits : List Nat := []
  /-- Certificates for the entry edge's entailments (`initTy`'s `CertMode`). -/
  entryCerts : CertMode := .search
  /-- The functions it calls: entry address and signature (each must meet it; `check_sound`'s
      hypotheses). -/
  callees : List (Word × Sig) := []
  deriving Repr

/-- The instructions whose only effect is a register write, and the register. -/
def writesReg : Instr → Option Reg
  | .lui rd _ | .auipc rd _ | .iop _ rd _ _ | .addiw rd _ _ | .shift _ rd _ _
  | .shiftw _ rd _ _ | .rop _ rd _ _ | .rwop _ rd _ _ | .uop _ rd _ => some rd
  | _ => none

/-- The registers the return check compares with their entry values. -/
def keptRegs : List Reg := 1 :: preservedRegs

namespace Fn
variable (f : Fn)

def pcOf (k : Nat) : Word := f.entry + BitVec.ofNat 64 (4 * k)
def tyAt (k : Nat) : Option STy := f.types.lookup k
def loopAt (k : Nat) : Option Loop := f.loops.find? (·.head == k)

/-- Parameters and entry values: never rebound. -/
def protectedVars : List Var := f.sig.params ++ f.regVar.map (·.2)

/-- The position of point `k` in the recorded order τ (the address itself when the
    record has no order). `structOk` requires τ empty or a permutation of the points. -/
def pos (k : Nat) : Nat := if f.tau = [] then k else f.tau.idxOf k

def inside (L : Loop) (k : Nat) : Bool := f.pos L.head ≤ f.pos k && f.pos k ≤ f.pos L.last

/-- The identity of the entry capability of `borrow` clause `i`: the record's at the entry, if
    it lists one with that origin (a hint; `structOk` requires them distinct). -/
def entryId (i : Nat) : Nat :=
  match f.tyAt 0 with
  | some S => ((S.caps.find? (·.origin == some i)).map (·.id)).getD i
  | none => i

/-- For each `in` binding `(r, e)` of a register with an entry variable `x` (`regVar`), the fact
    `x ≡ e (mod 2^64)`. Empty unless the signature types a kept register (`in sp: int(σ)`). -/
def inKept : List Constr :=
  f.sig.inRegs.filterMap fun p => (f.regVar.lookup p.1).map fun x => Constr.eqMod (.var x) p.2

/-- The type at the entry, from the signature (T0). -/
def initTy : STy where
  regs := f.sig.inRegs ++ f.regVar.map (fun p => (p.1, .var p.2)) ++
    -- every register's entry value, as a variable from `fresh` up
    (List.finRange 32).map (fun r => (r, .var (f.fresh + r.val)))
  facts := f.sig.pre ::
    (match f.regVar.lookup 2 with
     | some x => [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ 64)), .dvd 16 (.var x),
                  .le (.lit f.sig.stack) (.var x)]
     | none => []) ++
    -- an `in` binding of a kept register (`in sp: int(σ)`): its entry variable is the value
    f.inKept
  -- borrowed and taken capabilities; the origin is the index in `Sig.entryCaps`
  caps := (f.sig.entryCaps.zipIdx.map fun (c, i) =>
    ({ id := f.entryId i, cap := c, origin := some i } : HCap))
  certs := f.entryCerts

/-! ### Edges -/


/-- Check the edge from instruction `k` (or the entry, `k = none`) to `k'`, the type after
    the instruction being `S`. -/
def edgeOk (k : Option Nat) (S S' : STy) (k' : Nat) (θ : Subst) : Bool :=
  let back := match k with | some k => decide (f.pos k' ≤ f.pos k) | none => false
  decide (k' < f.size) &&
  -- θ never binds a protected variable, nor a measure variable of a loop containing both
  -- ends of the edge (other than at the loop's own backward edge)
  θ.all (fun p => !f.protectedVars.contains p.1 &&
    f.loops.all fun K =>
      (match k with
       | some k => !(f.inside K k && f.inside K k' && !(back && K.head == k'))
       | none => true) || !K.meas.vars.contains p.1) &&
  S.sub θ S' &&
  (if back then
    match f.loopAt k', k with
    | some L, some k => decide (f.pos k ≤ f.pos L.last) &&
        -- the measure, unless the function is `partial`
        (f.sig.isPartial || (S.ent (.le (.lit 0) L.meas) && S.ent (.lt (L.meas.subst θ) L.meas)))
    | _, _ => false
   else true)

/-- Check the edge from instruction `k` (or the entry, `k = none`) to `k'`, the type after
    the instruction being `S`; the instantiation is found heuristically. -/
def edgeCore (k : Option Nat) (S : STy) (k' : Nat) : Bool :=
  match f.tyAt k' with
  -- no type at the target: only an edge no run takes (the facts are contradictory, e.g. a
  -- branch direction the record found infeasible)
  | none => decide (k' < f.size) && S.ent .ff
  | some S' =>
    let back := match k with | some k => decide (f.pos k' ≤ f.pos k) | none => false
    let sv := S.vars
    -- new: the loop's variables at a backward edge, the target's variables the source does
    -- not have, and the target's bare register variables whose register changed
    let changed := S'.regs.filterMap fun (r, e') =>
      match e'.asVar with
      | some y => if S.reg r == some e' then none else some y
      | none => none
    -- a variable `edgeOk` forbids binding is left alone: a register whose expression only
    -- differs syntactically (an unnormalised `sub`) still matches by entailment
    let bindable (x : Var) : Bool := !f.protectedVars.contains x &&
      f.loops.all fun K =>
        (match k with
         | some k => !(f.inside K k && f.inside K k' && !(back && K.head == k'))
         | none => true) || !K.meas.vars.contains x
    let nv := (if back then ((f.loopAt k').map (·.vars)).getD [] else []) ++
      (S'.vars.filter (fun x => !sv.contains x)).eraseDups ++ (changed.filter bindable).eraseDups
    f.edgeOk k S S' k' (match f.hints.find? (fun h => h.1 == k && h.2.1 == k') with
      | some h => h.2.2
      | none => S.instantiate S' nv)

/-- An edge: by the target's type, or one no run takes (contradictory facts, e.g. a branch
    direction the record found infeasible into a point other edges reach). -/
def edge (k : Option Nat) (S : STy) (k' : Nat) : Bool :=
  f.edgeCore k S k' || (decide (k' < f.size) && S.ent .ff)

theorem edge_cases {k : Option Nat} {S : STy} {k' : Nat} (h : f.edge k S k' = true) :
    (decide (k' < f.size) && S.ent .ff) = true ∨ f.edgeCore k S k' = true := by
  simp only [edge, Bool.or_eq_true] at h
  exact h.symm

/-! ### The rules -/

/-- Fresh variables for the instruction at a point of type `S`. -/
def freshAt (S : STy) : Var := max f.fresh (S.maxVar + 1)

/-- The unsigned representative of `e` (D's `u(e)`): `e` itself when Ψ puts it in
    `[0, 2^64)`, else a fresh variable `x` with `0 ≤ x < 2^64` and `x ≡ e`. -/
def urep (S : STy) (x : Var) (e : IExpr) : IExpr × List Constr :=
  if S.ent (.and (.le (.lit 0) e) (.lt e (.lit (2 ^ 64)))) then (e, [])
  else (.var x, [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ 64)), Constr.eqMod e (.var x)])

def srep (S : STy) (x : Var) (e : IExpr) : IExpr × List Constr :=
  if S.ent (.and (.le (.lit (-2 ^ 63)) e) (.lt e (.lit (2 ^ 63)))) then (e, [])
  else (.var x, [.le (.lit (-2 ^ 63)) (.var x), .lt (.var x) (.lit (2 ^ 63)), Constr.eqMod e (.var x)])

/-- The default for any register write: a fresh `x`, `0 ≤ x < 2^64`. -/
def anyWord (S : STy) (rd : Reg) (x : Var) : STy :=
  (S.setReg rd (some (.var x))).addFacts [.le (.lit 0) (.var x), .lt (.var x) (.lit (2 ^ 64))]

/-- `rd` is the sign-extended low 32 bits of `e`: `e` itself when Ψ puts it in the signed
    32-bit range, else `x ≡ e (mod 2^32)`, `−2^31 ≤ x < 2^31`. -/
def word32 (S : STy) (rd : Reg) (x : Var) (e : IExpr) : STy :=
  if S.entNS (.and (.le (.lit (-2 ^ 31)) e) (.lt e (.lit (2 ^ 31)))) false then S.setReg rd (some e)
  else (S.setReg rd (some (.var x))).addFacts
    [.dvd (2 ^ 32) (e.sub (.var x)), .le (.lit (-2 ^ 31)) (.var x), .lt (.var x) (.lit (2 ^ 31))]

end Fn

end NoCompiler.ISA.RV64.Typed
