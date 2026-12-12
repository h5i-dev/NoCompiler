import NoCompiler.Typed.Checker.State

open NoCompiler.Logic

/-! The ISA-independent parts of the call rule: the constant an entry constraint pins a parameter to
(`Fn.pinned`), the held capabilities a callee's clauses are lent from (`Fn.lends`, `Fn.lendsApart`),
the token conditions (`Fn.tokHeldOk`), and the cases of a register call (`Fn.regCallCases`). They do
not read a function record; the ISA checkers (RV64, AArch64) call them as `Typed.Fn.*`. -/

namespace NoCompiler.Typed
namespace Fn

/-- A constant the entry constraint fixes `y` to (a conjunct `y = c`), e.g. a static data
    symbol's linked address. -/
def pinned (y : Var) : Constr → Option Int
  | .eq a b =>
    -- `±y + c₁ = c₂`, either side
    let solve (e : IExpr) (c : Int) : Option Int :=
      if e.terms == [(1, y)] then some (c - e.const)
      else if e.terms == [(-1, y)] then some (e.const - c) else none
    if b.terms.isEmpty then solve a b.const
    else if a.terms.isEmpty then solve b a.const
    else none
  | .and p q => (pinned y p).orElse fun _ => pinned y q
  | _ => none

/-- The held capability a `borrow` clause is lent from: a byte capability, `rw` for a `rw`
    clause, whose range contains the clause's range of nonnegative length. -/
def lendFrom (S : STy) (b : BytesCap) : Option HCap :=
  S.caps.find? fun c =>
    S.ent c.cap.guard &&
    match c.cap.kind with
    | .bytes h => (b.mode == .ro || h.mode == .rw) &&
        S.ent (.and (.le h.base b.base) (.and (.le (b.base.add b.len) (h.base.add h.len))
          (.le (.lit 0) b.len))) &&
        -- a `heap` clause takes a whole allocation unit
        (!b.heap || (h.heap && S.ent (.and (.eq h.base b.base) (.eq h.len b.len))))
    | .token _ => false

/-- The clause's fields (its offsets, types in the callee's parameters) are fields of the held
    capability at the same address with an equal type, inside the lent length. -/
def fieldsLent (S : STy) (θ : Subst) (b : BytesCap) (c : HCap) : Bool :=
  b.fields.all fun fl =>
    S.ent (.le (.lit ((fl.off : Int) + fl.width)) b.len) &&
    match c.cap.kind with
    | .bytes h => h.fields.any fun fh =>
        fh.byte == fl.byte && !fh.w4 && !fl.w4 &&
        S.ent (.eq (h.base.add (.lit (fh.off : Int))) (b.base.add (.lit (fl.off : Int)))) &&
        -- a byte field is an exact integer
        (if fl.byte then S.ent (.eq fh.ty (fl.ty.subst θ)) else S.entEqMod fh.ty (fl.ty.subst θ))
    | .token _ => false

/-- The held token a token clause is lent from: one of the same name, without a guard. -/
def lendTok (S : STy) (t : String) : Option HCap :=
  S.caps.find? fun c => c.cap.kind == .token t && c.cap.guard == .tt

/-- What stands for a token clause in `lends`: an empty `rw` range (the token is lent
    exclusively; its footprint is the held token's). -/
def tokSlot : BytesCap := { base := .lit 0, len := .lit 0, mode := .rw }

/-- The token names among a signature's clauses. -/
def _root_.NoCompiler.Typed.Sig.tokNames (g : Sig) : List String :=
  g.entryCaps.filterMap fun c => match c.kind with | .token t => some t | .bytes _ => none

/-- The token names among a signature's `give` clauses. -/
def _root_.NoCompiler.Typed.Sig.giveToks (g : Sig) : List String :=
  g.give.filterMap fun c => match c.kind with | .token t => some t | .bytes _ => none

/-- The tokens at a call: each name lent is held by exactly one capability (its footprint
    changes with the call), and a name given back is held by none but a lent one. -/
def tokHeldOk (S : STy) (g : Sig) : Bool :=
  (g.tokNames.all fun t => (S.caps.filter fun c => c.cap.kind == .token t).length == 1) &&
  (g.giveToks.all fun t => g.tokNames.contains t || (S.caps.filter fun c => c.cap.kind == .token t).isEmpty)

/-- The callee's `borrow` and `take` clauses (instantiated) and the held capabilities they
    are lent from. -/
def lends (S : STy) (g : Sig) (θ : Subst) : Option (List (BytesCap × HCap)) :=
  g.entryCaps.mapM fun c =>
    match c.kind with
    | .bytes x =>
      let x' : BytesCap := { x with base := x.base.subst θ, len := x.len.subst θ }
      (lendFrom S x').bind fun c => if fieldsLent S θ x' c then some (x', c) else none
    | .token t => (lendTok S t).map fun c => (tokSlot, c)

/-- Two clauses lent from the same capability do not overlap if either is `rw`. -/
def lendsApart (S : STy) (ls : List (BytesCap × HCap)) : Bool :=
  ls.zipIdx.all fun (p, i) => ls.zipIdx.all fun (q, j) =>
    i == j || p.2.id != q.2.id || (p.1.mode == .ro && q.1.mode == .ro) ||
    S.ent (.or (.le (p.1.base.add p.1.len) q.1.base) (.le (q.1.base.add q.1.len) p.1.base))

def regCallCases (e : IExpr) (xs : List Word) : Constr :=
  xs.foldr (fun base rest => .or (Constr.eqMod e (.lit base.toNat)) rest) (.le (.lit 1) (.lit 0))

end Fn
end NoCompiler.Typed
