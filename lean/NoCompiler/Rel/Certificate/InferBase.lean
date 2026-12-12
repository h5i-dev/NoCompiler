import NoCompiler.Rel.Checker.Smt
import NoCompiler.Rel.Checker.Gen.Check
import NoCompiler.Typed.Checker.State
import NoCompiler.Rel.Checker.SigHyps

/-! ISA-independent pieces of certificate inference (untrusted: they only propose, the checker
decides): loop-cut choices, symbolic samples, affine solving modulo 2^64, refutation tables
(shrinking, subsumption, ordering by use, proving an entry), and printing terms as Lean. Used by
the RV64, AArch64 and Armv7EM inference. -/

namespace NoCompiler.Rel

instance : Inhabited Cut := ⟨{ pcL := 0, pcR := 0 }⟩

/-- Choices of one cut point per loop pair, the loop heads first. -/
def cutChoices (cs : List (List Word × List Word)) : List (List (Word × Word)) :=
  let per := cs.map fun (a, b) =>
    let ps := a.flatMap fun x => b.map fun y => (x, y)
    let idx := fun (p : Word × Word) => a.idxOf p.1 + b.idxOf p.2
    (ps.toArray.qsort (fun p q => idx p < idx q)).toList
  (per.foldr (fun opts acc => (opts.flatMap fun o => acc.map (o :: ·)).take 32) [[]])

structure Sample where
  cut : Nat
  L : Side
  R : Side
  P : Path

def cutIdx (X : Cert) (σL σR : Side) : Option Nat :=
  match σL.pc, σR.pc with
  | some pL, some pR => X.cuts.findIdx? fun C => C.pcL == pL && C.pcR == pR
  | _, _ => none

/-- Express `target k` as `D + Σ c_q · basis_q k` for every sample `k`, with a fixed linear
    form `D` (a term over the entry values): the coefficients and `D`. -/
def affine (basis : List (List LinW)) (target : List LinW) : Option (List Word × LinW) := do
  let atoms : List Tm := ((target ++ basis.flatten).flatMap fun l => l.ts.map (·.2)).eraseDups
  let slots : List (Option Tm) := none :: atoms.map some
  let nb := basis.length
  let n := nb + slots.length
  let rows := (List.range target.length).flatMap fun k =>
    slots.zipIdx.map fun (a, j) =>
      let cs := basis.map fun b => coeffOf (b.getD k ⟨0, []⟩) a
      let ds := (List.range slots.length).map fun j' => if j' = j then (1 : Word) else 0
      (cs ++ ds ++ [coeffOf (target.getD k ⟨0, []⟩) a]).toArray
  let x ← solveMod n rows
  let D : LinW := (atoms.zipIdx.foldl (fun acc (t, j) => acc.add ((LinW.atom t).smul (x.getD (nb + 1 + j) 0)))
    (.lit (x.getD nb 0)))
  pure (x.toList.take nb, D)

def lvar (r : Nat) : Nat := 32 + r
def rvar (r : Nat) : Nat := 64 + r

def combo (vs : List Nat) (cs : List Word) (D : LinW) : Tm :=
  ((vs.zip cs).foldl (fun acc (v, c) => acc.add ((LinW.atom (.var v)).smul c)) D).toTm

/-- A refuted list of literals made minimal: each literal dropped when the rest is still refuted
    (the kernel then checks a smaller query; `refutesT` takes an entry for any of its supersets). -/
def shrinkRef (L : List (Tm × Bool)) : List (Tm × Bool) := Id.run do
  let mut K := L
  for q in L.reverse do
    let K' := K.erase q
    if refutesSMT K' then K := K'
  return K

/-- The refuted literal lists without the ones another refutes (a table entry is used for any
    query whose literals include its own, `refutesV`): the smallest first, each kept only if no
    kept one is among its literals. Untrusted, like the table. -/
def subsumeRefs (ls : List (List (Tm × Bool))) : List (List (Tm × Bool)) :=
  let sorted := (ls.toArray.qsort (fun a b => a.length < b.length)).toList
  let kept := sorted.foldl (fun kept L => if kept.any (fun K => K.all (L.contains ·)) then kept
    else kept ++ [L]) []
  -- each entry's rarest literals first: an entry is matched by `e.1.all (L.contains ·)`, so
  -- one that does not apply fails at its first literal instead of after comparing the
  -- literals every entry shares (the entry facts, large terms)
  let count := fun (q : Tm × Bool) => (kept.filter (·.contains q)).length
  kept.map fun L => (L.toArray.qsort (fun a b => count a < count b)).toList

/-- How often each entry is the first one `refutesV` matches when `run` checks with it
    (recorded through a side effect: untrusted, used only to order the table). -/
@[noinline] unsafe def countUse (tbl : RefTable) (r : IO.Ref (Array Nat)) (L : List (Tm × Bool)) :
    Bool := unsafeBaseIO do
  match tbl.findIdx? (fun e => e.1.all (L.contains ·)) with
  | some i => r.modify (·.modify i (· + 1)); pure true
  | none => pure false

unsafe def tableUseImpl (tbl : RefTable) (run : (List (Tm × Bool) → Bool) → Bool) :
    Bool × Array Nat := unsafeBaseIO do
  let r ← IO.mkRef (Array.replicate tbl.length 0)
  let ok := run (countUse tbl r)
  -- branch on `ok` so that the check runs before the counts are read
  if ok then
    let a ← r.get
    pure (true, a)
  else
    let a ← r.get
    pure (false, a)

@[implemented_by tableUseImpl]
opaque tableUse (tbl : RefTable) (run : (List (Tm × Bool) → Bool) → Bool) : Bool × Array Nat

/-- The table with the entries the check uses, most used first: in the kernel, each lookup
    (`refutesV`) compares the query with the entries in order, so a lookup that fails pays for
    every entry and one that succeeds for the entries before its match. Kept only if the check
    still passes with it. Untrusted, like the table. -/
def orderByUse (tbl : RefTable) (run : (List (Tm × Bool) → Bool) → Bool) : RefTable :=
  let (ok, use) := tableUse tbl run
  if !ok then tbl else
  let used := (tbl.zipIdx.filter fun (_, i) => use.getD i 0 > 0).toArray
  let sorted := (used.qsort (fun a b => use.getD a.2 0 > use.getD b.2 0)).toList.map (·.1)
  if run (refutesV sorted) then sorted else tbl

/-- A table entry refuting `L`: certificates for the linear query, else for the extended one
    (the entry marked `xMark`), each cut down to the steps its contradiction uses (`pruneCerts`):
    the kernel replays a step in time linear in the steps before it. -/
def proveRef (L : List (Tm × Bool)) : Option (List (Tm × Bool) × List Logic.Cert) :=
  let q := refuteQuery L
  match Logic.Search.prove q with
  | some cs => some (L, Typed.STy.pruneCerts q cs)
  | none =>
    if needX L then
      let qx := refuteQueryX L
      (Logic.Search.prove qx).map fun cs => (xMark :: L, Typed.STy.pruneCerts qx cs)
    else none

def hexW (w : Word) : String := s!"0x{String.ofList (Nat.toDigits 16 w.toNat)}#64"

def ropName : ROp → String := fun o => (reprStr o).replace "NoCompiler.ROp." "."
def tmLean : Tm → String
  | .var i => s!"(.var {i})"
  | .hv s r => s!"(.hv {s} {r})"
  | .lit w => s!"(.lit {hexW w})"
  | .rop op a b => s!"(.rop {reprStr op} {tmLean a} {tmLean b})"
  | .rwop op a b => s!"(.rwop {reprStr op} {tmLean a} {tmLean b})"
  | .uop op a => s!"(.uop {reprStr op} {tmLean a})"
  | .sh op a n => s!"(.sh {reprStr op} {tmLean a} {n})"
  | .shw op a n => s!"(.shw {reprStr op} {tmLean a} {n})"
  | .ld op m a => s!"(.ld {reprStr op} {tmLean m} {tmLean a})"
  | .b2w c => s!"(.b2w {tmLean c})"
  | .blit b => s!"(.blit {b})"
  | .br op a b => s!"(.br {reprStr op} {tmLean a} {tmLean b})"
  | .bnot c => s!"(.bnot {tmLean c})"
  | .ite c a b => s!"(.ite {tmLean c} {tmLean a} {tmLean b})"
  | .mvar j => s!"(.mvar {j})"
  | .st w m a v => s!"(.st {w} {tmLean m} {tmLean a} {tmLean v})"
  | .uf k a b c => s!"(.uf {k} {tmLean a} {tmLean b} {tmLean c})"

def listLean {α : Type} (f : α → String) (xs : List α) : String :=
  "[" ++ ", ".intercalate (xs.map f) ++ "]"

def showPc : Option Word → String
  | some p => s!"0x{String.ofList (Nat.toDigits 16 p.toNat)}"
  | none => "return"



/-- What an invariant talks about on one side: a register, or a stack slot. -/
inductive Obsv where
  | reg (r : Reg)
  | slot (a : Tm) (w : Nat)
  deriving BEq

/-- The refutations a check performs (recorded through a side effect: untrusted, used only to
    build the table the kernel then checks). -/
@[noinline] unsafe def recordRefutation (r : IO.Ref (List (List (Tm × Bool)))) (L : List (Tm × Bool)) :
    Bool := unsafeBaseIO do
  -- memoised (the same query recurs: memory compared word and byte, both polarities)
  let b := refutesSMT L
  if b then r.modify (L :: ·)
  pure b

def domPcs (D : Dom) : List Word :=
  D.flatMap fun (b, n) => (List.range (n / 4)).map fun i => b + BitVec.ofNat 64 (4 * i)

/-- A loop's candidate points with its latches (the sources of its back edges) appended: the end
    of an iteration, where an unrolled loop and its original have done the same work (k:1). -/
def withLatches (backs : List (Word × Word)) (h : Word) (pts : List Word) : List Word :=
  let ls : List Word := (backs.filter fun (b : Word × Word) => b.1 == h && !pts.contains b.2).map
    (fun (b : Word × Word) => b.2)
  pts ++ (ls.eraseDups.toArray.qsort (fun (a b : Word) => a.toNat < b.toNat)).toList

/-- The ways to choose `n` elements of a list, in order (earlier elements first). -/
def chooseN {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _, [] => []
  | n + 1, x :: xs => (chooseN n xs).map (x :: ·) ++ chooseN (n + 1) xs

/-- The loop pairs to cut: as many loops on each side; when one side has more, the loops left
    out run inside a segment (a remainder loop after an unrolled one: the check decides whether
    its iterations are bounded there). -/
def loopPairings (lL lR : List (List Word)) : List (List (List Word × List Word)) :=
  let n := min lL.length lR.length
  if n = 0 then [] else
  ((chooseN n lL).flatMap fun a => (chooseN n lR).map fun b => a.zip b).take 4

/-- Visit ratios tried: 1:1, then k:1 and 1:k (unrolled or vectorized loops). -/
def loopRatios : List (Nat × Nat) :=
  [(1, 1), (2, 1), (1, 2), (4, 1), (1, 4), (8, 1), (1, 8), (3, 1), (1, 3), (16, 1), (1, 16)]

/-- The attempts of the inference, in order: per pairing of the loops, per ratio, the cut choices
    (the heads first). Each ISA's `infer` skips the ones whose path ends do not pair up. -/
def loopTries (lL lR : List (List Word)) : List (List (Word × Word) × (Nat × Nat)) :=
  (loopPairings lL lR).flatMap fun ps => loopRatios.flatMap fun r => (cutChoices ps).map fun c => (c, r)

/-- A right observable that is no affine combination of the left variables may be one once
    scaled (`4·a3 = 4·(n >> 2) − i` for the counter of a loop unrolled 4 times): the fact
    `k·v = D + Σ c·x` for the least such `k` among 2, 4, 8, 16. Houdini drops it if it is not
    inductive. -/
def scaledFact (basis : List (List LinW)) (vs : List Nat) (target : List LinW) (v : Nat) :
    Option Tm :=
  [2, 4, 8, 16].findSome? fun (k : Nat) =>
    (affine basis (target.map (LinW.smul (BitVec.ofNat 64 k)))).map fun (cs, D) =>
      Tm.br .beq (.rop .mul (.lit (BitVec.ofNat 64 k)) (.var v)) (combo vs cs D)

/-- A degree-2 relation (strength reduction: `t = (i − 1)·k` against `t += k`): a variable that is
    no affine term of the others as `D + c₁·u + c₂·(u·r)`, `u` a counter variable and `r` an
    argument register. The fact `v = …`; Houdini drops it if it is not inductive. -/
def prodFact (ctrs : List (Nat × List LinW)) (args : List Nat) (target : List LinW) (v : Nat) :
    Option Tm :=
  ctrs.findSome? fun (u, us) => if u == v then none else args.findSome? fun r =>
    let col := us.map fun l => LinW.mulL l (LinW.atom (.var r))
    (affine [us, col] target).bind fun (cs, D) =>
      match cs with
      | [c1, c2] =>
        if c2 = 0 then none else
          some (Tm.br .beq (.var v)
            ((((LinW.atom (.var u)).smul c1).add
              ((LinW.atom (.rop .mul (.var u) (.var r))).smul c2)).add D).toTm)
      | _ => none

/-- A signature expression as a term over the entry registers (its variables bound by `in`). -/
def iexprTm (σ : Typed.Sig) (e : Logic.IExpr) : Option Tm := do
  let ts ← e.terms.mapM fun (k, v) => do
    let r ← (σ.inRegs.find? fun q => q.2 == Logic.IExpr.var v).map (·.1)
    pure (Tm.rop .mul (.lit (BitVec.ofInt 64 k)) (.var r.val))
  pure (ts.foldl (fun acc t => .rop .add acc t) (.lit (BitVec.ofInt 64 e.const)))

def capTms (tm : Logic.IExpr → Option Tm) (cs : List Typed.Cap) : List (Bool × Tm × Tm) :=
  cs.filterMap fun c => match bytesOf c with
    | some b => match tm b.base, tm b.len with
      | some x, some y => some (c.exclusive, x, y)
      | _, _ => none
    | none => none

end NoCompiler.Rel
