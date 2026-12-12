import NoCompiler.Rel.Symbolic.Term

/-! The linear forms of the shared-graph (DAG) checkers, ISA-independent: a value is
`c + Σ kᵢ·xᵢ` modulo 2^64 over table entries (atoms); declared memory regions and the
"provably misses" test for loads past stores. Used by the RV64 and AArch64 DAG checkers. -/

namespace NoCompiler.Rel.Dag
open NoCompiler NoCompiler.Rel

/-! ## Linear forms over atoms -/

structure Lin where
  c : Word
  t : List (Nat × Word)
  deriving DecidableEq, Repr, Inhabited

def sumT (v : Nat → Word) : List (Nat × Word) → Word
  | [] => 0
  | p :: r => p.2 * v p.1 + sumT v r

def Lin.eval (v : Nat → Word) (l : Lin) : Word := l.c + sumT v l.t

/-- Bound a linear form using bounds for its atoms. Use the largest word if the
    natural-number bound cannot fit in a word. -/
def Lin.upperBound (x : Lin) (boundAt : Nat → Nat) : Nat :=
  let s := x.c.toNat + (x.t.map fun p => p.2.toNat * boundAt p.1).sum
  if s < 2 ^ 64 then s else 2 ^ 64 - 1

/-- Add `k·xᵢ` to a sorted list of terms (coefficients merged, zeros dropped). -/
def insT (i : Nat) (k : Word) : List (Nat × Word) → List (Nat × Word)
  | [] => if k = 0 then [] else [(i, k)]
  | (j, m) :: r =>
    if i < j then (if k = 0 then (j, m) :: r else (i, k) :: (j, m) :: r)
    else if i = j then (if k + m = 0 then r else (j, k + m) :: r)
    else (j, m) :: insT i k r

def Lin.const (k : Word) : Lin := ⟨k, []⟩
def Lin.atom (i : Nat) : Lin := ⟨0, [(i, 1)]⟩
def Lin.add (x y : Lin) : Lin := ⟨x.c + y.c, y.t.foldr (fun p acc => insT p.1 p.2 acc) x.t⟩
def Lin.scale (k : Word) (x : Lin) : Lin := ⟨k * x.c, x.t.foldr (fun p acc => insT p.1 (k * p.2) acc) []⟩
def Lin.sub (x y : Lin) : Lin := x.add (y.scale (-1))
def Lin.isConst (x : Lin) : Bool := x.t.isEmpty
def Lin.refs (l : Lin) : List Nat := l.t.map (·.1)

/-- A fixed order on linear forms (to write commutative operations one way). -/
def Lin.le (x y : Lin) : Bool := reprStr x ≤ reprStr y

/-- The carry out of `x + y`. -/
def carryW (x y : Word) : Word := bool64 (decide (2 ^ 64 ≤ x.toNat + y.toNat))

/-! ## Memory -/

/-- A region: the `len` bytes from register `r` (at the entry) plus `off`, and whether it may
    be written. Only pairs with a writable member must be disjoint (`RegionsOk`): two read-only
    regions may alias, as two read-only capabilities of a signature may. -/
abbrev Region := Nat × Word × Nat × Bool

/-- Whether region `i` is writable (false when there is none). -/
def wrOf (R : List Region) (i : Nat) : Bool := (R[i]?.map (·.2.2.2)).getD false

/-- The address `a` as `entry r + k`: the register and `k`. -/
def baseOfWith (entryAt : Nat → Option Nat) (a : Lin) : Option (Nat × Word) :=
  match a.t with
  | [(i, k)] =>
    if k = 1 then
      match entryAt i with
      | some r => some (r, a.c)
      | _ => none
    else none
  | _ => none

/-- The region (by index) the `n` bytes at `entry r + k` lie in. -/
def regionOf (R : List Region) (r : Nat) (k : Word) (n : Nat) : Option Nat :=
  R.findIdx? fun (r', off, len, _) => r' == r && decide ((k - off).toNat + n ≤ len)

/-- The `n` bytes at `a` miss the `w` bytes at `b`. -/
def missesWith (entryAt : Nat → Option Nat) (R : List Region) (a : Lin) (n : Nat) (b : Lin) (w : Nat) : Bool :=
  (a.t == b.t && (List.range n).all fun i => decide (w ≤ ((a.c - b.c).toNat + i) % 2 ^ 64)) ||
    match baseOfWith entryAt a, baseOfWith entryAt b with
    | some (ra, ka), some (rb, kb) =>
      match regionOf R ra ka n, regionOf R rb kb w with
      | some i, some j => i != j && (wrOf R i || wrOf R j)
      | _, _ => false
    | _, _ => false

theorem wrOf_eq {R : List Region} {i : Nat} (hi : i < R.length) : wrOf R i = R[i].2.2.2 := by
  simp [wrOf, List.getElem?_eq_getElem hi]

/-- Readable input windows keyed by the entry register that holds each base. -/
abbrev ReadWindows := List (Nat × Nat)

def windowFits (windows : ReadWindows) (base : Nat) (offset : Word) (op : LdOp) : Bool :=
  windows.any fun w => w.1 == base && decide (offset.toNat + op.width ≤ w.2)

end NoCompiler.Rel.Dag
