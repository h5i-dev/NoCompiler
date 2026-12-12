import NoCompiler.Rel.Symbolic.Exec

/-
Nonlinear lemmas the relational checker may use (docs/implementation/relational-checker.md,
"Nonlinear lemma hints").

The arithmetic decision is linear: a product of two unknown words is an atom it knows nearly
nothing about. A certificate may name a lemma and its terms (a hint, `Cert.lemmas`); the checker
proves the lemma's premises with its own decision under the path, then adds the conclusions as
facts (Rel/Symbolic/LemmaSound.lean). Each lemma is proved once, for all instantiations.

All comparisons are unsigned. The products cannot overflow: two premises bound the factors by
constants whose product is below `2^64`, checked when the lemma is instantiated.
-/
namespace NoCompiler.Rel

/-- The lemmas. -/
inductive NLemma
  /-- `a ≤ b`, `c ≤ d` ⊢ `a·c ≤ b·d` (monotonicity). Terms `a b c d B D`, `b ≤ B`, `d ≤ D`. -/
  | mulLe
  /-- `a < b`, `c < d` ⊢ `a·d + c < b·d`, and the sum does not wrap (a row-major index is in
      bounds). Terms `a b c d B D`, `b ≤ B`, `d ≤ D`. -/
  | rowMajor
  /-- `a ≤ A`, `b ≤ B` ⊢ `a·b ≤ A·B` (a product bound). Terms `a b A B`. -/
  | mulBound
  /-- The end of a prefix is below the bound of a nonwrapping array. -/
  | prefixEnd
  /-- Ordered prefixes of the same nonwrapping array have ordered addresses. -/
  | prefixMono
  /-- Two adjacent lanes fit when the next even index is below the even count. -/
  | pairEnd
  /-- The current pair is last when its successor is at or beyond the even count. -/
  | pairLast
  | halfUpper
  | halfIndex
  | leTrans
  /-- Ordered constant offsets of the same base in a nonwrapping range. -/
  | offsetLt
  | offsetLe
  /-- `base ≤ base + c` (no wrap), `a ≤ b ≤ c` ⊢ `base + a ≤ base + b`. -/
  | offsetLeSpan
  /-- A byte inside a nonwrapping region ends before a later address. -/
  | cellBefore
  | ltRightEq
  | doubleLt
  /-- `a ≤ A`, `b ≤ B` ⊢ `addw a b = a + b` (the 32-bit sum is exact). Terms `a b A B`,
      `A + B < 2^31`. -/
  | addwExact
  /-- `a ≤ A`, `b ≤ B` ⊢ `mulw a b = a·b` (the 32-bit product is exact). Terms `a b A B`,
      `A·B < 2^31`. -/
  | mulwExact
  /-- Word equalities with the same normalized difference. -/
  | diffEq
  | ltLeBound
  | leLeftEq
  | nonzeroUpper
  | signedPositive
  | boundedSlt
  /-- A fixed-width read of one element ends before the region's limit. -/
  | indexedSpan
  | ltOfConstLower
  /-- A bounded word counter is at its last index when incrementing reaches the limit. -/
  | lastWordIndex
  | signedLtToUnsigned
  | nextIndexLt
  | zeroLtUpper
  deriving DecidableEq, Repr

/-- A hint: a lemma and its terms. -/
structure Hint where
  lem : NLemma
  args : List Tm
  deriving Repr

namespace NLemma

def leT (a b : Tm) : Tm := .br .bgeu b a
def ltT (a b : Tm) : Tm := .br .bltu a b
def mulT (a b : Tm) : Tm := .rop .mul a b
def addT (a b : Tm) : Tm := .rop .add a b

/-- The two constant bounds, if their product is below `2^64`. -/
def bounds : Tm → Tm → Option (Word × Word)
  | .lit x, .lit y => if x.toNat * y.toNat < 2 ^ 64 then some (x, y) else none
  | _, _ => none

/-- Two constant bounds whose combination `f` is below `2^31`. -/
def bounds31 (f : Nat → Nat → Nat) : Tm → Tm → Option (Word × Word)
  | .lit x, .lit y => if f x.toNat y.toNat < 2 ^ 31 then some (x, y) else none
  | _, _ => none

def eqT (a b : Tm) : Tm := .br .beq a b

/-- The premises and the conclusions of a lemma at the given terms; `none` if the terms do not
    fit (wrong number, bounds not constants or their product overflows). -/
def inst : NLemma → List Tm → Option (List Tm × List Tm)
  | .mulLe, [a, b, c, d, B, D] =>
    (bounds B D).map fun _ =>
      ([leT a b, leT c d, leT b B, leT d D], [leT (mulT a c) (mulT b d)])
  | .rowMajor, [a, b, c, d, B, D] =>
    (bounds B D).map fun _ =>
      ([ltT a b, ltT c d, leT b B, leT d D],
       [ltT (addT (mulT a d) c) (mulT b d), leT (mulT a d) (addT (mulT a d) c)])
  | .mulBound, [a, b, A, B] =>
    (bounds A B).map fun (x, y) => ([leT a A, leT b B], [leT (mulT a b) (.lit (x * y))])
  | .prefixEnd, [addr, base, i, n, stride, limit, N, S] =>
    (bounds N S).map fun _ =>
      let finish := addT base (mulT n stride)
      ([eqT addr (addT base (mulT i stride)), leT i n, leT n N, leT stride S,
        leT base finish, leT finish limit], [leT addr limit])
  | .prefixMono, [lo, hi, base, i, j, n, stride, N, S] =>
    (bounds N S).map fun _ =>
      ([eqT lo (addT base (mulT i stride)), eqT hi (addT base (mulT j stride)),
        leT i j, leT j n, leT n N, leT stride S, leT base (addT base (mulT n stride))],
        [leT lo hi])
  | .pairEnd, [i, n, .lit I, .lit N] =>
    if 2 * I.toNat + 4 < 2 ^ 63 && N.toNat < 2 ^ 63 then
      let twice := mulT (.lit 2) i
      some ([ltT i (.lit I), leT n (.lit N), eqT (.rop .and n (.lit 1)) (.lit 0),
        .br .blt (addT twice (.lit 2)) n],
        [leT (addT twice (.lit 4)) n, ltT (addT twice (.lit 2)) n, ltT (addT twice (.lit 3)) n])
    else none
  | .pairLast, [i, n, .lit I, .lit N] =>
    if 2 * I.toNat + 2 < 2 ^ 63 && N.toNat < 2 ^ 31 then
      let twice := mulT (.lit 2) i
      let half := Tm.rwop .srlw n (.lit 1)
      some ([ltT i (.lit I), leT n (.lit N), eqT (.rop .and n (.lit 1)) (.lit 0),
        ltT (addT twice (.lit 1)) n, .br .bge (addT twice (.lit 2)) n],
        [eqT i (.rop .sub half (.lit 1))])
    else none
  | .halfUpper, [n, .lit N] =>
    if N.toNat < 2 ^ 31 then
      some ([leT n (.lit N)], [leT (.rwop .srlw n (.lit 1)) (.lit (BitVec.ofNat 64 (N.toNat / 2)))])
    else none
  | .halfIndex, [i, n, .lit I, .lit N, .lit k] =>
    if k.toNat ≤ 1 && 2 * I.toNat + 3 < 2 ^ 64 && N.toNat < 2 ^ 31 then
      let odd := addT (mulT (.lit 2) i) (.lit (BitVec.ofNat 64 (2 * k.toNat + 1)))
      some ([ltT i (.lit I), leT n (.lit N), ltT odd n],
        [ltT (addT (.lit k) i) (.rwop .srlw n (.lit 1))])
    else none
  | .leTrans, [a, b, c] => some ([leT a b, leT b c], [leT a c])
  | .offsetLt, [base, .lit a, .lit b, .lit cap] =>
    if a.toNat < b.toNat && cap.toNat + b.toNat < 2 ^ 64 then
      some ([ltT base (.lit cap)],
        [ltT (addT base (.lit a)) (addT base (.lit b)), leT (addT base (.lit a)) (addT base (.lit b))])
    else none
  | .offsetLe, [base, .lit a, .lit b, .lit cap] =>
    if a.toNat ≤ b.toNat && cap.toNat + b.toNat < 2 ^ 64 then
      some ([leT base (.lit cap)],
        [leT (addT base (.lit a)) (addT base (.lit b))])
    else none
  | .offsetLeSpan, [base, .lit a, .lit b, .lit c] =>
    if a.toNat ≤ b.toNat && b.toNat ≤ c.toNat then
      some ([leT base (addT base (.lit c))],
        [leT (addT base (.lit a)) (addT base (.lit b))])
    else none
  | .cellBefore, [addr, base, offset, size, limit] =>
    let finish := addT base size
    let next := addT addr (.lit 1)
    some ([eqT addr (addT base offset), ltT offset size, leT base finish, leT finish limit],
      [leT addr next, leT next limit, ltT addr limit])
  | .zeroLtUpper, [a, b] => some ([ltT a b], [ltT (.lit 0) b])
  | .ltRightEq, [a, b, c] => some ([ltT a b, eqT b c], [ltT a c])
  | .doubleLt, [i, n, .lit cap] =>
    if cap.toNat ≤ 2 ^ 63 then
      let twice := mulT (.lit 2) i
      some ([ltT i (.lit cap), ltT (addT twice (.lit 1)) n], [ltT twice n])
    else none
  | .diffEq, [a, b, c, d] =>
    if norm (.rop .sub a b) == norm (.rop .sub c d) then
      some ([eqT a b], [eqT c d])
    else none
  | .ltLeBound, [a, b, c] => some ([ltT a b, leT b c], [leT a c])
  | .leLeftEq, [a, b, c] => some ([eqT a b, leT b c], [leT a c])
  | .nonzeroUpper, [a, b] => some ([ltT a b], [.bnot (eqT b (.lit 0))])
  | .signedPositive, [a, .lit lo, .lit hi] =>
    if 0 < lo.toNat && hi.toNat < 2 ^ 63 then
      some ([leT (.lit lo) a, leT a (.lit hi)], [.bnot (.br .bge (.lit 0) a)])
    else none
  | .boundedSlt, [a, b, .lit A, .lit B, .blit less] =>
    if A.toNat < 2 ^ 63 && B.toNat < 2 ^ 63 then
      let compare := ltT a b
      some ([leT a (.lit A), leT b (.lit B), if less then compare else .bnot compare],
        [eqT (.rop .slt a b) (.lit (bool64 less))])
    else none
  | .indexedSpan, [addr, base, index, count, .lit width, .lit stride, limit, .lit cap] =>
    if 0 < width.toNat && width.toNat ≤ stride.toNat && cap.toNat * stride.toNat < 2 ^ 64 then
      let finish := addT base (mulT count (.lit stride))
      let next := addT addr (.lit width)
      let last := addT addr (.lit (BitVec.ofNat 64 (width.toNat - 1)))
      some ([eqT addr (addT base (mulT index (.lit stride))), ltT index count,
        leT count (.lit cap), leT base finish, leT finish limit],
        [leT addr next, leT next limit, leT addr last, ltT last limit])
    else none
  | .ltOfConstLower, [.lit a, .lit b, c] =>
    if a.toNat < b.toNat then some ([leT (.lit b) c], [ltT (.lit a) c]) else none
  | .lastWordIndex, [index, count, .lit cap] =>
    if cap.toNat < 2 ^ 31 then
      some ([ltT index count, leT count (.lit cap),
        .br .bge (.rwop .addw index (.lit 1)) count],
        [eqT index (.rop .sub count (.lit 1))])
    else none
  | .signedLtToUnsigned, [a, b, .lit A, .lit B] =>
    if A.toNat < 2 ^ 63 && B.toNat < 2 ^ 63 then
      some ([leT a (.lit A), leT b (.lit B), .br .blt a b], [ltT a b])
    else none
  | .nextIndexLt, [index, count] =>
    let next := addT index (.lit 1)
    some ([ltT index count, .bnot (eqT next count)], [ltT next count])
  | .addwExact, [a, b, A, B] =>
    (bounds31 (· + ·) A B).map fun (x, y) =>
      let word := Tm.rwop .addw a b
      ([leT a A, leT b B], [eqT word (addT a b), leT word (.lit (x + y))])
  | .mulwExact, [a, b, A, B] =>
    (bounds31 (· * ·) A B).map fun (x, y) =>
      let word := Tm.rwop .mulw a b
      ([leT a A, leT b B], [eqT word (mulT a b), leT word (.lit (x * y))])
  | _, _ => none

end NLemma

def Hint.inst (h : Hint) : Option (List Tm × List Tm) := h.lem.inst h.args

/-- The products of two non-constants and the 32-bit operations (`addw`, `mulw`, …) in a term:
    the atoms a lemma can speak of. -/
def mulAtoms : Tm → List Tm
  | .rop .mul a b =>
    (match a, b with | .lit _, _ | _, .lit _ => [] | _, _ => [.rop .mul a b]) ++
      mulAtoms a ++ mulAtoms b
  | .rwop op a b => .rwop op a b :: (mulAtoms a ++ mulAtoms b)
  | .rop _ a b | .br _ a b | .ld _ a b => mulAtoms a ++ mulAtoms b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => mulAtoms a
  | .ite c a b => mulAtoms c ++ mulAtoms a ++ mulAtoms b
  | .st _ m a v => mulAtoms m ++ mulAtoms a ++ mulAtoms v
  | .uf _ a b c => mulAtoms a ++ mulAtoms b ++ mulAtoms c
  | _ => []

/-- A hint can matter for `c` under `P`: a product its conclusions speak of occurs there (else
    the conclusions constrain only atoms nothing else mentions). Only a filter: which hints are
    tried does not affect soundness. -/
def Hint.relevant (P : Path) (c : Tm) (h : Hint) : Bool :=
  match h.inst with
  | some (_, cs) =>
    let here := (c :: P.map (·.1)).flatMap mulAtoms
    -- a conclusion's atoms as written and as normalized (`lemmaFacts` adds both forms)
    (cs.flatMap fun q => mulAtoms q ++ mulAtoms (norm q)).any (here.contains ·)
  | none => false

/-- The conclusions, as literals, of the hints whose premises `dec` proves under `P`: each one
    normalised and as written. Both are needed since `norm` rewrites some atoms (`mulw a k` to
    `addw (a·k) 0`): a goal `dec` gets unnormalised (`storeOk`'s store address against a cell,
    whose `mulw` `simpP` keeps) still has the written atom, which only the written conclusion
    relates to the others. -/
def lemmaFacts (ls : List Hint) (dec : Path → Tm → Option Bool) (P : Path) : Path :=
  ls.flatMap fun h =>
    match h.inst with
    | some (ps, cs) =>
      if ps.all (fun p => dec P (norm p) == some true) then
        cs.flatMap fun c => [litOf (norm c), litOf c]
      else []
    | none => []

/-- `dec`, and when it leaves a condition open, `dec` again with the hints' conclusions. -/
def decLem (ls : List Hint) (dec : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option Bool :=
  match dec P c with
  | some b => some b
  | none =>
    match ls with
    | [] => none
    | _ =>
      match lemmaFacts (ls.filter (Hint.relevant P c)) dec P with
      | [] => none
      | F => dec (P ++ F) c

end NoCompiler.Rel
