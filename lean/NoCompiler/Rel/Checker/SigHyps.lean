import NoCompiler.Rel.Symbolic.Arithmetic.Decide
import NoCompiler.Typed.Semantics.CapabilityW
open NoCompiler.Logic

/-!
A signature's facts as Presburger constraints, for any machine: shifting a type's variables above
the encoding's (`IExpr.shift`, `Constr.shift`, `ival_shift`), byte-range disjointness (`disjC`,
`bytes_disjoint`, `sep_of_disjoint`) and the constraints of a signature (`sigHyps`, `sigEntails`,
`sigPreOk`). Their soundness for RV64 entry states is `Rel/Checker/SigPre.lean`.
-/
namespace NoCompiler.Rel
open NoCompiler.Typed

def IExpr.shift (k : Nat) (e : IExpr) : IExpr := ⟨e.const, e.terms.map fun t => (t.1, t.2 + k)⟩

def Constr.shift (k : Nat) : Constr → Constr
  | .tt => .tt
  | .ff => .ff
  | .le a b => .le (IExpr.shift k a) (IExpr.shift k b)
  | .eq a b => .eq (IExpr.shift k a) (IExpr.shift k b)
  | .dvd c e => .dvd c (IExpr.shift k e)
  | .and p q => .and (Constr.shift k p) (Constr.shift k q)
  | .or p q => .or (Constr.shift k p) (Constr.shift k q)
  | .not p => .not (Constr.shift k p)
  | .mul z x y => .mul (IExpr.shift k z) (IExpr.shift k x) (IExpr.shift k y)

theorem IExpr.eval_shift (ι : Val) (k : Nat) (e : IExpr) :
    (IExpr.shift k e).eval ι = e.eval (fun v => ι (v + k)) := by
  simp [IExpr.shift, IExpr.eval, List.map_map, Function.comp_def]

theorem Constr.eval_shift (ι : Val) (k : Nat) :
    ∀ c : Constr, (Constr.shift k c).eval ι = c.eval (fun v => ι (v + k))
  | .tt | .ff => rfl
  | .le a b | .eq a b => by simp [Constr.shift, Constr.eval, IExpr.eval_shift]
  | .dvd c e => by simp [Constr.shift, Constr.eval, IExpr.eval_shift]
  | .and p q | .or p q => by
    simp [Constr.shift, Constr.eval, Constr.eval_shift ι k p, Constr.eval_shift ι k q]
  | .not p => by simp [Constr.shift, Constr.eval, Constr.eval_shift ι k p]
  | .mul z x y => by simp [Constr.shift, Constr.eval, IExpr.eval_shift]

/-- An unguarded byte capability misses the stack (the `stack` bytes below the entry `sp`, the
    integer variable `j`): it is empty, ends below the stack, or starts at or above `sp`. -/
def sepHyp (n j stack : Nat) (b : BytesCap) : Constr :=
  .or (cLe (IExpr.shift n b.len) (.lit 0))
    (.or (cLe ((IExpr.shift n b.base).add (IExpr.shift n b.len)) ((IExpr.var j).sub (.lit stack)))
      (cLe (.var j) (IExpr.shift n b.base)))

/-- Two byte ranges inside the address space with no common byte: one is empty or one ends
    before the other starts. -/
theorem bytes_disjoint (B1 L1 B2 L2 : Int) (h1 : 0 ≤ B1) (h1' : B1 + L1 ≤ 2 ^ 64) (h2 : 0 ≤ B2)
    (h2' : B2 + L2 ≤ 2 ^ 64)
    (H : ∀ x : Word, (x - BitVec.ofInt 64 B1).toNat < L1.toNat →
      ¬ (x - BitVec.ofInt 64 B2).toNat < L2.toNat) :
    L1 ≤ 0 ∨ L2 ≤ 0 ∨ B1 + L1 ≤ B2 ∨ B2 + L2 ≤ B1 := by
  apply Classical.byContradiction; intro hc
  simp only [not_or, Int.not_le] at hc
  obtain ⟨c1, c2, c3, c4⟩ := hc
  let y : Nat := max B1.toNat B2.toNat
  have hy : y < 2 ^ 64 := by simp only [y]; omega
  have e1 : (BitVec.ofInt 64 B1).toNat = B1.toNat := by rw [BitVec.toNat_ofInt]; omega
  have e2 : (BitVec.ofInt 64 B2).toNat = B2.toNat := by rw [BitVec.toNat_ofInt]; omega
  apply H (BitVec.ofNat 64 y)
  · rw [BitVec.toNat_sub, e1, BitVec.toNat_ofNat]; simp only [y]; omega
  · rw [BitVec.toNat_sub, e2, BitVec.toNat_ofNat]; simp only [y]; omega

/-- The constraint that two byte ranges are disjoint (as `bytes_disjoint` concludes). -/
def disjC (n : Nat) (b d : BytesCap) : Constr :=
  .or (cLe (IExpr.shift n b.len) (.lit 0)) (.or (cLe (IExpr.shift n d.len) (.lit 0))
    (.or (cLe ((IExpr.shift n b.base).add (IExpr.shift n b.len)) (IExpr.shift n d.base))
      (cLe ((IExpr.shift n d.base).add (IExpr.shift n d.len)) (IExpr.shift n b.base))))

/-- The unguarded byte capabilities of a list. -/
def bytesOf : Cap → Option BytesCap
  | ⟨.tt, .bytes b⟩ => some b
  | _ => none

theorem bytesOf_some {c : Cap} {b : BytesCap} (h : bytesOf c = some b) :
    c.guard = .tt ∧ c.kind = .bytes b := by
  unfold bytesOf at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- What the signature says, as constraints: the entry constraint, the in-registers (for the
    registers the encoding has as atoms), the bounds of unguarded byte capabilities, and that
    they miss the stack (when the encoding has `sp` as an atom). -/
def sigHyps0 (σ : Sig) (K : Tables) : List Constr :=
  let n := K.size
  let regs := σ.inRegs.filterMap fun (r, e) =>
    (K.A.idxOf? (Tm.var r.val)).map fun j => cDvd ((IExpr.var j).sub (IExpr.shift n e))
  let caps := σ.entryCaps.flatMap fun c =>
    match c.guard, c.kind with
    | .tt, .bytes b =>
      [cLe (.lit 0) (IExpr.shift n b.base), cLe (.lit 0) (IExpr.shift n b.len),
        cLe ((IExpr.shift n b.base).add (IExpr.shift n b.len)) (.lit two64)] ++
      (if 0 < σ.stack then ((K.A.idxOf? (Tm.var 2)).map fun j => sepHyp n j σ.stack b).toList else [])
    | _, _ => []
  -- the stack fits below sp
  let spOk := ((K.A.idxOf? (Tm.var 2)).map fun j => cLe (.lit σ.stack) (.var j)).toList
  Constr.shift n σ.pre :: (regs ++ caps ++ spOk)

/-- A writable capability of the signature meets no other one (`Separated`). -/
def sigSepH (σ : Sig) (K : Tables) : List Constr :=
  let n := K.size
  -- a writable capability meets no other one
  let cs := σ.entryCaps
  let seps := (List.range cs.length).flatMap fun i => (List.range cs.length).filterMap fun j =>
    match cs[i]?, cs[j]? with
    | some c, some d =>
      if i ≠ j ∧ c.exclusive = true then
        match bytesOf c, bytesOf d with
        | some b, some b' => some (disjC n b b')
        | _, _ => none
      else none
    | _, _ => none
  seps

def sigHyps (σ : Sig) (K : Tables) : List Constr := sigHyps0 σ K ++ sigSepH σ K

/-- A true literal that makes `sp` an atom of the encoding (so the signature's stack facts apply). -/
def spLit : Tm × Bool := (.br .beq (.var 2) (.var 2), true)

/-- The signature entails fact `f` (a condition on the entry registers). -/
def sigEntails (σ : Sig) (f : Tm) : Bool :=
  let l := litOf (norm f)
  let L := [(l.1, !l.2), spLit]
  let K := tables L
  Query.decide ⟨ranges K ++ exts K ++ L.flatMap (fun q => encF K q.1 q.2) ++ sigHyps σ K, .ff⟩

def sigPreOk (σ : Sig) (fs : List Tm) : Bool := fs.all (sigEntails σ)

theorem ival_shift (ρ : Env) (K : Tables) (ι : Val) :
    (fun v => ival ρ K ι (v + (K.size))) = ι := by
  funext v
  unfold ival
  have hs : K.size = K.A.length + 2 * K.T.length + K.A.length := rfl
  have hA : K.A.length ≤ K.size := by rw [hs]; omega
  have hB : K.base ≤ K.size := by unfold Tables.base; rw [hs]; omega
  have h1 : ¬ (v + K.size < K.A.length) := Nat.not_lt.2 (Nat.le_trans hA (Nat.le_add_left _ _))
  have h2 : ¬ (v + K.size < K.base) := Nat.not_lt.2 (Nat.le_trans hB (Nat.le_add_left _ _))
  have h3 : ¬ (v + K.size < K.size) := Nat.not_lt.2 (Nat.le_add_left _ _)
  simp only [h1, if_false, h2, h3, Nat.add_sub_cancel]

theorem sep_of_disjoint (B L : Int) (K : Nat) (sp : Word) (hK : 0 < K) (hKS : K ≤ sp.toNat)
    (hB : 0 ≤ B) (hBL : B + L ≤ 2 ^ 64)
    (H : ∀ x : Word, (x - BitVec.ofInt 64 B).toNat < L.toNat →
      ¬ (x - (sp - BitVec.ofNat 64 K)).toNat < K) :
    L ≤ 0 ∨ B + L ≤ (sp.toNat : Int) - K ∨ (sp.toNat : Int) ≤ B := by
  apply Classical.byContradiction; intro hc
  simp only [not_or, Int.not_le] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  have hsp := sp.isLt
  let y : Nat := max B.toNat (sp.toNat - K)
  have hy : y < 2 ^ 64 := by simp only [y]; omega
  apply H (BitVec.ofNat 64 y)
  · have e : (BitVec.ofInt 64 B).toNat = B.toNat := by
      rw [BitVec.toNat_ofInt]; omega
    rw [BitVec.toNat_sub, e, BitVec.toNat_ofNat]; simp only [y]; omega
  · rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [y]; omega

end NoCompiler.Rel
