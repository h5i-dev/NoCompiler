import NoCompiler.Rel.Symbolic.SkipGoals
open NoCompiler.ISA.RV64.Rel

/-!
The person conv reorder's decision: `decArith`, giving up at once (`skipGoals`) on requant's hard
branch conditions and L's loop-exit tests. These filters know the person code (the summed loops'
counter is `var 32`, requant's argument shapes), so they live here and not in the library.
-/
namespace Person.Conv.FastPath.Decision
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Symbolic

def isLitT : Tm → Bool | .lit _ => true | _ => false
def isB2wT : Tm → Bool | .b2w _ => true | _ => false

/-- A variable 32-bit shift inside. -/
def hasSllw : Tm → Bool
  | .rwop .sllw _ _ => true
  | .rop _ a b | .rwop _ a b | .br _ a b => hasSllw a || hasSllw b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .bnot a | .b2w a => hasSllw a
  | .ite c a b => hasSllw c || hasSllw a || hasSllw b
  | _ => false

/-- A loop counter's increment: `x + 1` or `addw(x, 1)` (and their normal forms). -/
def isInc : Tm → Bool
  | .rwop .addw _ _ => true
  | .rop .add a b => isLitT a || isLitT b || isInc a || isInc b
  | _ => false

/-- `var v` occurs. -/
def hasVar (v : Nat) : Tm → Bool
  | .var i => i == v
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => hasVar v a || hasVar v b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => hasVar v a
  | .uf _ a b c | .ite a b c | .st _ a b c => hasVar v a || hasVar v b || hasVar v c
  | _ => false

/-- L's loop-exit tests (`oc + 1 == OD`, `addw(x, 1) >=s W`, `addw(y, 1) >=s H`,
    `addw(b, 1) >=s batches`): undecided at a head, and the arithmetic procedure takes 18–66 s to
    say so. -/
def exitTest : Tm → Bool
  | .bnot c => exitTest c
  | .br .blt a b | .br .bge a b => isInc a || isInc b
  -- not the summed loops' own `k + 1 == N` (their counter is `var 32`)
  | .br .beq a b => (isInc a || isInc b) && !(hasVar 32 a || hasVar 32 b)
  | _ => false

/-- requant's two branches on its arguments, which the arithmetic procedure cannot decide and
    spends seconds on: `(a ^ INT_MIN) | (b ^ INT_MIN) == 0` (an `xor` of a value that is not a 0/1
    condition) and the sign of `(a << s) · b` (a product with a variable shift inside). -/
def hard : Tm → Bool
  | .rop .xor a b => !(isB2wT a || isLitT a) || !(isB2wT b || isLitT b) || hard a || hard b
  | .rop .mul a b => hasSllw a || hasSllw b || hard a || hard b
  | .rop _ a b | .rwop _ a b | .br _ a b => hard a || hard b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .bnot a | .b2w a => hard a
  | .ite c a b => hard c || hard a || hard b
  | _ => false

/-- The goals the person decision skips: a `hard` goal or a loop-exit test. -/
def skip (c : Tm) : Bool := hard c || exitTest c

/-- `dec` that gives up at once on a skipped goal (sound: it only answers less). -/
abbrev decQuick (d : Path → Tm → Option Bool) : Path → Tm → Option Bool := skipGoals skip d

theorem decQuick_sound {d : Path → Tm → Option Bool} (hd : DecSound d) : DecSound (decQuick d) :=
  skipGoals_sound hd

def dec := decQuick decArith

theorem dec_sound : DecSound dec := decQuick_sound decArith_sound

def decV := decTwo dec

theorem decV_sound : DecSound decV := decTwo_sound dec_sound

/-- `decV` with the refutations by `ref` (e.g. `refutesT` with certificates found beforehand)
    instead of the search. -/
def decVR (ref : List (Tm × Bool) → Bool) : Path → Tm → Option Bool := fun P c =>
  match decArith1 ref P c with
  | some b => some b
  | none => decQuick (decArithWith ref) P c

theorem decVR_sound {ref : List (Tm × Bool) → Bool} (href : RefSound ref) : DecSound (decVR ref) := by
  intro ρ P c b h hP
  unfold decVR at h
  split at h
  · rename_i h1; cases h; exact decArith1_sound href ρ P c _ h1 hP
  · exact decQuick_sound (decArithWith_sound href) ρ P c b h hP

end Person.Conv.FastPath.Decision
