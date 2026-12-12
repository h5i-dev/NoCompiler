import Person.Conv.Guard.Code
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # The guard's conditions

The two guard certificates (`certMis`: some pointer misaligned; `certAl`: every pointer aligned
and the guard's result 0) share their entry facts; `Person.Conv.Guard.Image` checks both at the
image's addresses and puts them together by cases on the alignment (`guard_false_img`).

- `Hyp`: the structures the guard reads (`params`, `input_shape`, `filter_shape`,
  `output_shape`) lie above the patch's and guard's frames `[sp - 112, sp)`, without wrapping:
  the call site's layout (they are the caller's locals). A hypothesis of `Person.Program.Replacement.Hot`.
- `Guard`: the guard's conditions as the code computes them, over the entry registers and
  memory: every pointer it reads with `lw`/`ld` 4-aligned (`alignedT`), and its result, the
  `and` of its 0/1 conditions, nonzero (`okZeroT` false).
-/

namespace Person.ConvGuard
open NoCompiler NoCompiler.Rel

/-- The entry facts both certificates share (`Hyp`). -/
def hypT : List Tm := certAl.pre.take 9
/-- `3 & (a5 | (a3 | (a2 | (a0 | a1))) | ld(sp) | ld(sp + 8)) == 0`. -/
def alignedT : Tm := certAl.pre[9]!
/-- The guard's result is `0` (its terms as the code computes them). -/
def okZeroT : Tm := certAl.pre[10]!

def Hyp (s : State) : Prop := ∀ f ∈ hypT, f.B (entryEnv s) = true

def Guard (s : State) : Prop :=
  alignedT.B (entryEnv s) = true ∧ okZeroT.B (entryEnv s) = false

theorem mis_pre : certMis.pre = hypT ++ [.bnot alignedT] := by native_decide
theorem al_pre : certAl.pre = hypT ++ [alignedT, okZeroT] := by native_decide

end Person.ConvGuard
