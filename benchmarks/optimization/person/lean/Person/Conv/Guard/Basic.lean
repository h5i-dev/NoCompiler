import Person.Conv.Guard.Misaligned
import Person.Conv.Guard.Aligned

/-! # The hot patch with the guard false is a jump to the fallback

`guard_false`: entered with the original's arguments, the wrapper + `nc_conv_guard`
(`guard_left.s`) ends as the direct jump to `nc_fallback` (`guard_right.s`) does, whenever the
guard fails: the same exit, every register but `t0..t6`, and memory outside the 112 bytes below
the entry `sp`. It is the two checker runs `Person.Conv.Guard.Misaligned` / `Person.Conv.Guard.Aligned` put
together by cases on the alignment.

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

theorem obs_eq : certMis.obs = certAl.obs := by
  have h1 : certMis.outs = certAl.outs := by native_decide
  have h2 : certMis.zone = certAl.zone := by native_decide
  simp only [Cert.obs, h1, h2]

/-- With the guard false, the patch behaves as the jump to the fallback. -/
theorem guard_false :
    PartialEquiv codeL DL eL codeR DR eR (fun s => Hyp s ∧ ¬ Guard s) certAl.obs := by
  intro s sL sR hpc hent ⟨hh, hg⟩ hL hR
  by_cases ha : alignedT.B (entryEnv s) = true
  · refine partial_equiv_Al s sL sR hpc hent (fun f hf => ?_) hL hR
    rw [al_pre] at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with hf | rfl | rfl
    · exact hh f hf
    · exact ha
    · cases h : okZeroT.B (entryEnv s)
      · exact absurd ⟨ha, h⟩ hg
      · rfl
  · rw [← obs_eq]
    refine partial_equiv_Mis s sL sR hpc hent (fun f hf => ?_) hL hR
    rw [mis_pre] at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with hf | rfl
    · exact hh f hf
    · show (!(alignedT.B (entryEnv s))) = true
      simpa using ha

end Person.ConvGuard
