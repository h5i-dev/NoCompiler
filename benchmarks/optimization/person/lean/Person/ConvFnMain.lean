import Person.ConvFn
import Person.ConvHotFalse

/-! # ConvPerChannel at the function level: the theorem and its contract

**The candidate program** `cRF`: the code a linker produces when `conv_cand.o` replaces
ConvPerChannel — the entry jump at `0x8d3e8` (the call into `nc_conv_patch`), the original's body
at `0x8d3ec` (reached through the fallback `nc_fallback`: the trampoline `addi sp, sp, -352;
j 0x8d3ec` at `0x10e61c`, the original's first instruction then the rest of it), requant at
`0x8dbf4` (the fast one, `Person.RqFastL4.codeR`), and `conv_cand.o` linked at `0x10e000`
(`Person.ConvGuard.codeI`). The original `cLc`: ConvPerChannel and requant from person-orig.

**The contract** (`Pre`, `Obs`):
- LP64 entry: pc at the entry, `ra` outside the function's code and 4-aligned, `sp` 16-aligned
  (`Entry`); the parameter and shape structs above the 112 bytes below `sp` (`Hyp`);
- when the guard holds, the fast path's contract (`FastPre`): the original's typed precondition
  (the buffers the shapes describe: inputs, filter, bias, multipliers and shifts readable, the
  output writable), those buffers outside the 2384 bytes below `sp`, shifts in `[-31, 31]`;
- the result (`Obs`): the candidate's run ends as the original's does: same pc (the return
  address), `x0`/`ra`/`sp`/`gp`/`tp`/`s0..s11`, and every memory byte outside the stack zone
  `[sp - 2400, sp)` — the output buffer included. The candidate may use the 2400 bytes below the
  entry `sp` and nothing else that the original does not write.

`conv_fn` holds for every input: with the guard true the fast path (`fast_same`), with it false
the patch and guard leave every register but `t0..t6` and memory outside the 104 bytes below `sp`
as the original's first instruction does (`Person.ConvGuard.guard_false_img`), and the original's
body goes on. Two named hypotheses remain: `Heads` (the two preludes to the loop heads, fast path)
and `Fallback` (the original's body, run from the fallback's state, ends as when run from the
original's own — it reads none of `t0..t6` or the 104 bytes before writing them — with the fast
requant in place of the original's). -/

set_option maxRecDepth 100000

namespace Person.ConvFn
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 NoCompiler.Rel.ReplaceMixed
open NoCompiler.Shared NoCompiler.Rel.Replace
open Person.ConvHot (Drc ec Dc Dq)
open Person.ConvFinal (cLc cRcF)
open Person.ConvGuard (codeI DI eI codeA DA eA certAlI guard_false_img stepA codeA_run Hyp Guard)
open Person.ConvCodes (instrEqDomB instrEqDom_sound)

/-- The candidate program's code over `Drc` (see the module comment). -/
def cRF : Code :=
  ⟨0x8d3e8#64, #[Person.ConvCodes.jumpW] ++ cLc.words.extract 1 515 ++
    Person.RqFastL4.codeR.words ++ Array.replicate 131296 0#32 ++ codeI.words⟩

/-- The original's body, which `cRcF` leaves as holes. -/
def bodyD : Dom := [(0x8d3ec, 0x8db84 - 0x8d3ec)]

def c0 : Code := ⟨0, #[]⟩

theorem c0_none (p : Word) : c0.instr p = none := by
  unfold Code.instr Code.fetch c0
  split <;> simp

theorem drc_split (p : Word) (h : Drc.mem p) : (Dc ++ Dq).mem p ∨ bodyD.mem p := by
  unfold Shared.Dom.mem at h ⊢
  simp only [Person.ConvHot.Drc, bodyD, List.any_append, Bool.or_eq_true] at h ⊢
  rcases h with (h | h) | h
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr h)

theorem dcq_drc (p : Word) (h : (Dc ++ Dq).mem p) : Drc.mem p := by
  unfold Shared.Dom.mem at h ⊢
  simp only [Person.ConvHot.Drc, List.any_append, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact .inl (.inl h)
  · exact .inr h

theorem eq_dcq : instrEqDomB cRcF cRF (Dc ++ Dq) = true := by native_decide
theorem holes : instrEqDomB cRcF c0 bodyD = true := by native_decide
theorem eq_body : instrEqDomB cLc cRF bodyD = true := by native_decide
theorem eq_I : instrEqDomB codeI cRF DI = true := by native_decide
theorem eq_A : instrEqDomB codeA cLc DA = true := by native_decide
theorem noEcallRF : ∀ u, inDom Drc u → cRF.instr u.pc ≠ some .ecall :=
  noEcallDom_sound (by native_decide)

theorem det_of_noEcall {c : Code} {D : Dom} (hne : ∀ u, inDom D u → c.instr u.pc ≠ some .ecall) :
    Core.Det (stepOf c) (inDom D) := by
  intro s a b hin ha hb
  cases ha with
  | exec _ hi _ he =>
    cases hb with
    | exec _ hi' _ he' => rw [hi] at hi'; cases hi'; rw [he] at he'; cases he'; rfl
    | sys _ hi' _ _ => exact absurd hi' (hne s hin)
  | sys _ hi _ _ => exact absurd hi (hne s hin)

/-- A step of `cRcF` in `Drc` is one of `cRF` (it never runs a hole). -/
theorem step_lift {t t' : State} (hin : inDom Drc t) (st : stepOf cRcF t t') : stepOf cRF t t' := by
  rcases drc_split _ hin.1 with h | h
  · exact Person.ConvCompose.step_code (instrEqDom_sound eq_dcq t ⟨h, hin.2⟩) st
  · exfalso
    obtain ⟨i, hi, -⟩ := st.instrOk
    have e := instrEqDom_sound holes t ⟨h, hin.2⟩
    rw [c0_none, hi] at e
    cases e

theorem run_lift {s r : State} (h : Core.Run (stepOf cRcF) (inDom Drc) s r) :
    Core.Run (stepOf cRF) (inDom Drc) s r := by
  induction h with
  | done h => exact .done h
  | step hin st _ ih => exact .step hin (step_lift hin st) ih

/-- A finished run of a piece `c1` in `D1` is a sequence of steps of `c2` in `D2 ⊇ D1` when the two
    agree on `D1`. -/
theorem steps_lift {c1 c2 : Code} {D1 D2 : Dom} (hag : instrEqDomB c1 c2 D1 = true)
    (hsub : ∀ p, D1.mem p → D2.mem p) {a b : State} (r : Core.Run (stepOf c1) (inDom D1) a b) :
    Core.Steps (stepOf c2) (inDom D2) a b := by
  induction r with
  | done _ => exact .refl _
  | step hin st _ ih =>
    exact .step ⟨hsub _ hin.1, hin.2⟩ (Person.ConvCompose.step_code (instrEqDom_sound hag _ hin) st) ih

theorem run_of_steps {c : Code} {D : Dom} {a b e : State} (h : Core.Steps (stepOf c) (inDom D) a b)
    (r : Core.Run (stepOf c) (inDom D) b e) : Core.Run (stepOf c) (inDom D) a e := by
  induction h with
  | refl => exact r
  | step hin st _ ih => exact .step hin st (ih r)

/-! ## The contract and the theorem -/

/-- **The entry contract**: LP64 entry, the call layout, and the fast path's contract when the
    guard holds. -/
def Pre (T : Typed.TokEnv) (s : State) : Prop :=
  Entry Drc ec s ∧ Hyp s ∧ (Guard s → FastPre T s)

/-- **The fallback** (open): from the state the patch hands to `nc_fallback` with the guard
    false (`g`: equal to the original's state after its first instruction `j = stepA s` but for
    `t0..t6` and the 104 bytes below the entry `sp`), the candidate's code (the original's body,
    the fast requant) ends as the original does from `j`. -/
def Fallback : Prop :=
  ∀ s g, Entry Drc ec s → Hyp s → ¬ Guard s → certAlI.obs.Eq (s.setPc eI) g (stepA s) →
    ∀ s', Core.Run (stepOf cLc) (inDom Drc) (stepA s) s' →
      ∃ g', Core.Run (stepOf cRF) (inDom Drc) g g' ∧ Obs s s' g'

theorem ec_mem : (Dc ++ Dq).mem ec := by native_decide

/-- The entry jump of the candidate program. -/
theorem jump_step {s : State} (hpc : s.pc = ec) (hlive : s.exit = none) :
    stepOf cRF s (s.setPc eI) := by
  have hi : cRF.instr s.pc = some (.jal 0 0x80c18#21) := by
    rw [hpc, ← instrEqDom_sound eq_dcq (s.setPc ec) ⟨ec_mem, hlive⟩]
    exact Person.ConvCandBody.hasI_of_check (T := ec) (is := [.jal 0 0x80c18#21]) (by native_decide) 0 (by decide)
  refine .exec hlive hi (Lowered.instrOk_top _ _ (by decide)) ?_
  simp only [exec, Person.ConvRun.setReg_zero, jumpTo, hpc]
  simp only [show ec + (0x80c18#21).signExtend 64 = eI by decide, show aligned eI 4 by decide,
    ite_true]

/-- **ConvPerChannel, function level.** For every entry state meeting the contract `Pre`, every
    finished run of the original is matched by a finished run of the candidate program from the
    same state, ending as the caller observes (`Obs`: LP64 registers, pc, memory outside
    `[sp - 2400, sp)`). Hypotheses: `Heads` (fast path) and `Fallback` (guard false). -/
theorem conv_fn (T : Typed.TokEnv) (heads : Heads T) (fallback : Fallback) :
    ∀ s, Pre T s → ∀ s', Core.Run (stepOf cLc) (inDom Drc) s s' →
      ∃ r', Core.Run (stepOf cRF) (inDom Drc) s r' ∧ Obs s s' r' := by
  intro s ⟨he, hh, hfast⟩ s' run
  by_cases hg : Guard s
  · obtain ⟨-, seg⟩ := fast_same T heads s (hfast hg)
    obtain ⟨r', hr, obs⟩ := seg s' run
    exact ⟨r', run_lift hr, obs⟩
  · -- the original's first instruction
    have hjL : Run codeA DA s (stepA s) := by
      obtain ⟨j', hj'⟩ := runsWith_sound (decArithWith_sound (refutesT_sound
        Person.ConvGuard.certA.table Person.ConvGuard.certA.search)) Person.ConvGuard.runs_A
        (s := s) he.pc he.live (fun h => he.ret (Person.ConvHot.dc_drc _ (Person.ConvHot.da_dc _ h)))
        he.retAligned (fun f hf => by cases hf)
      exact (codeA_run he.pc he.live hj') ▸ hj'
    have stepsA : Core.Steps (stepOf cLc) (inDom Drc) s (stepA s) :=
      steps_lift eq_A (fun p h => Person.ConvHot.dc_drc _ (Person.ConvHot.da_dc _ h))
        (run_iff_core.mp hjL)
    have rest : Core.Run (stepOf cLc) (inDom Drc) (stepA s) s' :=
      Person.ConvHot.run_suffix (det_of_noEcall Person.ConvCodes.hneL)
        (fun u h => ⟨Person.ConvHot.dc_drc _ (Person.ConvHot.da_dc _ h.1), h.2⟩)
        (run_iff_core.mp hjL) run
    -- the candidate: the jump, the patch and the guard (false), the trampoline
    have hrel : RelEntry DI DA (s.setPc eI) :=
      ⟨he.live, fun h => he.ret (Person.ConvHot.dc_drc _ (Person.ConvHot.di_dc _ h)),
        fun h => he.ret (Person.ConvHot.dc_drc _ (Person.ConvHot.da_dc _ h)), he.retAligned⟩
    obtain ⟨g, j, hgI, hjA, hob⟩ := guard_false_img (s.setPc eI) rfl hrel hh hg he.sp he.retAligned
    have hsA : (s.setPc eI).setPc eA = s := by
      cases s; simp only [State.setPc] at he ⊢; rw [← he.pc]; rfl
    rw [hsA] at hjA
    have hj : j = stepA s := codeA_run he.pc he.live hjA
    subst hj
    obtain ⟨g', hg', obs⟩ := fallback s g he hh hg hob s' rest
    have stepsI : Core.Steps (stepOf cRF) (inDom Drc) (s.setPc eI) g :=
      steps_lift eq_I (fun p h => Person.ConvHot.dc_drc _ (Person.ConvHot.di_dc _ h))
        (run_iff_core.mp hgI)
    have hin : inDom Drc s := ⟨by rw [he.pc]; exact Person.ConvHot.dc_drc _ Person.ConvHot.ec_dc, he.live⟩
    exact ⟨g', .step hin (jump_step he.pc he.live) (run_of_steps stepsI hg'), obs⟩

#print axioms conv_fn

end Person.ConvFn
