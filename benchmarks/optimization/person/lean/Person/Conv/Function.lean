import Person.Conv.Fallback.FastRequant
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # ConvPerChannel at the function level, both branches

`conv_fn` (person's image, the fast requant at `0x8dbf4`: `cRF`) and `conv_fn_obj` (the `.o`
linked against the original requant: `cRFL`): from every entry state meeting the contract
`Pre`, every finished run of the original is matched by a finished run of the candidate from the
same state, the ends agreeing as an LP64 caller observes (`Obs`: `x0`, `ra`, `sp`, `gp`, `tp`,
`s0..s11`, the pc, and memory outside the 2400 bytes below the entry `sp`).

The contract (`Pre`): the LP64 entry (`Entry`), the call layout the guard reads (`Hyp`), and,
when the guard holds, the fast path's contract (`FastPre`: the original's typed precondition with
the buffers outside the candidate's stack zone, `sp` bounds, and the per-channel shifts in
`[-31, 31]`). No placement order of the arrays is assumed (none holds for person's calls).

The guard-false branch is B's `fallback_fast` / `fallback_orig` (the original's body in
lockstep); the raw `x0` slot it needs is supplied here (`hand_over`: no step writes `x0`).

Remaining named hypotheses:
- `Heads T` (fast path): the two preludes reach the loop nest's rank-zero cut with a common
  `w0` (`Person.ConvFn.Heads`). Open on the disjoint route (see the issue text in the log).
- `RetLeaves s` (guard false): the original's `ret` at `0x8d4c4` leaves the function's code.
- `RqPre T s` (guard false, `conv_fn` only): requant's precondition (a0, a1 int32, a2 in
  `[-31, 31]`) at each requant call of the original's run, for the fast requant's
  `region_equiv`.
- `conv_fn_obj` only: `FastObj T`, the fast path for `cRFL`. `fast_same` is proved for the fast
  requant (`cRcF`); with the original requant at `0x8dbf4` it is not carried over yet. -/

set_option maxRecDepth 100000

namespace Person.ConvFn
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context NoCompiler.Deployment.RV64
open NoCompiler.Machine NoCompiler.Rel.Replacement
open Person.ConvHot (Drc ec Dc Dq)
open Person.Conv.FinalImage (cLc cRcF)
open Person.ConvGuard (codeI DI eI codeA DA eA certAlI guard_false_img stepA codeA_run Hyp Guard)
open Person.Conv.Code (instrEqDomB instrEqDom_sound)

private theorem no_ecall_at {c : Code} {D : Dom} (h : noEcallDomB c D = true) :
    ∀ u : State, D.mem u.pc → c.instr u.pc ≠ some .ecall :=
  fun u hm => noEcallDom_sound h { u with exit := none } ⟨hm, rfl⟩

/-- **The guard-false hand-over**, for any candidate code `c` holding the entry jump and the
    patch: the candidate reaches `g`, which `certAlI` relates to the original's state after its
    first instruction, with the same raw `x0`; the original's run continues from there. -/
theorem hand_over {c : Code} (eqI : instrEqDomB codeI c DI = true)
    (jal : c.instr ec = some (.jal 0 0x80c18#21))
    {s : State} (he : Entry Drc ec s) (hh : Hyp s) (hg : ¬ Guard s) :
    ∃ g, Core.Steps (stepOf c) (inDom Drc) s g ∧ certAlI.obs.Eq (s.setPc eI) g (stepA s) ∧
      g.regs 0 = (stepA s).regs 0 ∧
      ∀ s', Core.Run (stepOf cLc) (inDom Drc) s s' → Core.Run (stepOf cLc) (inDom Drc) (stepA s) s' := by
  have hjL : Run codeA DA s (stepA s) := by
    obtain ⟨j', hj'⟩ := runsWith_sound (decArithWith_sound (refutesT_sound
      Person.ConvGuard.certA.table Person.ConvGuard.certA.search)) Person.ConvGuard.runs_A
      (s := s) he.pc he.live (fun h => he.ret (Person.ConvHot.dc_drc _ (Person.ConvHot.da_dc _ h)))
      he.retAligned (fun f hf => by cases hf)
    exact (codeA_run he.pc he.live hj') ▸ hj'
  have stepsA : Core.Steps (stepOf cLc) (inDom Drc) s (stepA s) :=
    steps_lift eq_A (fun p h => Person.ConvHot.dc_drc _ (Person.ConvHot.da_dc _ h))
      (run_iff_core.mp hjL)
  have hrel : RelEntry DI DA (s.setPc eI) :=
    ⟨he.live, fun h => he.ret (Person.ConvHot.dc_drc _ (Person.ConvHot.di_dc _ h)),
      fun h => he.ret (Person.ConvHot.dc_drc _ (Person.ConvHot.da_dc _ h)), he.retAligned⟩
  obtain ⟨g, j, hgI, hjA, hob⟩ := guard_false_img (s.setPc eI) rfl hrel hh hg he.sp he.retAligned
  have hsA : (s.setPc eI).setPc eA = s := by
    have hpc : s.pc = eA := he.pc
    cases s
    simp only [NoCompiler.ISA.RV64.State.setPc] at hpc ⊢
    rw [hpc]
  rw [hsA] at hjA
  have hj : j = stepA s := codeA_run he.pc he.live hjA
  subst hj
  have zero : g.regs 0 = (stepA s).regs 0 := by
    rw [run_regs0 (no_ecall_at (by native_decide)) hgI, run_regs0 (no_ecall_at (by native_decide)) hjA]
    rfl
  have stepsI : Core.Steps (stepOf c) (inDom Drc) (s.setPc eI) g :=
    steps_lift eqI (fun p h => Person.ConvHot.dc_drc _ (Person.ConvHot.di_dc _ h))
      (run_iff_core.mp hgI)
  have hin : inDom Drc s := ⟨by rw [he.pc]; exact Person.ConvHot.dc_drc _ Person.ConvHot.ec_dc, he.live⟩
  exact ⟨g, .step hin (Person.Conv.Candidate.jump_step jal he.pc he.live) stepsI, hob, zero,
    fun s' run => Person.Conv.Compose.run_suffix
      (Person.Conv.Candidate.det_of_noEcall Person.Conv.Code.hneL) stepsA run⟩

/-- **ConvPerChannel, function level, person's image** (`cRF`: the fast requant). Hypotheses:
    `Heads T`, and per entry `RetLeaves s` and `RqPre T s` (see the module comment). -/
theorem conv_fn (T : Typed.TokEnv) (heads : Heads T) :
    ∀ s, Pre T s → RetLeaves s → RqPre T s →
      ∀ s', Core.Run (stepOf cLc) (inDom Drc) s s' →
        ∃ r', Core.Run (stepOf cRF) (inDom Drc) s r' ∧ Obs s s' r' := by
  intro s ⟨he, hh, hfast⟩ hret hrq s' run
  by_cases hg : Guard s
  · obtain ⟨r', hr, obs⟩ := fast_same T heads s (hfast hg) s' run
    exact ⟨r', run_lift hr, obs⟩
  · obtain ⟨g, toG, hob, zero, rest⟩ := hand_over eq_I jal_at_ecF he hh hg
    obtain ⟨g', hg', obs⟩ := fallback_fast T s g he hob zero hret hrq s' (rest s' run)
    exact ⟨g', run_of_steps toG hg', obs⟩

/-- The fast path for the `.o` linked against the original requant (`cRFL`): open (see the
    module comment). -/
def FastObj (T : Typed.TokEnv) : Prop :=
  ∀ s, FastPre T s → ∀ s', Core.Run (stepOf cLc) (inDom Drc) s s' →
    ∃ r', Core.Run (stepOf cRFL) (inDom Drc) s r' ∧ Obs s s' r'

theorem jal_at_ecL : cRFL.instr ec = some (.jal 0 0x80c18#21) := by
  have e := instrEqDom_sound cRFL_cRF (⟨fun _ => 0, ec, fun _ => 0, [], none⟩ : State)
    ⟨by native_decide, rfl⟩
  exact e ▸ jal_at_ecF

theorem eq_IL : instrEqDomB codeI cRFL DI = true := by native_decide

/-- **ConvPerChannel, function level, the `.o` with the original requant** (`cRFL`). Hypotheses:
    `FastObj T` and per entry `RetLeaves s`. -/
theorem conv_fn_obj (T : Typed.TokEnv) (fast : FastObj T) :
    ∀ s, Pre T s → RetLeaves s →
      ∀ s', Core.Run (stepOf cLc) (inDom Drc) s s' →
        ∃ r', Core.Run (stepOf cRFL) (inDom Drc) s r' ∧ Obs s s' r' := by
  intro s ⟨he, hh, hfast⟩ hret s' run
  by_cases hg : Guard s
  · exact fast s (hfast hg) s' run
  · obtain ⟨g, toG, hob, zero, rest⟩ := hand_over eq_IL jal_at_ecL he hh hg
    obtain ⟨g', hg', obs⟩ := fallback_orig s g he hob zero hret s' (rest s' run)
    exact ⟨g', run_of_steps toG hg', obs⟩

#print axioms conv_fn
#print axioms conv_fn_obj

end Person.ConvFn
