import Person.Requant.FullKernel
import Person.Generated.HotPatch.ScansRequant
import NoCompiler.Deployment.RV64.ControlFlow.RetIn
import Person.Program.Replacement.HotImage
import Person.Requant.Equal
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-!
# requant under the hot patch's dead map

The one-shot conv + requant theorem (`Person.ConvHot.conv_hot_imageW`) uses the hot patch's dead
map `HotScansQ.K` for requant too (requant's return sites seeded with a1–a7 dead). Its requant scans against that map, checked by the kernel:
requant's static exits keep the observed registers (`exit_scan`), so do the return sites of its
18 call sites (`ret_ok`, `native_decide`: lookups in the 1322-entry map), and the candidate
requant's words agree with the map up to its `ret` (`in_scan`, `regionInOkR`) and keep `ra`
(`reg_scan`).
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Person.Requant.Hot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64 NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.Deployment.RV64.Elf

/-- requant's observed registers under the hot map: those live at its return sites (`a0`, `ra`,
    `sp`, `gp`, `tp`, `s0`–`s11`). The temporaries `t0`–`t6`, which the region proof also
    observes (`obsV`), are dead there and may differ at its entry (conv's candidate). -/
def obsVq : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool :=
  obsOf [10, 1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

theorem obsVq_le : ∀ r, obsVq r = true → Person.RqFastL4.obsV r = true := by
  intro r
  cases r with
  | none => intro _; rfl
  | some x => revert x; decide

theorem exit_scan : scan4 (exitOk (fetchG Person.Program.Original.getL 0x8341c) [(0x8dbf4, 140)]
    Person.Generated.HotPatch.ScansRequant.K obsVq) 0x8dbf4 35 = true := by
  decide +kernel

theorem ret_ok : retOk Person.Generated.HotPatch.ScansRequant.K obsVq
    Person.Generated.Scan.Hyps.callSites = true := by
  native_decide

/-- The candidate requant's own dead map: entered with conv's dead registers at requant's
    entry, each instruction's destination no longer dead (`deadx::region_map_ret`). -/
def Kc : DeadMap := [(0x8dbf4, [5, 6, 7, 13, 14, 15, 16, 17, 28, 29, 30, 31]), (0x8dbf8, [5, 6, 7, 14, 15, 16, 17, 28, 29, 30, 31]), (0x8dbfc, [5, 6, 7, 14, 15, 16, 28, 29, 30, 31]), (0x8dc00, [5, 6, 7, 14, 15, 16, 28, 29, 30, 31]), (0x8dc04, [5, 6, 7, 14, 15, 16, 28, 29, 30, 31]), (0x8dc08, [5, 6, 7, 14, 15, 16, 28, 29, 30, 31]), (0x8dc0c, [5, 6, 7, 14, 16, 28, 29, 30, 31]), (0x8dc10, [5, 6, 7, 16, 28, 29, 30, 31]), (0x8dc14, [5, 6, 7, 16, 28, 29, 30, 31]), (0x8dc18, [5, 6, 7, 16, 28, 29, 30, 31]), (0x8dc1c, [5, 6, 7, 16, 28, 29, 30, 31]), (0x8dc20, [5, 6, 7, 16, 28, 29, 30, 31]), (0x8dc24, [5, 6, 7, 16, 28, 29, 30, 31]), (0x8dc28, [5, 6, 7, 16, 28, 29, 30, 31]), (0x8dc2c, [5, 6, 7, 28, 29, 30, 31]), (0x8dc30, [5, 6, 7, 28, 29, 30, 31]), (0x8dc34, [5, 6, 7, 28, 29, 30, 31]), (0x8dc38, [5, 6, 7, 28, 29, 30, 31]), (0x8dc3c, [5, 6, 7, 28, 29, 30, 31])]

theorem kc_le : ∀ r, vAt Kc 0x8dbf4 r = true → vAt Person.Generated.HotPatch.ScansRequant.K 0x8dbf4 r = true := by
  intro r
  cases r with
  | none => intro _; rfl
  | some x => revert x; native_decide

theorem in_scan : regionInOkR (fetchG Person.ConvHot.getR 0x8341c) [(0x8dbf4, 140)]
    Kc obsVq = true := by
  decide +kernel

/-- The candidate requant's 35 words keep `ra` and `sp`, and reach in-region targets only at
    4-aligned offsets (so its `ret` leaves to the entry's `ra`). -/
theorem reg_scan : scan4 (regionOk (fetchG Person.ConvHot.getR 0x8341c) [(0x8dbf4, 140)] 0x8dbf4)
    0x8dbf4 35 = true := by
  decide +kernel

open Person.RqContract in
/-- A fast requant call in the final image returns the original's result,
    preserving memory. Its argument bounds are the original signature's precondition. -/
theorem requant_exec {E : SysEnv} {s : NoCompiler.ISA.RV64.Mixed.State} (T : Typed.TokEnv)
    (entry : Entry (regionDL Person.RqFastL4.fnL []) Person.RqFastL4.fnL.entry s.integer)
    (pre : PreW (s.integer.reg 10) (s.integer.reg 11) (s.integer.reg 12)) :
    Core.Exec (stepM E Person.ConvHot.imgR)
      (fun t => inDom (regionDL Person.RqFastL4.fnL []) t.integer)
      (fun t => t.integer.pc = s.integer.reg 1 ∧ t.integer.exit = none ∧
        t.integer.mem = s.integer.mem ∧
        t.integer.reg 10 = uL 0 (s.integer.reg 10) (s.integer.reg 11) (s.integer.reg 12) ∧
        ∀ q : NoCompiler.Reg, q.val ∉ [10, 12, 13, 14, 15, 16, 17] →
          t.integer.reg q = s.integer.reg q) s := by
  have typed : sigPreRdV Person.RqFastL4.fnL Person.RqFastL4.fnR T (fun _ => False) s.integer :=
    ⟨(_, _), pre_at T s.integer pre, fun _ _ h => h⟩
  obtain ⟨total, matchRun⟩ := Person.RqFastL4.region_equiv T _ _ _ entry typed
    (agm_iff.mp (agm_refl (fun _ => False) s)).1
  obtain ⟨l, runL, _⟩ := total.run
  obtain ⟨r, runR, _⟩ := matchRun l runL
  obtain ⟨Pr, preR, _, semR⟩ := rqR0_sem
  let env : Env := ⟨fun i => Rel.regN s.integer i, fun _ _ => 0, fun _ _ => 0, u⟩
  have retOk : (NoCompiler.ISA.RV64.Rel.Lowered.machU u).retOk ((NoCompiler.ISA.RV64.Rel.Lowered.machU u).reg s.integer 1) := entry.retAligned
  obtain ⟨nr, hnr⟩ := Core.Run.toN runR
  rw [regionD] at hnr
  obtain ⟨v, _, suffix, _, _, pc, live, regs, _, mem, _⟩ :=
    semR s.integer r nr entry.pc entry.live retOk (preR env (.var 10) (.var 11) (.var 12) rfl) hnr
  have hend : r = v := runN_out suffix (by
    rw [show v.pc = s.integer.reg 1 from pc, ← regionD]
    exact entry.ret)
  have result : v.reg 10 = uR 110 (s.integer.reg 10) (s.integer.reg 11) (s.integer.reg 12) := by
    have h := regs 10 (by decide)
    change v.reg 10 = u 110 (s.integer.reg 10) (s.integer.reg 11) (s.integer.reg 12) at h
    simpa only [u, show ¬ (110 < 6) by decide, if_false] using h
  have frame (q : NoCompiler.Reg) (keep : q.val ∉ [10, 12, 13, 14, 15, 16, 17]) :
      v.reg q = s.integer.reg q := by
    have h := regs q.val q.isLt
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at keep
    obtain ⟨h10, h12, h13, h14, h15, h16, h17⟩ := keep
    change Rel.regN v q.val = (match callR0.outs.lookup q.val with
      | some k => u k (s.integer.reg 10) (s.integer.reg 11) (s.integer.reg 12)
      | none => Rel.regN s.integer q.val) at h
    simpa [callR0, List.lookup, Rel.regN, q.isLt,
      beq_eq_false_iff_ne.mpr h10, beq_eq_false_iff_ne.mpr h12, beq_eq_false_iff_ne.mpr h13,
      beq_eq_false_iff_ne.mpr h14, beq_eq_false_iff_ne.mpr h15, beq_eq_false_iff_ne.mpr h16,
      beq_eq_false_iff_ne.mpr h17] using h
  subst r
  have h := run_lift (E := E) Person.ConvHot.bindRqR s runR
  exact h.exec (stepM_det E Person.ConvHot.imgR _) ⟨pc, live, mem, result.trans (rq_eq T pre), frame⟩

end Person.Requant.Hot
