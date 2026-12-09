import PersonScan.Final
import Person.ConvHotGen.HotScansQ
import NoCompiler.Rel.Replacement.Mixed.RetIn
import Person.ConvHotImg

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

namespace PersonScan.RqHot
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixedElf

/-- requant's observed registers under the hot map: those live at its return sites (`a0`, `ra`,
    `sp`, `gp`, `tp`, `s0`–`s11`). The temporaries `t0`–`t6`, which the region proof also
    observes (`obsV`), are dead there and may differ at its entry (conv's candidate). -/
def obsVq : RV64MixedLower.Reg → Bool :=
  obsOf [10, 1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

theorem obsVq_le : ∀ r, obsVq r = true → Person.RqFastL4.obsV r = true := by
  intro r
  cases r with
  | none => intro _; rfl
  | some x => revert x; decide

theorem exit_scan : scan4 (exitOk (fetchG Person.Orig.getL 0x8341c) [(0x8dbf4, 140)]
    Person.ConvHotGen.HotScansQ.K obsVq) 0x8dbf4 35 = true := by
  decide +kernel

theorem ret_ok : retOk Person.ConvHotGen.HotScansQ.K obsVq
    PersonScan.Hyps.callSites = true := by
  native_decide

/-- The candidate requant's own dead map: entered with conv's dead registers at requant's
    entry, each instruction's destination no longer dead (`deadx::region_map_ret`). -/
def Kc : DeadMap := [(0x8dbf4, [5, 6, 7, 13, 14, 15, 16, 17, 28, 29, 30, 31]), (0x8dbf8, [5, 6, 7, 14, 15, 16, 17, 28, 29, 30, 31]), (0x8dbfc, [5, 6, 7, 14, 15, 16, 28, 29, 30, 31]), (0x8dc00, [5, 6, 7, 14, 15, 16, 28, 29, 30, 31]), (0x8dc04, [5, 6, 7, 14, 15, 16, 28, 29, 30, 31]), (0x8dc08, [5, 6, 7, 14, 15, 16, 28, 29, 30, 31]), (0x8dc0c, [5, 6, 7, 14, 16, 28, 29, 30, 31]), (0x8dc10, [5, 6, 7, 16, 28, 29, 30, 31]), (0x8dc14, [5, 6, 7, 16, 28, 29, 30, 31]), (0x8dc18, [5, 6, 7, 16, 28, 29, 30, 31]), (0x8dc1c, [5, 6, 7, 16, 28, 29, 30, 31]), (0x8dc20, [5, 6, 7, 16, 28, 29, 30, 31]), (0x8dc24, [5, 6, 7, 16, 28, 29, 30, 31]), (0x8dc28, [5, 6, 7, 16, 28, 29, 30, 31]), (0x8dc2c, [5, 6, 7, 28, 29, 30, 31]), (0x8dc30, [5, 6, 7, 28, 29, 30, 31]), (0x8dc34, [5, 6, 7, 28, 29, 30, 31]), (0x8dc38, [5, 6, 7, 28, 29, 30, 31]), (0x8dc3c, [5, 6, 7, 28, 29, 30, 31])]

theorem kc_le : ∀ r, vAt Kc 0x8dbf4 r = true → vAt Person.ConvHotGen.HotScansQ.K 0x8dbf4 r = true := by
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

/-- A fast requant call satisfying its entry contract finishes in the final image. -/
theorem requant_exec {E : SysEnv} {s : RV64Mixed.State} (T : Typed.TokEnv)
    (entry : Entry (regionDL Person.RqFastL4.fnL []) Person.RqFastL4.fnL.entry s.integer)
    (pre : sigPreRdV Person.RqFastL4.fnL Person.RqFastL4.fnR T (fun _ => False) s.integer) :
    Core.Exec (stepM E Person.ConvHot.imgR)
      (fun u => inDom (regionDL Person.RqFastL4.fnL []) u.integer) (fun _ => True) s := by
  obtain ⟨total, matchRun⟩ := Person.RqFastL4.region_equiv T _ _ _ entry pre
    (agm_iff.mp (agm_refl (fun _ => False) s)).1
  obtain ⟨l, runL, _⟩ := total.run
  obtain ⟨r, runR, _⟩ := matchRun l runL
  have h := run_lift (E := E) Person.ConvHot.bindRqR s runR
  exact h.exec (stepM_det E Person.ConvHot.imgR _) trivial

end PersonScan.RqHot
