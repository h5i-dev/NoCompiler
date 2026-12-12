import Person.Program.Replacement.OneShot.Elf
import NoCompiler.Deployment.RV64.Liveness.DeadScanO

/-!
# The one-shot theorem's dead-map and stack-map scans

The scans `conv_rq_elf` takes from the tool (`HotScansQ`'s maps over the original's image),
checked here: the stack map (the dead map: `Person.Program.Replacement.OneShot.Dead`); and the maps at conv's entry and resume pc.
-/
namespace Person.Program.Replacement.OneShot.Scans
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64 NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.Deployment.RV64.Elf
open Person.Program.Original (imgL getL)
open Person.ConvHot (Dc Dq ec)
open Person.Generated.HotPatch.ScansRequant (K S Xd Xr Xj)

theorem stack_scan : stackOk (fetchG Person.Program.Original.getL 0x8341c) Dc K S Xr Xj = true := by
  rw [stackOk_eq]; decide +kernel

theorem hstack : stackOk imgL.fetch Dc K S Xr Xj = true := by
  rw [Person.Program.Original.fetchL]; exact stack_scan

theorem hK0 : K.lookup ec = none := by native_decide
theorem hS0 : S.lookup ec = none := by native_decide

theorem hK1 : ∀ x : NoCompiler.Reg, x ≠ 0 → vAt K 0x8d3ec#64 (some x) = true →
    x ∈ Person.ConvGuard.certAlI.outs := by
  native_decide

private theorem stack_noEcall :
    S.all (fun p => noEcall (fetchG getL 0x8341c) p.1) = true := by
  decide +kernel

theorem hss {E : SysEnv} {s0 : NoCompiler.ISA.RV64.Mixed.State} {foot : NoCompiler.ISA.RV64.State → Word → Prop} :
    SysStackHyp E imgL fullDom s0 foot S := by
  intro l _ _ hecall
  have hs : S.lookup l.integer.pc = none := by
    cases h : S.lookup l.integer.pc with
    | none => rfl
    | some win =>
      have hno := List.all_eq_true.mp stack_noEcall _ (lookup_memS h)
      rw [Person.Program.Original.fetchL] at hecall
      simp only [noEcall, bne_iff_ne] at hno
      exact (hno hecall).elim
  rw [wAt_none hs]
  exact ⟨fun _ _ => inWin_nil, fun _ hw => (inWin_nil hw).elim⟩

end Person.Program.Replacement.OneShot.Scans
