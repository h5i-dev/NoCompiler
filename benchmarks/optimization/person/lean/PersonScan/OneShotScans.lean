import PersonScan.OneShotElf
import NoCompiler.Rel.Replacement.Mixed.DeadScanO

/-!
# The one-shot theorem's dead-map and stack-map scans

The scans `conv_rq_elf` takes from the tool (`HotScansQ`'s maps over the original's image),
checked here: the stack map (the dead map: `PersonScan.OneShotDead`); and the maps at conv's entry and resume pc.
-/
namespace PersonScan.OneShotScans
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixedElf
open Person.Orig (imgL getL)
open Person.ConvHot (Dc Dq ec)
open Person.ConvHotGen.HotScansQ (K S Xd Xr Xj)

theorem stack_scan : stackOk (fetchG Person.Orig.getL 0x8341c) Dc K S Xr Xj = true := by
  rw [stackOk_eq]; decide +kernel

theorem hstack : stackOk imgL.fetch Dc K S Xr Xj = true := by
  rw [Person.Orig.fetchL]; exact stack_scan

theorem hK0 : K.lookup ec = none := by native_decide
theorem hS0 : S.lookup ec = none := by native_decide

theorem hK1 : ∀ x : NoCompiler.Reg, x ≠ 0 → vAt K 0x8d3ec#64 (some x) = true →
    x ∈ Person.ConvGuard.certAlI.outs := by
  native_decide

end PersonScan.OneShotScans
