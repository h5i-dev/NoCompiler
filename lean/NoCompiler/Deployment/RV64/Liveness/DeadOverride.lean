import NoCompiler.Deployment.RV64.Liveness.Dead

/-! A dead map given as another map with some entries replaced (generated scans of a variant that
    differs from a base scan at a few pcs). -/

namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel

/-- `K` with the registers at the pcs listed in `ov` replaced; pcs not in `K` are ignored. -/
def DeadMap.override (K : DeadMap) (ov : DeadMap) : DeadMap :=
  K.map fun (pc, rs) => (pc, (ov.lookup pc).getD rs)

example : DeadMap.override [(0x10, [5, 6]), (0x14, [7])] [(0x14, [8]), (0x18, [9])] =
    [(0x10, [5, 6]), (0x14, [8])] := by decide

end NoCompiler.Deployment.RV64
