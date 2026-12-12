import NoCompiler.Rel.Replacement.Checker.Adapter
import NoCompiler.Rel.Replacement.Checker.Gen
import NoCompiler.Rel.Replacement.Checker.GenAArch64
import NoCompiler.Rel.Replacement.Composition.Congr
import NoCompiler.Rel.Replacement.Composition.CongrRV64
import NoCompiler.Rel.Replacement.Composition.L3
import NoCompiler.Rel.Replacement.Composition.Safe
import NoCompiler.Rel.Replacement.Composition.SafeRV64
import NoCompiler.Rel.Replacement.Context
import NoCompiler.Rel.Replacement.Context.AArch64
import NoCompiler.Rel.Replacement.Context.RV64
import NoCompiler.Rel.Replacement.Context.Seg
import NoCompiler.Rel.Replacement.Mixed
import NoCompiler.Rel.Replacement.Mixed.AArch64
import NoCompiler.Rel.Replacement.Mixed.Elf.AArch64
import NoCompiler.Rel.Replacement.Mixed.AArch64Scan
import NoCompiler.Rel.Replacement.Mixed.Patch.OutOfPlace
import NoCompiler.Rel.Replacement.Mixed.Patch.HotPatchDead
import NoCompiler.Rel.Replacement.Mixed.Patch.NewSegment
import NoCompiler.Rel.Replacement.Mixed.Liveness.DeadRegion
import NoCompiler.Rel.Replacement.Mixed.Liveness.DeadRegionW
import NoCompiler.Rel.Replacement.Mixed.Liveness.WinScan
import NoCompiler.Deployment.Linux.RV64.SysE
import NoCompiler.Rel.Replacement.Mixed.ControlFlow.RetIn
import NoCompiler.Rel.Replacement.Mixed.RegionMono
import NoCompiler.Rel.Replacement.Mixed.Liveness.DeadScanO
import NoCompiler.Rel.Replacement.Mixed.ControlFlow.NoReenter
import NoCompiler.Rel.Replacement.Mixed.Address.Basic
import NoCompiler.Rel.Replacement.Mixed.ControlFlow.Cfi
import NoCompiler.Rel.Replacement.Mixed.Liveness.Dead
import NoCompiler.Rel.Replacement.Mixed.Liveness.DeadStack
import NoCompiler.Rel.Replacement.Mixed.Liveness.DeadStackStart
import NoCompiler.Rel.Replacement.Mixed.Liveness.DeadStackScan
import NoCompiler.Rel.Replacement.Mixed.Patch.OutOfPlaceZone
import NoCompiler.Rel.Replacement.Mixed.Liveness.DeadX
import NoCompiler.Rel.Replacement.Mixed.Liveness.DeadEntry
import NoCompiler.Rel.Replacement.Mixed.Liveness.DeadHand
import NoCompiler.Rel.Replacement.Mixed.Instance
import NoCompiler.Rel.Replacement.Mixed.Elf.DefBinary
import NoCompiler.Rel.Replacement.Mixed.Elf.Basic
import NoCompiler.Rel.Replacement.Mixed.Entry
import NoCompiler.Rel.Replacement.Mixed.Generic
import NoCompiler.Rel.Replacement.Mixed.Patch.L4
import NoCompiler.Rel.Replacement.Mixed.Miss
import NoCompiler.Rel.Replacement.Mixed.Multi
import NoCompiler.Rel.Replacement.Mixed.Elf.Multi
import NoCompiler.Rel.Replacement.Mixed.Safe
import NoCompiler.Rel.Replacement.Mixed.Scan
import NoCompiler.Rel.Replacement.Mixed.ControlFlow.Sites
import NoCompiler.Rel.Replacement.Mixed.Sys
import NoCompiler.Rel.Replacement.Mixed.Thumb
import NoCompiler.Rel.Replacement.RV64.InPlace
import NoCompiler.Rel.Replacement.RV64.Untyped
import NoCompiler.Rel.Replacement.Spec

/-!
`NoCompiler.Rel.Replacement`: replacement of code regions (docs/specification/replacement.md): the
meaning (`Rel.Replacement.Spec`), composition (L3), the context checker, the mixed-machine
whole-program results and their checker adapters.
-/
