import Person.Requant.Full
import Person.Generated.Scan.Checks

/-!
# The stronger option: person's image scans by the kernel

The default theorem (`Person.Requant.Full.person_l4_fast_full`, target `Person.Targets.Function`) takes the
scans of the two images as hypotheses checked by the tool, for a dead map `K`, jumps `J` and call
sites `C`. This module (`lake build Person.Targets.Scans`, ~10 min: the CFI scan walks the whole text, the
dead map's scan follows ~1,100 pcs) checks them in the kernel for person's `deadK`, `jumpsX` and
`callSites`, and gives the theorem without them.
-/

namespace Person.Requant.FullKernel
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context NoCompiler.Deployment.RV64
open NoCompiler.Deployment.RV64.Elf
open Person.Program.Original (imgL)
open Person.L4Fast (imgR)
open Person.RqFastL4 (fnL obsV)
open Person.Generated.Scan.Dead (deadK jumpsX)
open Person.Generated.Scan.Hyps (callSites)

theorem scan2_all {f : Word → Bool} (h : ∀ x, f x = true) : ∀ (pc : Word) (n : Nat), scan2 f pc n = true
  | _, 0 => rfl
  | pc, n + 1 => by simp only [scan2, h, scan2_all h, Bool.and_self]

theorem D_eq : regionDL fnL [] = [(0x8dbf4, 140)] := Person.L4Fast.region_eq

theorem hscan : scan2 (cfiOk imgL.fetch (regionDL fnL []) 0) 0x8341c 0x2cba6 = true :=
  scan2_all Person.Generated.Scan.Cfi.scan_strict _ _

theorem hreg : scan4 (regionOk imgL.fetch (regionDL fnL []) fnL.entry) fnL.entry 35 = true := by
  rw [Person.Program.Original.fetchL, D_eq]; exact Person.Generated.Scan.Hyps.region_scan

theorem hcalls : callSites.all (callOk imgL.fetch (regionDL fnL [])) = true := by
  rw [Person.Program.Original.fetchL, D_eq]; exact Person.Generated.Scan.Hyps.calls_all

theorem hnoEcall : scan2 (noEcall imgL.fetch) fnL.entry 70 = true := by
  rw [Person.Program.Original.fetchL]; exact Person.Generated.Scan.Hyps.noEcall_scan

theorem hexits : scan4 (exitOk imgL.fetch (regionDL fnL []) deadK obsV) fnL.entry 35 = true := by
  rw [Person.Program.Original.fetchL, D_eq]; exact Person.Generated.Scan.Checks.exit_scan

theorem hdeadEc : deadK.all (fun p => noEcall imgL.fetch p.1) = true := by
  rw [Person.Program.Original.fetchL]; exact Person.Generated.Scan.Checks.ec_all

theorem dead_ok : deadOkXE imgL.fetch (regionDL fnL []) deadK jumpsX = true := by
  rw [Person.Program.Original.fetchL, D_eq]
  exact Person.Generated.Scan.Dead.dead_scan

theorem in_ok : regionInOk imgR.fetch (regionDL fnL []) deadK obsV = true := by
  rw [Person.L4Fast.fetchR, D_eq]
  exact Person.Generated.Scan.Dead.in_scan

/-- `person_l4_fast_full` for person's dead map, jumps and call sites, its tool-checked scans
    checked by the kernel. -/
theorem person_l4_fast_full_kernel :
    type_of% (Person.Requant.Full.person_l4_fast_full deadK jumpsX callSites
      hscan hreg hcalls hnoEcall hexits Person.Generated.Scan.Checks.ret_ok hdeadEc dead_ok in_ok) :=
  Person.Requant.Full.person_l4_fast_full deadK jumpsX callSites
    hscan hreg hcalls hnoEcall hexits Person.Generated.Scan.Checks.ret_ok hdeadEc dead_ok in_ok

/-- `person_l4_fast_target` (no H-safe, H-term; H-miss stated as itself) for person's dead map,
    jumps and call sites, its tool-checked scans checked by the kernel. -/
theorem person_l4_fast_target_kernel :
    type_of% (Person.Requant.Full.person_l4_fast_target deadK jumpsX callSites
      hscan hreg hcalls hnoEcall hexits Person.Generated.Scan.Checks.ret_ok hdeadEc dead_ok in_ok) :=
  Person.Requant.Full.person_l4_fast_target deadK jumpsX callSites
    hscan hreg hcalls hnoEcall hexits Person.Generated.Scan.Checks.ret_ok hdeadEc dead_ok in_ok

end Person.Requant.FullKernel

#print axioms Person.Requant.FullKernel.person_l4_fast_full_kernel
#print axioms Person.Requant.FullKernel.person_l4_fast_target_kernel
