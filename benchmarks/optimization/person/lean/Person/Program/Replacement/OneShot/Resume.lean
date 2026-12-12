import Person.Generated.Scan.Cfi
import Person.Program.Replacement.OneShot.NoEcall
import NoCompiler.Deployment.RV64.DynamicEntry

namespace Person.Program.Replacement.OneShot.Resume
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open NoCompiler.ISA.RV64.Rel.Replacement.Context (regionDL)
open Person.Program.Original (getL imgL)
open Person.ConvHot (Dc)
open Person.RqFastL4 (fnL)

private theorem rq_scan :
    scan2 (noEcall (fetchG getL 0x8341c)) 0x8dbf0 70 = true := by decide +kernel

private theorem jump_scan :
    scan2 (noEcall (fetchG getL 0x8341c)) 0x8d3e4 2 = true := by decide +kernel

private theorem seg_scan :
    scan2 (noEcall (fetchG getL 0x8341c)) 0x10dffc 0x312 = true := by decide +kernel

private theorem noEcall_odd {pc : Word} (ha : ¬ aligned pc 2) :
    noEcall (fetchG getL 0x8341c) pc = true := noEcall_fetchG_odd ha

theorem rq : ∀ pc, (regionDL fnL []).mem pc → noEcall imgL.fetch (pc - 4) = true := by
  intro pc hm
  rw [Person.Generated.Scan.Cfi.regD] at hm
  rw [Person.Program.Original.fetchL]
  refine scan2_region (len := 140) rq_scan (by decide) (by decide) (fun _ => noEcall_odd) (pc - 4) ?_
  rw [dom_mem_single] at hm ⊢
  rwa [show pc - 4 - 0x8dbf0 = pc - 0x8dbf4 by bv_omega]

theorem conv : ∀ pc, Dc.mem pc → noEcall imgL.fetch (pc - 4) = true := by
  intro pc hm
  rw [Person.Program.Original.fetchL]
  have h : Machine.Dom.mem ([(0x8d3e8, 4)] ++ [(0x10e000, 0x624)] : Machine.Dom 64) pc := hm
  rcases NoCompiler.Deployment.RV64.OutOfPlace.dom_mem_append.mp h with h | h
  · refine scan2_region (len := 4) jump_scan (by decide) (by decide) (fun _ => noEcall_odd) (pc - 4) ?_
    rw [dom_mem_single] at h ⊢
    rwa [show pc - 4 - 0x8d3e4 = pc - 0x8d3e8 by bv_omega]
  · refine scan2_region (len := 0x624) seg_scan (by decide) (by decide) (fun _ => noEcall_odd) (pc - 4) ?_
    rw [dom_mem_single] at h ⊢
    rwa [show pc - 4 - 0x10dffc = pc - 0x10e000 by bv_omega]

end Person.Program.Replacement.OneShot.Resume
