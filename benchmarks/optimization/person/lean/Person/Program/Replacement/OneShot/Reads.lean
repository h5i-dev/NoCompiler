import Person.Program.Replacement.OneShot.Basic
import NoCompiler.Deployment.RV64.ReadFree

namespace Person.Program.Replacement.OneShot.Reads
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open NoCompiler.ISA.RV64.Rel.Replacement.Context
open Person.Program.Original (getL imgL)
open Person.RqFastL4 (fnL)
open Person.Requant.Full (cfi_all hzero reg_all)

private theorem rq_scan :
    scan4 (noDataRead (fetchG getL 0x8341c)) 0x8dbf4 35 = true := by decide +kernel

/-- At reached requant PCs the entry invariant rules out halfword decodings in the middle of
the original instructions. The original aligned instructions are read-free. -/
theorem miss {E : SysEnv} {s0 : NoCompiler.ISA.RV64.Mixed.State} {Z : Word → Prop} (hpc : s0.integer.pc = 0x8341c)
    (hdyn : DynHyp E imgL fullDom s0 (regionDL fnL []) fnL.entry)
    (hcall : CallHyp E imgL fullDom s0 (regionDL fnL []) fnL.entry Person.Generated.Scan.Hyps.callSites)
    (hsp : CallSpHyp E imgL fullDom s0 Person.Generated.Scan.Hyps.callSites)
    (outside : MissHypM E imgL fullDom s0 (regionDL fnL []) Z) :
    MissHypM E imgL fullDom s0 [] Z := by
  apply missHypM_of_readFree outside
  intro l hr hp hm
  have hscan := cfi_all Person.Requant.FullKernel.hscan
  have hcfi := cfiHyp_of_scan (fun pc => cfiOk_strict _ hzero (hscan pc))
    (Person.Program.Replacement.OneShot.Basic.atEntryS hpc) hdyn
  have hc := List.all_eq_true.mp Person.Requant.FullKernel.hcalls
  have ent := entInv_reached hcfi hscan hzero (reg_all Person.Requant.FullKernel.hreg) hc
    (Person.Program.Replacement.OneShot.Basic.h0S hpc) hcall hsp hr
  have hal := (ent hp.2 hm).1
  rw [Person.Generated.Scan.Cfi.regD] at hm
  rw [Person.Generated.Scan.Cfi.entryL] at hal
  rw [Person.Program.Original.fetchL]
  exact scan4_region (len := 140) rq_scan (by decide) _ hm hal

end Person.Program.Replacement.OneShot.Reads
