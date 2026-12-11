import PersonScan.OneShot
import NoCompiler.Rel.Replacement.Mixed.ReadCoverage.ReadFree

namespace PersonScan.OneShotReads
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf
open NoCompiler.Rel.ReplaceCtxRV64
open Person.Orig (getL imgL)
open Person.RqFastL4 (fnL)
open Person.L4FastFull (cfi_all hzero reg_all)

private theorem rq_scan :
    scan4 (noDataRead (fetchG getL 0x8341c)) 0x8dbf4 35 = true := by decide +kernel

/-- At reached requant PCs the entry invariant rules out halfword decodings in the middle of
the original instructions. The original aligned instructions are read-free. -/
theorem miss {E : SysEnv} {s0 : RV64Mixed.State} {Z : Word → Prop} (hpc : s0.integer.pc = 0x8341c)
    (hdyn : DynHyp E imgL fullDom s0 (regionDL fnL []) fnL.entry)
    (hcall : CallHyp E imgL fullDom s0 (regionDL fnL []) fnL.entry PersonScan.Hyps.callSites)
    (hsp : CallSpHyp E imgL fullDom s0 PersonScan.Hyps.callSites)
    (outside : MissHypM E imgL fullDom s0 (regionDL fnL []) Z) :
    MissHypM E imgL fullDom s0 [] Z := by
  apply missHypM_of_readFree outside
  intro l hr hp hm
  have hscan := cfi_all PersonScan.Final.hscan
  have hcfi := cfiHyp_of_scan (fun pc => cfiOk_strict _ hzero (hscan pc))
    (PersonScan.OneShot.atEntryS hpc) hdyn
  have hc := List.all_eq_true.mp PersonScan.Final.hcalls
  have ent := entInv_reached hcfi hscan hzero (reg_all PersonScan.Final.hreg) hc
    (PersonScan.OneShot.h0S hpc) hcall hsp hr
  have hal := (ent hp.2 hm).1
  rw [PersonScan.Cfi.regD] at hm
  rw [PersonScan.Cfi.entryL] at hal
  rw [Person.Orig.fetchL]
  exact scan4_region (len := 140) rq_scan (by decide) _ hm hal

end PersonScan.OneShotReads
