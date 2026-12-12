import Person.Generated.Scan.Hyps
import NoCompiler.Deployment.RV64.ControlFlow.SpAlign
import NoCompiler.Deployment.RV64.Instance
open NoCompiler.ISA.RV64.Rel

namespace Person.Program.Replacement.OneShot.Sp
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open Person.Program.Original (getL imgL)

private noncomputable abbrev check := spAlignOk (fetchG getL 0x8341c)

private theorem conv_int_scan : scan4 check 0x8c568 0x1d0 = true := by decide +kernel
private theorem conv_i8_scan : scan4 check 0x8d3e8 0x1e7 = true := by decide +kernel
private theorem depthwise_scan : scan4 check 0x8f220 0x1da = true := by decide +kernel
private theorem softmax_scan : scan4 check 0x93088 0xa8 = true := by decide +kernel

private def wordIn (base : Word) (size : Nat) (pc : Word) : Prop :=
  (pc - base).toNat < size ∧ (pc - base).toNat % 4 = 0

/-- Word addresses in the four original functions containing the requant calls. -/
def callerPc (pc : Word) : Prop :=
  wordIn 0x8c568 0x740 pc ∨ wordIn 0x8d3e8 0x79c pc ∨
  wordIn 0x8f220 0x768 pc ∨ wordIn 0x93088 0x2a0 pc

instance (pc : Word) : Decidable (callerPc pc) := by
  unfold callerPc wordIn
  infer_instance

theorem callSites_in_callers :
    Person.Generated.Scan.Hyps.callSites.all (fun pc => decide (callerPc pc)) = true := by decide +kernel

theorem checked (pc : Word) (h : callerPc pc) : spAlignOk imgL.fetch pc = true := by
  rw [Person.Program.Original.fetchL]
  rcases h with ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩
  · exact scan4_region (len := 0x740) conv_int_scan (by decide) _ (dom_mem_single.mpr h) ha
  · exact scan4_region (len := 0x79c) conv_i8_scan (by decide) _ (dom_mem_single.mpr h) ha
  · exact scan4_region (len := 0x768) depthwise_scan (by decide) _ (dom_mem_single.mpr h) ha
  · exact scan4_region (len := 0x2a0) softmax_scan (by decide) _ (dom_mem_single.mpr h) ha

theorem run_sp_aligned {start finish : NoCompiler.ISA.RV64.Mixed.State}
    (h : aligned (start.integer.reg Reg.sp) 16)
    (run : Core.Steps (NoCompiler.ISA.RV64.Mixed.Step imgL Perm.top) (fun s => callerPc s.integer.pc) start finish) :
    aligned (finish.integer.reg Reg.sp) 16 :=
  spAlign_of_steps (fun s hs => checked s.integer.pc hs) h run

end Person.Program.Replacement.OneShot.Sp

#print axioms Person.Program.Replacement.OneShot.Sp.run_sp_aligned
