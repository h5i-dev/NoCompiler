import RelTests.VerifyL2
import NoCompiler.Deployment.RV64.Elf.Basic
import NoCompiler.Deployment.Linux.Observable
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! A reuse check on the independent deployed add3 ELF. This is the
unchanged-image case, not a replacement proof for add3's second ELF. -/
namespace RelTests.LinuxObservableELF
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux NoCompiler.Deployment.RV64.Elf

def image : NoCompiler.ISA.RV64.Mixed.Image := textImage VerifyL2.bytesL 0x100078 0x78 8

theorem entry_word : image.fetch 0x100078 = some (.ordinary, 0x00350513) := by
  decide +kernel

/-- Resolving the OS once permits prefix and termination composition on
an ELF other than Person. Stuck and declined outcomes remain observable
in this test, including starts outside the bounded image. -/
theorem shared_exact_elf {OS : Type} (perm : OS → Perm)
    (exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop)
    (admitted : OS → State → Outcome OS → Prop) (select : OS → State → Outcome OS)
    (visible : Word → Prop) (c : Config OS) :
    let machine := Step image perm exec (Resolved admitted select)
    Core.ObservableEquiv (Execution.step machine) (Execution.step machine)
      Execution.running Execution.trace (Execution.observe visible) (.current c) (.current c) := by
  intro machine
  have certificate : ProcessCertificate machine machine visible Eq :=
    ProcessCertificate.ofShared visible (fun _ _ _ => Iff.rfl)
  exact certificate.sound (fun _ _ _ => resolved_step_det) (fun _ _ _ => resolved_step_det)
    (fun _ _ => step_trace) (fun _ _ => step_trace) rfl

#print axioms shared_exact_elf
end RelTests.LinuxObservableELF
