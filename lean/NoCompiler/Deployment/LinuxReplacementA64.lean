import NoCompiler.Deployment.LinuxTypedA64
import NoCompiler.ISA.AArch64.Typed.Checker.Soundness.Prog
import NoCompiler.ISA.AArch64.Rel.Replacement.Context

namespace NoCompiler.Deployment.LinuxA64
open NoCompiler Core Machine Rel NoCompiler.Rel.Replacement NoCompiler.Logic

/-- Typed L3 evidence and its ELF bindings, indexed by the original file bytes. -/
structure ReplacementCertificate (left right : ByteArray) where
  imageL : Elf
  imageR : Elf
  parsesL : parseElfWith pageRules machine left = some imageL
  parsesR : parseElfWith pageRules machine right = some imageR
  codeL : Code
  codeR : Code
  domL : Dom
  domR : Dom
  entry : Word
  lo : Nat
  hi : Nat
  sig : Typed.Sig
  total : sig.isPartial = false
  programL : List NoCompiler.ISA.AArch64.Typed.Fn
  programR : List NoCompiler.ISA.AArch64.Typed.Fn
  checkedL : NoCompiler.ISA.AArch64.Typed.Prog.check codeL [] programL = true
  checkedR : NoCompiler.ISA.AArch64.Typed.Prog.check codeR [] programR = true
  registeredL : (entry, sig, domL) ∈ NoCompiler.ISA.AArch64.Typed.Prog.lib [] programL
  registeredR : (entry, sig, domR) ∈ NoCompiler.ISA.AArch64.Typed.Prog.lib [] programR
  args : Logic.Val × Typed.TokFp
  observes : Arm64.State → Arm64.State → Prop
  bindingL : codeCheck imageL codeL = true
  bindingR : codeCheck imageR codeR = true
  same : imageL.sameOutside imageR lo hi = true
  entryAddress : imageL.entry = entry
  zeroOutsideL : ¬ domL.mem 0
  zeroOutsideR : ¬ domR.mem 0
  replace : ∀ (T : Typed.TokEnv) {s t : Arm64.State},
    NoCompiler.ISA.AArch64.Entry domL entry s → NoCompiler.ISA.AArch64.Entry domR entry t →
    MAgree (fun _ => true) (fun _ => true) (fun p => lo ≤ p.toNat ∧ p.toNat < hi)
      (NoCompiler.ISA.AArch64.Lowering.view s) (NoCompiler.ISA.AArch64.Lowering.view t) →
    TotalRefine (NoCompiler.ISA.AArch64.Step codeL (Machine.Perm.top 64)) (NoCompiler.ISA.AArch64.Step codeR (Machine.Perm.top 64))
      (NoCompiler.ISA.AArch64.InD domL) (NoCompiler.ISA.AArch64.InD domR) observes s t ∧
    NoCompiler.Rel.Replacement.Safe.SafeS (NoCompiler.ISA.AArch64.Step codeR (Machine.Perm.top 64))
      (NoCompiler.ISA.AArch64.Step codeR ((NoCompiler.ISA.AArch64.Typed.Sig.spec sig T).perm args t)) (NoCompiler.ISA.AArch64.InD domR) t ∧
    NoCompiler.Rel.Replacement.Safe.FaultFreeS (NoCompiler.ISA.AArch64.Step codeR (Machine.Perm.top 64)) (NoCompiler.ISA.AArch64.InD domR) t ∧
    Core.Exec (NoCompiler.ISA.AArch64.Step codeR (Machine.Perm.top 64)) (NoCompiler.ISA.AArch64.InD domR) ((NoCompiler.ISA.AArch64.Typed.Sig.spec sig T).Done args t) t

def ReplacementCertificate.Result {left right : ByteArray}
    (cert : ReplacementCertificate left right) : Prop :=
  ∀ (T : Typed.TokEnv) {inL inR : Linux.Input} {l r : Choice} {policy : Linux.Policy},
    Linux.CoupledA64 inL inR l r → l.auxiliary = r.auxiliary →
    (target policy cert.imageL).legal inL l → (target policy cert.imageR).legal inR r →
    let s := initial cert.imageL inL l
    let t := initial cert.imageR inR r
    cert.codeL.LoadedA s.mem ∧ cert.codeR.LoadedA t.mem ∧
    TotalRefine (NoCompiler.ISA.AArch64.Step cert.codeL (Machine.Perm.top 64)) (NoCompiler.ISA.AArch64.Step cert.codeR (Machine.Perm.top 64))
      (NoCompiler.ISA.AArch64.InD cert.domL) (NoCompiler.ISA.AArch64.InD cert.domR) cert.observes s t ∧
    NoCompiler.Rel.Replacement.Safe.SafeS (NoCompiler.ISA.AArch64.Step cert.codeR (Machine.Perm.top 64))
      (NoCompiler.ISA.AArch64.Step cert.codeR ((NoCompiler.ISA.AArch64.Typed.Sig.spec cert.sig T).perm cert.args t)) (NoCompiler.ISA.AArch64.InD cert.domR) t ∧
    NoCompiler.Rel.Replacement.Safe.FaultFreeS (NoCompiler.ISA.AArch64.Step cert.codeR (Machine.Perm.top 64)) (NoCompiler.ISA.AArch64.InD cert.domR) t ∧
    Core.Exec (NoCompiler.ISA.AArch64.Step cert.codeR (Machine.Perm.top 64)) (NoCompiler.ISA.AArch64.InD cert.domR)
      ((NoCompiler.ISA.AArch64.Typed.Sig.spec cert.sig T).Done cert.args t) t

theorem ReplacementCertificate.sound {left right : ByteArray}
    (cert : ReplacementCertificate left right) : cert.Result := by
  intro T inL inR l r policy coupled aux legalL legalR
  exact composeInPlace legalL legalR coupled aux cert.same cert.entryAddress cert.zeroOutsideL cert.zeroOutsideR
    cert.bindingL cert.bindingR (cert.replace T)

/-- The candidate hardware statement keeps its SVC and application contracts explicit. -/
def ReplacementCertificate.HardwareResult {left right : ByteArray}
    (cert : ReplacementCertificate left right) : Prop :=
  ∀ (T : Typed.TokEnv) (input : Linux.Input) (choice : Choice) {policy : Linux.Policy}
    (_legal : (target policy cert.imageR).legal input choice)
    {svc : Arm64.State → Arm64.State} (_handler : NoCompiler.ISA.AArch64.Adequacy.HandlerOk svc),
    let s := initial cert.imageR input choice
    let spec := NoCompiler.ISA.AArch64.Typed.Sig.spec cert.sig T
    spec.pre cert.args s →
    NoCompiler.ISA.AArch64.Mapped (spec.perm cert.args s) s.mem →
    NoCompiler.ISA.AArch64.Protected cert.codeR (spec.perm cert.args s) →
    (∀ t, NoCompiler.ISA.AArch64.HwRun svc cert.domR s t → NoCompiler.ISA.AArch64.InD cert.domR t →
      (∃ t', NoCompiler.ISA.AArch64.HwStep svc t t') ∧
      ∀ t', NoCompiler.ISA.AArch64.HwStep svc t t' → NoCompiler.ISA.AArch64.Step cert.codeR (spec.perm cert.args s) t t') ∧
    (∀ t, NoCompiler.ISA.AArch64.HwRun svc cert.domR s t → ¬ NoCompiler.ISA.AArch64.InD cert.domR t → spec.Done cert.args s t) ∧
    ¬ ∃ seq : Nat → Arm64.State, seq 0 = s ∧
      ∀ n, NoCompiler.ISA.AArch64.InD cert.domR (seq n) ∧ NoCompiler.ISA.AArch64.HwStep svc (seq n) (seq (n + 1))

theorem ReplacementCertificate.hardware {left right : ByteArray}
    (cert : ReplacementCertificate left right) : cert.HardwareResult := by
  intro T input choice policy legal svc handler
  dsimp only
  intro pre mapped protect
  have typed := (NoCompiler.ISA.AArch64.Typed.Prog.check_sound cert.codeR T [] cert.programR cert.checkedR
    (NoCompiler.ISA.AArch64.Typed.Lib.ok_nil cert.codeR T) _ cert.registeredR).total cert.total
  have address := (Elf.sameOutside_sound cert.same).1.symm.trans cert.entryAddress
  exact checkedHardware legal address cert.zeroOutsideR cert.bindingR typed.meets
    handler pre mapped protect

/-- **Process refinement (L4, AArch64 Linux)** = `ReplacementCertificate.sound`: from the two
    ELF files, every legal coupled launch of the original process is matched by the candidate's,
    and the candidate process is safe, fault free, and meets its signature. -/
theorem ReplacementCertificate.processRefinement {left right : ByteArray}
    (cert : ReplacementCertificate left right) : cert.Result := cert.sound

end NoCompiler.Deployment.LinuxA64
