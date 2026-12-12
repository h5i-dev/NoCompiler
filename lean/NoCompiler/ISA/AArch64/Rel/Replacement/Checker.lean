import NoCompiler.Rel.Replacement.Checker.Gen
import NoCompiler.ISA.AArch64.Rel.Main
import NoCompiler.ISA.AArch64.Typed.Sem
open NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Rel

/-!
AArch64's use of the ISA-generic replacement adapter (`NoCompiler.Rel.Gen.regionRefines_of_gen`).
- AArch64 supplies only the candidate's totality: its typed theorem (`NoCompiler.ISA.AArch64.Typed.Meets`, an `Exec` under
  the signature's permission) seen as an `Exec` of the generic checker's machine
  (`NoCompiler.ISA.AArch64.Rel.mach`, the permission-free step). `exec_mach` does this with `NoCompiler.ISA.AArch64.Rel.step_top` /
  `step_restrict`: where a permitted step exists, every step is a permitted one.
- The relational part is `regionRefines_of_gen` itself, since `NoCompiler.ISA.AArch64.Rel.checkV` is `NoCompiler.Rel.Gen.checkWith`.
-/
namespace NoCompiler.ISA.AArch64.Rel.Replacement.Checker
open NoCompiler.ISA.AArch64.Typed
open NoCompiler.Rel NoCompiler.Rel.Gen
open NoCompiler NoCompiler.ISA.AArch64 NoCompiler.ISA.AArch64.Typed NoCompiler.ISA.AArch64.Rel

/-- A typed `Exec` under a permission is an `Exec` of the generic checker's AArch64 machine. -/
theorem exec_mach {c : Code} {P : Perm} {D : Dom} {Q : Arm64.State → Prop} {s : Arm64.State}
    (h : NoCompiler.ISA.AArch64.Exec c P D Q s) : Core.Exec (mach.step c) (mach.inD D) Q s :=
  Core.Reach.lift h (fun _ h => h) (fun _ _ h => step_top h)
    (fun _ _ _ ⟨_, h1⟩ h' => step_restrict h1 h')

/-- The candidate's typed entry conditions (what `NoCompiler.ISA.AArch64.Typed.Meets` assumes). -/
def TypedPre (c : Code) (D : Dom) (e : Word) (T : NoCompiler.Typed.TokEnv) (σ : NoCompiler.Typed.Sig) (t : Arm64.State) :
    Prop :=
  ∃ a, NoCompiler.ISA.AArch64.Entry D e t ∧ (NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).pre a t ∧
    NoCompiler.ISA.AArch64.Mapped ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a t) t.mem ∧ NoCompiler.ISA.AArch64.Protected c ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a t)

/-- The candidate's totality on the generic machine, from its typed theorem. -/
theorem total_of_meets {c : Code} {D : Dom} {e : Word} {T : NoCompiler.Typed.TokEnv} {σ : NoCompiler.Typed.Sig}
    (h : NoCompiler.ISA.AArch64.Typed.Meets c D e T σ) :
    ∀ t, TypedPre c D e T σ t → Core.Exec (mach.step c) (mach.inD D) (fun _ => True) t :=
  fun t ⟨a, he, hp, hm, hk⟩ => (exec_mach (h a t he hp hm hk)).mono fun _ _ => trivial

/-- **AArch64 region refinement.** An accepted `NoCompiler.ISA.AArch64.Rel.checkV` certificate and the candidate's
    typed theorem give `Core.RegionRefines` for `genContract`, with the candidate's typed entry
    conditions as `PreR`. -/
theorem regionRefines_of_checkV {cL cR : Code} {DL DR : Dom} {eL eR : Word} {X : Cert}
    {T : NoCompiler.Typed.TokEnv} {σR : NoCompiler.Typed.Sig} (hck : NoCompiler.ISA.AArch64.Rel.checkV cL DL eL cR DR eR X = true)
    (ht : TableOk X.table) (hR : NoCompiler.ISA.AArch64.Typed.Meets cR DR eR T σR) :
    Core.RegionRefines (mach.step cL) (mach.step cR) (mach.inD DL) (mach.inD DR)
      (genContract NoCompiler.ISA.AArch64.preservedRegs isa X DL DR eL eR (TypedPre cR DR eR T σR)) :=
  regionRefines_of_gen sym_sound (decArithWith_sound (refutesV_sound ht)) hck (total_of_meets hR)

end NoCompiler.ISA.AArch64.Rel.Replacement.Checker
