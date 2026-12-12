import NoCompiler.Deployment.RV64.InPlace
import NoCompiler.ISA.RV64.Rel.Replacement.Safe
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-!
H-safe and H-term **derived from nocompiler's typed check** on the mixed machine
(docs/specification/replacement.md, option (b)).

A closed typed program accepted by `ISA.RV64.Typed.Prog.check`, its code bound in the mixed image
(`bindB`: every word fetched as an ordinary instruction decoding as in the fixed-width model, none
an `ecall`), is fault free (`FaultFreeS`) and terminates (`TermS`) on the mixed process
`stepM E img` inside its `main` domain, from every entry `main`'s signature admits, for every
environment `E` and floating-point registers. Chain: `ISA.RV64.Typed.Prog.check_sound_closed` (`Meets`),
`NoCompiler.ISA.RV64.Rel.Replacement.Safe.safe_of_meets` (`Exec` on `stepOf c`), `exec_lift` (`Exec` on the mixed
process), `exec_iff_safe_term`.
-/
namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context NoCompiler.ISA.RV64.Rel.Replacement.Safe
open NoCompiler.Rel.Replacement.Safe (FaultFreeS TermS exec_iff_safe_term)
open NoCompiler.ISA.RV64.Mixed (Image)

/-- **H-safe and H-term from a function meeting its signature**, on the mixed process. -/
theorem safe_term_of_meets {img : Image} {c : Code} (hb : bindB img c = true) {D : Dom}
    {entry : Word} {T : Typed.TokEnv} {σ : Typed.Sig} (hM : ISA.RV64.Typed.Meets c D entry T σ)
    {a : Logic.Val × Typed.TokFp} {s0 : State} (he : Entry D entry s0)
    (hpre : (σ.spec T).pre a s0) (E : SysEnv) (fp : NoCompiler.Reg → Word) :
    FaultFreeS (stepM E img) (inP D) { integer := s0, fp := fp } ∧ TermS (stepM E img) (inP D) { integer := s0, fp := fp } :=
  exec_iff_safe_term.mp
    (Core.Reach.mono (fun _ h => ⟨h.1, trivial⟩) (exec_lift (E := E) hb { integer := s0, fp := fp } (safe_of_meets hM he hpre).2.2))

/-- **H-safe and H-term from a closed typed program** whose `main` record has domain `D`. -/
theorem safe_term_of_prog {img : Image} {c : Code} (hb : bindB img c = true) {fs : List ISA.RV64.Typed.Fn}
    (hP : ISA.RV64.Typed.Prog.check c [] fs = true) {fM : ISA.RV64.Typed.Fn} {D : Dom}
    (hmain : (fM.entry, fM.sig, D) ∈ ISA.RV64.Typed.Prog.env [] fs) {T : Typed.TokEnv}
    {a : Logic.Val × Typed.TokFp} {s0 : State} (he : Entry D fM.entry s0)
    (hpre : (fM.sig.spec T).pre a s0) (E : SysEnv) (fp : NoCompiler.Reg → Word) :
    FaultFreeS (stepM E img) (inP D) { integer := s0, fp := fp } ∧ TermS (stepM E img) (inP D) { integer := s0, fp := fp } :=
  safe_term_of_meets hb (ISA.RV64.Typed.Prog.check_sound_closed hP _ hmain) he hpre E fp

end NoCompiler.Deployment.RV64
