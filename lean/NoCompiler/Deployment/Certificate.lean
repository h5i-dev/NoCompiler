import NoCompiler.Deployment.Target
import NoCompiler.Rel.DagSig
import NoCompiler.A64.Rel.SigPre
import NoCompiler.Typed.Sound.Prog

/-! Deployment coverage is distinct from checker acceptance. Signatures
must hold at the actual entry in every permitted placement. Facts that the
checker cannot derive can be supplied only through a separately proved
`Target.Covers` theorem. -/
namespace NoCompiler.Deployment
open NoCompiler.Typed

theorem pathCoverage {I W : Type} {target : Target I W State}
    {σ : Sig} {T : TokEnv} {X : Rel.Cert}
    (entry : target.Covers fun _ s => ∃ args resources, σ.Pre T args resources s)
    (checked : Rel.sigPreOk σ X.pre = true) :
    target.Covers fun _ s => X.Pre s := by
  intro a w legal
  obtain ⟨_,_,hs⟩ := entry a w legal
  exact Rel.sigPre_sound checked hs

theorem dagCoverage {I W : Type} {target : Target I W State}
    {σ : Sig} {T : TokEnv} {C : Rel.DagN.DagCertN}
    (entry : target.Covers fun _ s => ∃ args resources, σ.Pre T args resources s)
    (regions : Rel.DagSig.sigRegionsOk σ C.regions = true)
    (inputs : C.inputs.all (Rel.DagSig.sigInputOk σ) = true) :
    target.Covers fun _ s => Rel.DagN.PreN C s := by
  intro a w legal
  obtain ⟨_,_,hs⟩ := entry a w legal
  exact ⟨Rel.DagSig.sigRegions_ok regions hs,Rel.DagSig.sigInputs_ok inputs hs⟩

theorem a64PathCoverage {I W : Type} {target : Target I W Arm64.State}
    {σL σR : Sig} {T : TokEnv} {X : Rel.Cert} {otherEntry : Word}
    (entry : target.Covers fun _ s => ∃ args resources, A64.Sig.Pre σL T args resources s)
    (weaker : A64.Rel.sigWeaker σL σR = true)
    (checked : A64.Rel.sigPreOk2 σL σR X.pre = true) :
    target.Covers fun _ s => A64.Rel.Pre X s := by
  intro a w legal
  obtain ⟨_,_,hs⟩ := entry a w legal
  exact A64.Rel.sigPre2_sound checked hs (A64.Rel.sigWeaker_sound weaker hs otherEntry)

theorem checkedProgramCoverage {I W : Type} {target : Target I W State}
    {c : Code} {D : Dom} {entry : Word} {T : TokEnv} {σ : Sig} {fs : List Fn}
    (checked : Prog.check c [] fs = true) (registered : (entry,σ,D) ∈ Prog.env [] fs)
    (deployed : target.Covers fun _ s => Entry D entry s ∧
      ∃ args resources, σ.Pre T args resources s) :
    target.Covers fun _ s => ∃ args resources, Exec c ((σ.spec T).perm (args,resources) s)
      D ((σ.spec T).Done (args,resources) s) s := by
  intro a w legal
  obtain ⟨atEntry,args,resources,pre⟩ := deployed a w legal
  exact ⟨args,resources,Prog.check_sound_closed checked _ registered _ _ atEntry pre⟩

end NoCompiler.Deployment
