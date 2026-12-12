import NoCompiler.Deployment.RV64.Liveness.Dead

/-! # Observing fewer registers

`RegionEqV.mono`: a region equivalence observing `V` observes any `V' ≤ V`. A region proved
with a large observed set can be placed where fewer registers are live after it (in a hot patch's
dead map, say, where the temporaries are dead at its return sites). -/

namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Rel

theorem RegionEqV.mono {cL cR : Code} {D : Dom} {e : Word}
    {P : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop} {V V' : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool}
    (h : RegionEqV cL cR D e P V) (hv : ∀ r, V' r = true → V r = true) :
    RegionEqV cL cR D e P V' := fun Z l r he hp ag =>
  ⟨(h Z l r he hp ag).1, fun l' run => by
    obtain ⟨r', hr, m⟩ := (h Z l r he hp ag).2 l' run
    exact ⟨r', hr, m.mono hv fun _ h => h⟩⟩

end NoCompiler.Deployment.RV64
