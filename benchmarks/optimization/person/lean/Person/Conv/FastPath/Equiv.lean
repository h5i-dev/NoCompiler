import NoCompiler.Deployment.RV64.Liveness.DeadStack
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # ConvPerChannel's fast path in the mixed images, from a region equivalence

`Person.ConvHot.FastEquiv` (the hot patch's fast path: with the guard true, every finished run of
the original inside `Drc` is matched by one of the patched image) follows from an equivalence of
the two codes on `Drc` over the integer machine (`RegionEqVZ`, with the guard in its
precondition), as the in-place rule's segment does (`NoCompiler.Deployment.RV64.simW`, through
`regionSegEqZ`): the images hold the codes (`bindB`), the dead maps are empty at the entry, and
the scans' exit facts (`ExitHyp`, `ExitStackHyp`) turn the region's agreement into the dead maps'.

`fastEquiv_of_regionEqVZ` is stated over `FastEquiv`'s body (`Dc` the entry's domain, `D` where
the region runs, `G` the guard), so `ConvHot` applies it as is.
-/

namespace Person.Conv.FastPath.Equiv
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement NoCompiler.Deployment.RV64
open NoCompiler.ISA.RV64.Mixed (Image)
open NoCompiler.ISA.RV64.Rel.Replacement.Context (SysEnv)

theorem fastEquiv_of_regionEqVZ {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State}
    {Z : Word → Prop} {K : DeadMap} {S : StackMap} {cL cR : Code} {Dc D : Dom} {e : Word}
    {Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop} {G : NoCompiler.ISA.RV64.State → Prop}
    {V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} {N : Nat}
    (h : RegionEqVZ cL cR D e (fun Z s => Pr Z s ∧ G s) V N)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    (hret : ∀ s, Entry Dc e s → Pr Z s → ¬ D.mem (s.reg Reg.ra))
    (hD : D.mem e) (hK : K.lookup e = none) (hS : S.lookup e = none)
    (hexit : ExitHyp E imgL P s0 D K V) (hexs : ExitStackHyp E imgL P s0 D e N S) :
    ∀ l r, ReachedM E imgL P s0 l → Entry Dc e l.integer → Pr Z l.integer → G l.integer →
      AgV (vAt K l.integer.pc) (zW Z S l) l r →
      ∀ l', Core.Run (stepM E imgL) (fun u => inDom D u.integer) l l' →
        ∃ r', Core.Run (stepM E imgR) (fun u => inDom D u.integer) r r' ∧
          AgV (vSt K l') (zW Z S l') l' r' := by
  intro l r reach he hp hg ag l' run
  have hpc : l.integer.pc = e := he.pc
  have heL : Entry D e l.integer := ⟨he.pc, he.live, hret _ he hp, he.retAligned, he.sp⟩
  rw [hpc, vAt_none hK] at ag
  have ag0 : AgM Z l r := agV_zW_none (hpc ▸ hS) ag
  obtain ⟨r', hr', ag'⟩ := regionSegEqZ (E := E) h hbL hbR heL ⟨hp, hg⟩ ag0 l' run
  have hl : inP P l := ⟨hsub _ (hpc ▸ hD), he.live⟩
  have hsubL : ∀ u, inDom D u.integer → inP P u := fun _ h => ⟨hsub _ h.1, h.2⟩
  have hend := run_last run
  have hwin := hexs l l' reach hl hpc run
  have ag'' : AgV V (zW Z S l') l' r' :=
    agV_monoZ (fun x hx => hx.elim Or.inl (fun hz => Or.inr (hwin x hz))) ag'
  refine ⟨r', hr', agV_mono ?_ ag''⟩
  intro x hx
  unfold vSt at hx
  split at hx
  · next hlv =>
    obtain ⟨u, _, su, hu, stu⟩ := run_lastStep run ⟨hpc ▸ hD, he.live⟩
    have hnD : ¬ D.mem l'.integer.pc := fun h => hend ⟨h, hlv⟩
    exact vLe_sound (hexit u l' (reach.trans (steps_mono hsubL su)) hu.2 hu.1 stu hlv hnD) x hx
  · cases hx

/-- `fastEquiv_of_regionEqVZ` with the entry and exit facts needed only along the runs from the
    reached entries (the return address outside `D`, the dead map and the stack window at the
    run's end), not at every reached state of `D` (`D` may hold code other functions call). -/
theorem fastEquiv_of_regionEqVZ_run {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State}
    {Z : Word → Prop} {K : DeadMap} {S : StackMap} {cL cR : Code} {Dc D : Dom} {e : Word}
    {Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop} {G : NoCompiler.ISA.RV64.State → Prop}
    {V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} {N : Nat}
    (h : RegionEqVZ cL cR D e (fun Z s => Pr Z s ∧ G s) V N)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    (hret : ∀ l, ReachedM E imgL P s0 l → Entry Dc e l.integer → Pr Z l.integer → G l.integer →
      ¬ D.mem (l.integer.reg Reg.ra))
    (hD : D.mem e) (hK : K.lookup e = none) (hS : S.lookup e = none)
    (hexit : ∀ l l', ReachedM E imgL P s0 l → Entry Dc e l.integer → Pr Z l.integer →
      G l.integer → Core.Run (stepM E imgL) (fun u => inDom D u.integer) l l' → live l' →
      vLe (vAt K l'.integer.pc) V = true)
    (hexs : ∀ l l', ReachedM E imgL P s0 l → Entry Dc e l.integer → Pr Z l.integer →
      G l.integer → Core.Run (stepM E imgL) (fun u => inDom D u.integer) l l' →
      ∀ x, (NoCompiler.ISA.RV64.Spec.stackRegion l.integer N).mem x → inWin (wAt S l'.integer.pc) (l'.integer.reg Reg.sp) x) :
    ∀ l r, ReachedM E imgL P s0 l → Entry Dc e l.integer → Pr Z l.integer → G l.integer →
      AgV (vAt K l.integer.pc) (zW Z S l) l r →
      ∀ l', Core.Run (stepM E imgL) (fun u => inDom D u.integer) l l' →
        ∃ r', Core.Run (stepM E imgR) (fun u => inDom D u.integer) r r' ∧
          AgV (vSt K l') (zW Z S l') l' r' := by
  intro l r reach he hp hg ag l' run
  have hpc : l.integer.pc = e := he.pc
  have heL : Entry D e l.integer := ⟨he.pc, he.live, hret l reach he hp hg, he.retAligned, he.sp⟩
  rw [hpc, vAt_none hK] at ag
  have ag0 : AgM Z l r := agV_zW_none (hpc ▸ hS) ag
  obtain ⟨r', hr', ag'⟩ := regionSegEqZ (E := E) h hbL hbR heL ⟨hp, hg⟩ ag0 l' run
  have hwin := hexs l l' reach he hp hg run
  have ag'' : AgV V (zW Z S l') l' r' :=
    agV_monoZ (fun x hx => hx.elim Or.inl (fun hz => Or.inr (hwin x hz))) ag'
  refine ⟨r', hr', agV_mono ?_ ag''⟩
  intro x hx
  unfold vSt at hx
  split at hx
  · next hlv => exact vLe_sound (hexit l l' reach he hp hg run hlv) x hx
  · cases hx

end Person.Conv.FastPath.Equiv
