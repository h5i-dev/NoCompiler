import NoCompiler.Deployment.RV64.OutOfPlace.Basic
import NoCompiler.Deployment.RV64.Liveness.DeadEntry

/-!
# Hot patches whose fallback leaves dead registers different

`hotPatch_match` (`Mixed/OutOfPlace.lean`) needs the candidate to reach the fallback in a state
equal to the original's but for memory in `Z` (`MultiRegion.AgM`). A guard written in C clobbers the
caller-saved temporaries before it decides; they are dead at the original's entry (the ABI), so
the original's suffix never reads them before writing them. Here the fallback's agreement is any
relation `R` that the original's suffix keeps step by step (`run_congr_suffixR`); for RV64 it is
agreement but for memory in `Z` and the registers the dead map lists at the pc
(`AgV (vAt K pc) Z`, `Mixed/Dead.lean`), kept by the dead map's step fact (`deadSuffix_step`).

- `run_congr_suffixR` / `hotPatch_matchR`: ISA-generic, over any `MixedMach`.
- `deadSuffix_step`: the RV64 step fact for `R := AgV (vAt K ·.pc) Z`, from the dead map's
  per-step fact on the original (the hypothesis `DeadStepHyp` gives, `deadOkX` scan) and the two
  images fetching the same words along the suffix.
-/

namespace NoCompiler.Deployment.RV64.OutOfPlace
open NoCompiler.Rel
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement
open NoCompiler.Rel.Replacement.MultiRegion

variable {w : Nat}

/-- **Identity suffix with a step-kept relation.** The original's run `l →* l'` inside `D`; a
    relation `R` that agrees on being inside `D` and that every original step from a reached
    state keeps, the other side stepping in `imgR`: from `r` with `R l r`, `imgR` runs inside `D`
    to an `r'` with `R l' r'`. -/
theorem run_congr_suffixR (M : MixedMach w) {E : M.Env} {imgL imgR : M.Image}
    {D : Machine.Dom w} {R : M.L.State → M.L.State → Prop} {l r l' : M.L.State}
    (runL : Core.Run (M.step E imgL) (MultiRegion.inP M D) l l')
    (hin : ∀ u t, Core.Steps (M.step E imgL) (MultiRegion.inP M D) l u → R u t → (MultiRegion.inP M D u ↔ MultiRegion.inP M D t))
    (hstep : ∀ u u' t, Core.Steps (M.step E imgL) (MultiRegion.inP M D) l u → MultiRegion.inP M D u →
      M.step E imgL u u' → R u t → ∃ t', M.step E imgR t t' ∧ R u' t')
    (ag : R l r) :
    ∃ r', Core.Run (M.step E imgR) (MultiRegion.inP M D) r r' ∧ R l' r' := by
  induction runL generalizing r with
  | @done s hdone =>
    exact ⟨r, .done (fun hr => hdone ((hin s r (.refl _) ag).mpr hr)), ag⟩
  | @step u v w' hu st rest ih =>
    obtain ⟨r1, stR, ag1⟩ := hstep u v r (.refl _) hu st ag
    have hrD : MultiRegion.inP M D r := (hin u r (.refl _) ag).mp hu
    obtain ⟨r', runR, ag'⟩ := ih
      (fun x t hx => hin x t (.step hu st hx))
      (fun x x' t hx => hstep x x' t (.step hu st hx))
      ag1
    exact ⟨r', .step hrD stR runR, ag'⟩

/-- **Hot-patch match with a step-kept fallback relation.** As `hotPatch_match`, but on `¬ Guard`
    the fallback state `r_k` is related to the original's `l_k` by any `R` the original's suffix
    keeps (`run_congr_suffixR`), and `R` at the end gives `Post`. -/
theorem hotPatch_matchR (M : MixedMach w) {E : M.Env} {imgL imgR : M.Image}
    {D : Machine.Dom w} {R : M.L.State → M.L.State → Prop}
    {Guard : M.L.State → Prop} {Post : M.L.State → M.L.State → Prop}
    {l r l' : M.L.State}
    (hpost : ∀ u v, R u v → Post u v)
    (hjump : ∃ rT, Core.Steps (M.step E imgR) (MultiRegion.inP M D) r rT ∧
      (Guard l → ∀ l', Core.Run (M.step E imgL) (MultiRegion.inP M D) l l' →
        ∃ r', Core.Run (M.step E imgR) (MultiRegion.inP M D) rT r' ∧ Post l' r') ∧
      (¬ Guard l →
        ∃ l_k r_k, Core.Run (M.step E imgL) (MultiRegion.inP M D) l_k l' ∧
          Core.Steps (M.step E imgR) (MultiRegion.inP M D) rT r_k ∧ R l_k r_k ∧
          (∀ u t, Core.Steps (M.step E imgL) (MultiRegion.inP M D) l_k u → R u t →
            (MultiRegion.inP M D u ↔ MultiRegion.inP M D t)) ∧
          (∀ u u' t, Core.Steps (M.step E imgL) (MultiRegion.inP M D) l_k u → MultiRegion.inP M D u →
            M.step E imgL u u' → R u t → ∃ t', M.step E imgR t t' ∧ R u' t')))
    (runL : Core.Run (M.step E imgL) (MultiRegion.inP M D) l l') :
    ∃ r', Core.Run (M.step E imgR) (MultiRegion.inP M D) r r' ∧ Post l' r' := by
  obtain ⟨rT, stJump, hfast, hfalse⟩ := hjump
  by_cases hg : Guard l
  · obtain ⟨r', runR, hp⟩ := hfast hg l' runL
    exact ⟨r', steps_trans_run stJump runR, hp⟩
  · obtain ⟨l_k, r_k, runLk, stFalse, agk, hin, hstep⟩ := hfalse hg
    obtain ⟨r', runR, ag'⟩ := run_congr_suffixR M runLk hin hstep agk
    exact ⟨r', steps_trans_run stJump (steps_trans_run stFalse runR), hpost l' r' ag'⟩

end NoCompiler.Deployment.RV64.OutOfPlace

namespace NoCompiler.Deployment.RV64.OutOfPlace.Zone
open NoCompiler.Rel
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement
open NoCompiler.Deployment.RV64
open NoCompiler.Rel.Replacement.MultiRegion (inP)
open NoCompiler.ISA.RV64.Mixed (Image)
open NoCompiler.ISA.RV64.Rel.Replacement.Context (SysEnv)

/-- Dead-register agreement at the original's pc (`AgV (vAt K pc) Z`). -/
def AgK (K : DeadMap) (Z : Word → Prop) (u t : NoCompiler.ISA.RV64.Mixed.State) : Prop :=
  AgV (vAt K u.integer.pc) Z u t

theorem agK_inP {K : DeadMap} {Z : Word → Prop} {D : Dom} {u t : NoCompiler.ISA.RV64.Mixed.State}
    (ag : AgK K Z u t) : MultiRegion.inP rv64Mach D u ↔ MultiRegion.inP rv64Mach D t := by
  have hvpc : (NoCompiler.ISA.RV64.Lowering.Mixed.view u).pc = (NoCompiler.ISA.RV64.Lowering.Mixed.view t).pc := MAgree.pc ag
  have hx := (agV_parts ag).2.2.1
  show D.mem _ ∧ _ ↔ D.mem _ ∧ _
  simp only [NoCompiler.Rel.Replacement.Ctx.pcOf, rv64Mach, NoCompiler.ISA.RV64.Lowering.Mixed.isa, live] at *
  rw [hvpc, hx]

/-- **The suffix's step fact for dead-register agreement (RV64).** Along the original's suffix,
    the two images fetch the same words and no `ecall` is reached, and the dead map's step fact
    holds of the original (the form of `DeadStepHyp`): then every original step from a state
    agreeing with `t` as `K` allows is matched by a candidate step from `t`, agreeing as `K`
    allows at the new pc. -/
theorem deadSuffix_step {E : SysEnv} {imgL imgR : Image} {D : Dom} {K : DeadMap}
    {Z : Word → Prop} {l : NoCompiler.ISA.RV64.Mixed.State}
    (hfetch : ∀ u, Core.Steps (rv64Mach.step E imgL) (MultiRegion.inP rv64Mach D) l u → MultiRegion.inP rv64Mach D u →
      imgL.fetch u.integer.pc = imgR.fetch u.integer.pc)
    (hnoEcall : ∀ u, Core.Steps (rv64Mach.step E imgL) (MultiRegion.inP rv64Mach D) l u →
      MultiRegion.inP rv64Mach D u → imgL.fetch u.integer.pc ≠ some (.ordinary, 0x00000073))
    (hdead : ∀ u t u', Core.Steps (rv64Mach.step E imgL) (MultiRegion.inP rv64Mach D) l u →
      MultiRegion.inP rv64Mach D u → AgK K Z u t → NoCompiler.ISA.RV64.Mixed.Step imgL Perm.top u u' →
      ∃ t', NoCompiler.ISA.RV64.Mixed.Step imgL Perm.top t t' ∧ AgK K Z u' t') :
    ∀ u u' t, Core.Steps (rv64Mach.step E imgL) (MultiRegion.inP rv64Mach D) l u → MultiRegion.inP rv64Mach D u →
      rv64Mach.step E imgL u u' → AgK K Z u t →
      ∃ t', rv64Mach.step E imgR t t' ∧ AgK K Z u' t' := by
  intro u u' t hs hu st ag
  rcases st with st | ⟨he, _, _⟩
  · obtain ⟨t', stT, ag'⟩ := hdead u t u' hs hu ag st
    have hf := hfetch u hs hu
    rw [agV_pc ag] at hf
    exact ⟨t', Or.inl (step_transfer stT hf), ag'⟩
  · exact absurd he (hnoEcall u hs hu)

end NoCompiler.Deployment.RV64.OutOfPlace.Zone
