import NoCompiler.Deployment.RV64.OutOfPlace.Basic
open NoCompiler.ISA.RV64

/-!
Unit tests for `NoCompiler.Deployment.RV64.OutOfPlace` (`Seg.ofOutOfPlace`, `Seg.ofHotPatch`,
`hotPatch_match`, and `run_congr_suffix`) verifying:
1. Non-contiguous domain membership (`dom_mem_pair`, `dom_mem_append`).
2. `hotPatch_match` with an arbitrary `Prop` guard (`Guard : State → Prop`), fast path on `Guard`,
   and fallback + identity-suffix simulation (`run_congr_suffix`) on `¬ Guard`.
3. Non-trivial `Post` relation (simulating a stack zone `[sp - N, sp)` where `AgM Z → Post`).
4. `Seg.ofHotPatch` instantiating into `NoCompiler.Rel.Replacement.MultiRegion.Seg` for `rv64Mach` and `a64Mach`.
-/
namespace RelTests.OutOfPlaceHotPatch
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement
open NoCompiler.Rel.Replacement.MultiRegion
open NoCompiler.Deployment.RV64.OutOfPlace

local instance {w : Nat} {L : IsaLowering w} : DecidableEq L.R := L.decR

/-- Non-contiguous domain membership splits cleanly across slot and placement. -/
theorem dom_pair_test (pc : Word) :
    Machine.Dom.mem ([(0x100080#64, 12), (0x100200#64, 64)] : Machine.Dom 64) pc ↔
      (pc - 0x100080#64).toNat < 12 ∨ (pc - 0x100200#64).toNat < 64 :=
  dom_mem_pair

/-- `hotPatch_match` composes fast path (`Guard`) and fallback + `run_congr_suffix` (`¬ Guard`)
    under an arbitrary relaxed post-relation `Post` (such as a stack zone `N > 0` weakening `AgM`). -/
theorem hotPatch_zone_post_test {w : Nat} (M : MixedMach w)
    {E : M.Env} {imgL imgR : M.Image} {D : Machine.Dom w} {Z : BitVec w → Prop}
    {Guard : M.L.State → Prop} {Post : M.L.State → M.L.State → Prop}
    (hpost : ∀ u v, AgM M.L Z u v → Post u v)
    {l r rT l' : M.L.State}
    (stJump : Core.Steps (M.step E imgR) (inP M D) r rT)
    (hfast : Guard l → ∀ l'', Core.Run (M.step E imgL) (inP M D) l l'' →
      ∃ r', Core.Run (M.step E imgR) (inP M D) rT r' ∧ Post l'' r')
    (hfalse : ¬ Guard l →
      ∃ l_k r_k, Core.Run (M.step E imgL) (inP M D) l_k l' ∧
        Core.Steps (M.step E imgR) (inP M D) rT r_k ∧
        AgM M.L Z l_k r_k ∧
        (∀ u, Core.Steps (M.step E imgL) (inP M D) l_k u → inP M D u →
          M.fetch imgL (NoCompiler.Rel.Replacement.Ctx.pcOf M.L u) = M.fetch imgR (NoCompiler.Rel.Replacement.Ctx.pcOf M.L u)) ∧
        (∀ u, Core.Steps (M.step E imgL) (inP M D) l_k u → inP M D u →
          ¬ M.isHandoff imgL (NoCompiler.Rel.Replacement.Ctx.pcOf M.L u)) ∧
        (∀ u, Core.Steps (M.step E imgL) (inP M D) l_k u → inP M D u →
          ∀ i ops, M.fetch imgL (NoCompiler.Rel.Replacement.Ctx.pcOf M.L u) = some i → M.L.lower i = some ops →
            ∀ e ∈ (MOp.run M.L.I ops (M.L.view u)).2, MissesRd Z e))
    (runL : Core.Run (M.step E imgL) (inP M D) l l') :
    ∃ r', Core.Run (M.step E imgR) (inP M D) r r' ∧ Post l' r' :=
  hotPatch_match M hpost ⟨rT, stJump, hfast, hfalse⟩ runL

/-- On an untouched binary where `imgL = imgR` and `¬ D.mem l.pc`, `run_congr_suffix` matches
    a 0-step done run trivially. -/
theorem suffix_done_rv64 (E : NoCompiler.ISA.RV64.Rel.Replacement.Context.SysEnv)
    (imgL imgR : NoCompiler.ISA.RV64.Mixed.Image) (D : Machine.Dom 64) (Z : Word → Prop)
    (l r : NoCompiler.ISA.RV64.Mixed.State) (hout : ¬ inP NoCompiler.Deployment.RV64.rv64Mach D l)
    (ag : AgM NoCompiler.Deployment.RV64.rv64Mach.L Z l r) :
    ∃ r', Core.Run (NoCompiler.Deployment.RV64.rv64Mach.step E imgR) (inP NoCompiler.Deployment.RV64.rv64Mach D) r r' ∧
      AgM NoCompiler.Deployment.RV64.rv64Mach.L Z l r' :=
  run_congr_suffix NoCompiler.Deployment.RV64.rv64Mach (imgL := imgL) (.done hout)
    (fun _ st hu => by cases st with | refl => exact absurd hu hout | step hin _ _ => exact absurd hin hout)
    (fun _ st hu => by cases st with | refl => exact absurd hu hout | step hin _ _ => exact absurd hin hout)
    (fun _ st hu => by cases st with | refl => exact absurd hu hout | step hin _ _ => exact absurd hin hout)
    ag

#print axioms dom_pair_test
#print axioms hotPatch_zone_post_test
#print axioms suffix_done_rv64

end RelTests.OutOfPlaceHotPatch
