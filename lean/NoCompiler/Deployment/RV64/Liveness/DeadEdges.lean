import NoCompiler.Deployment.RV64.Address.Residual
import NoCompiler.Deployment.RV64.Liveness.DeadStackScan
open NoCompiler.ISA.RV64.Rel

namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.ISA.RV64.Mixed (Image Width decodeFetched)

/-- The checked pair target provides the required register agreement. -/
theorem dead_regs_of_pair {E : SysEnv} {img : Image} {P : Dom} {initial b c : NoCompiler.ISA.RV64.Mixed.State}
    {pairs : List (Word × Word × Word)} {K : DeadMap}
    (check : pairs.all (fun (p, q, t) => pairJump img.fetch p == some (q, t)) = true)
    (safe : pairs.all (fun (_, q, t) => vLe (vAt K t) (postV img.fetch K q)) = true)
    (prev : HasPairPredecessor E img P initial pairs b) (step : NoCompiler.ISA.RV64.Mixed.Step img Perm.top b c) :
    vLe (vAt K c.integer.pc) (postV img.fetch K b.integer.pc) = true := by
  obtain ⟨a, q, t, hm, _, first⟩ := prev
  obtain ⟨hb, hc⟩ := pairJump_sound (beq_iff_eq.mp (List.all_eq_true.mp check _ hm)) first step
  rw [hb, hc]
  exact List.all_eq_true.mp safe _ hm

/-- Check that the shifted source window is contained in the target window. -/
def stackEdgeOk (fetch : Word → Option (Width × BitVec 32)) (S : StackMap) (p q : Word) : Bool :=
  match ((fetch p).bind decodeFetched).bind spStep with
  | some d => winLe (shiftW d (wAt S p)) (wAt S q)
  | none => false

theorem stackEdgeOk_sound {img : Image} {P : Perm} {S : StackMap} {b c : NoCompiler.ISA.RV64.Mixed.State}
    (ok : stackEdgeOk img.fetch S b.integer.pc c.integer.pc = true)
    (step : NoCompiler.ISA.RV64.Mixed.Step img P b c) {x : Word}
    (hx : inWin (wAt S b.integer.pc) (b.integer.reg Reg.sp) x) :
    inWin (wAt S c.integer.pc) (c.integer.reg Reg.sp) x := by
  obtain ⟨raw, op, hf, hd, _, run⟩ := step_inv step
  simp only [stackEdgeOk, hf, Option.bind_some, hd] at ok
  cases hsp : spStep op with
  | none => simp [hsp] at ok
  | some d =>
    rw [spStep_sound run hsp]
    exact winLe_sound (by simpa [hsp] using ok) (inWin_shift d hx)

/-- The runtime part of a generated edge certificate: every reached hardware step at a listed
exception PC takes an edge in the table. The table itself is only a list of candidates. -/
def JumpEdgesCover (E : SysEnv) (img : Image) (P : Dom) (initial : NoCompiler.ISA.RV64.Mixed.State)
    (exceptions : List Word) (edges : List (Word × Word)) : Prop :=
  ∀ b c, ReachedM E img P initial b → inP P b → exceptions.contains b.integer.pc = true →
    NoCompiler.ISA.RV64.Mixed.Step img Perm.top b c → (b.integer.pc, c.integer.pc) ∈ edges

theorem deadJump_of_edges {E : SysEnv} {img : Image} {P : Dom}
    {initial : NoCompiler.ISA.RV64.Mixed.State} {exceptions : List Word} {edges : List (Word × Word)} {K : DeadMap}
    (check : edges.all (fun (p, q) => vLe (vAt K q) (postV img.fetch K p)) = true)
    (covers : JumpEdgesCover E img P initial exceptions edges) :
    DeadJumpHyp E img P initial K exceptions :=
  fun b c hr hv hm step => List.all_eq_true.mp check _ (covers b c hr hv hm step)

theorem deadStackJump_of_edges {E : SysEnv} {img : Image} {P : Dom}
    {initial : NoCompiler.ISA.RV64.Mixed.State} {exceptions : List Word} {edges : List (Word × Word)} {S : StackMap}
    (check : edges.all (fun (p, q) => stackEdgeOk img.fetch S p q) = true)
    (covers : JumpEdgesCover E img P initial exceptions edges) :
    DeadStackJumpHyp E img P initial S exceptions :=
  fun b c hr hv hm step _ hx =>
    stackEdgeOk_sound (List.all_eq_true.mp check _ (covers b c hr hv hm step)) step hx

end NoCompiler.Deployment.RV64
