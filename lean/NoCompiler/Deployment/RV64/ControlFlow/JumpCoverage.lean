import NoCompiler.Deployment.RV64.Address.Basic
import NoCompiler.Deployment.RV64.DynamicEntry
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context

/-- Each selected indirect transfer is preceded by a hardware step starting at a listed upper
immediate. The contract supplies provenance of the source register along the original run. -/
def PairJumpCoverage (E : SysEnv) (img : NoCompiler.ISA.RV64.Mixed.Image) (P : Dom) (s0 : NoCompiler.ISA.RV64.Mixed.State)
    (sensitive : Word → Prop) (pairs : List (Word × Word × Word)) : Prop :=
  ∀ b c, ReachedM E img P s0 b → inP P b → NoCompiler.ISA.RV64.Mixed.Step img Perm.top b c →
    Dynamic img b → live c → sensitive c.integer.pc →
    ∃ a q t, (a.integer.pc, q, t) ∈ pairs ∧ ReachedM E img P s0 a ∧ NoCompiler.ISA.RV64.Mixed.Step img Perm.top a b

/-- The certificate supplies each jump's source and target for the covered transfers. -/
theorem PairJumpCoverage.edge {E : SysEnv} {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Dom}
    {s0 : NoCompiler.ISA.RV64.Mixed.State} {sensitive : Word → Prop} {pairs : List (Word × Word × Word)}
    (cover : PairJumpCoverage E img P s0 sensitive pairs)
    (check : pairs.all (fun (p, q, t) => pairJump img.fetch p == some (q, t)) = true)
    {b c : NoCompiler.ISA.RV64.Mixed.State} (reach : ReachedM E img P s0 b) (running : inP P b)
    (step : NoCompiler.ISA.RV64.Mixed.Step img Perm.top b c) (dy : Dynamic img b) (liveC : live c)
    (target : sensitive c.integer.pc) : ∃ p, (p, b.integer.pc, c.integer.pc) ∈ pairs := by
  obtain ⟨a, q, t, hmem, _hreach, hstep⟩ := cover b c reach running step dy liveC target
  have hc := beq_iff_eq.mp (List.all_eq_true.mp check _ hmem)
  obtain ⟨hb, ht⟩ := pairJump_sound hc hstep step
  exact ⟨a.integer.pc, hb ▸ ht ▸ hmem⟩

/-- Checked pairs account for entry and call-site obligations in a protected region. -/
theorem jumpHyp_of_edge {E : SysEnv} {img : NoCompiler.ISA.RV64.Mixed.Image} {P D : Dom} {e : Word}
    {s0 : NoCompiler.ISA.RV64.Mixed.State} {sites : List Word} {sensitive : Word → Prop}
    {pairs : List (Word × Word × Word)}
    (cover : PairJumpCoverage E img P s0 sensitive pairs)
    (check : pairs.all (fun (p, q, t) => pairJump img.fetch p == some (q, t)) = true)
    (zone : ∀ x, D.mem x → sensitive x) (entry : D.mem e)
    (table : ∀ p q t, (p, q, t) ∈ pairs → D.mem t → t = e ∧ q ∈ sites) :
    JumpEntryHyp E img P s0 D e ∧ JumpCallHyp E img P s0 D e sites := by
  constructor
  · intro b c reach run _ st dy livest hc
    obtain ⟨p, hp⟩ := cover.edge check reach run st dy livest (zone _ hc)
    exact (table _ _ _ hp hc).1
  · intro b c reach run _ st dy livest ht
    have hc : D.mem c.integer.pc := ht.symm ▸ entry
    obtain ⟨p, hp⟩ := cover.edge check reach run st dy livest (zone _ hc)
    exact (table _ _ _ hp hc).2

/-- Dynamic entries to exceptions are excluded by the checked pairs and syscall predecessors. -/
theorem dynXHyp_of_edge {E : SysEnv} {img : NoCompiler.ISA.RV64.Mixed.Image} {P : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State}
    {sensitive : Word → Prop} {pairs : List (Word × Word × Word)} {X : List Word}
    {foot : State → Word → Prop} {regs : State → List Reg}
    (cover : PairJumpCoverage E img P s0 sensitive pairs)
    (check : pairs.all (fun (p, q, t) => pairJump img.fetch p == some (q, t)) = true)
    (zone : ∀ x ∈ X, sensitive x) (table : ∀ p q t, (p, q, t) ∈ pairs → t ∉ X)
    (hloc : EnvRegs E foot regs)
    (resume : ∀ x ∈ X, noEcall img.fetch (x - 4) = true) :
    DynXHyp E img P s0 X := by
  intro b c reach run st dy livest hx
  rcases st with step | ⟨hf, _, rfl⟩
  · obtain ⟨p, hp⟩ := cover.edge check reach run step dy livest (zone _ hx)
    exact table _ _ _ hp hx
  · have hn := resume _ hx
    have hpc := hloc.2 b.integer livest
    change noEcall img.fetch ((E.next b.integer).pc - 4) = true at hn
    rw [hpc, BitVec.add_sub_cancel] at hn
    simp [noEcall, hf] at hn

end NoCompiler.Deployment.RV64
