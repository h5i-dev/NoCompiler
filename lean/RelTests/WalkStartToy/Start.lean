import RelTests.WalkStartToy.Conn0
import RelTests.WalkStartToy.Mem
import NoCompiler.Rel.WalkFrame
import NoCompiler.Deployment.LinuxRV64
/-!
From the kernel's initial state to `main`: `_start` (0x1113c: `mv a0, sp; li ra, 0; j main`) takes
any Linux initial state (`LinuxRV64.initial`, `Linux.Legal`) to an admitted start of `main`
(`Entry`, `sig_main`'s precondition with `ρ = sp`, the `argc` word), and the permission of that
start (the borrowed `argc` word and `main`'s 16-byte frame) misses `f`'s code bytes `R`.
-/
set_option maxRecDepth 100000
namespace RelTests.WalkStartToy.Start
open NoCompiler NoCompiler.Typed NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.Walk

def i1 : Instr := .iop .addi 10 2 0
def i2 : Instr := .iop .addi 1 0 0
def i3 : Instr := .jal 0 0x1fffc0#21

theorem w1 : W.instr 0x1113c#64 = some i1 := by decide +kernel
theorem w2 : W.instr 0x11140#64 = some i2 := by decide +kernel
theorem w3 : W.instr 0x11144#64 = some i3 := by decide +kernel
theorem w1' : Conn0.W'.instr 0x1113c#64 = some i1 := by decide +kernel
theorem w2' : Conn0.W'.instr 0x11140#64 = some i2 := by decide +kernel
theorem w3' : Conn0.W'.instr 0x11144#64 = some i3 := by decide +kernel

def st1 (s : State) : State := (s.setReg 10 (evalI .addi (s.reg 2) ((0 : BitVec 12).signExtend 64))).setPc (s.pc + 4)
def st2 (s : State) : State :=
  ((st1 s).setReg 1 (evalI .addi ((st1 s).reg 0) ((0 : BitVec 12).signExtend 64))).setPc ((st1 s).pc + 4)
def st3 (s : State) : State := ((st2 s).setReg 0 ((st2 s).pc + 4)).setPc 0x11104#64

theorem x1 (s : State) : exec i1 s = some (st1 s) := by unfold exec; rfl
theorem x2 (s : State) : exec i2 (st1 s) = some (st2 s) := by unfold exec; rfl
theorem x3 (s : State) (hpc : s.pc = 0x1113c#64) : exec i3 (st2 s) = some (st3 s) := by
  have : (st2 s).pc = 0x11144#64 := by simp [st2, st1, State.setPc, hpc, State.setReg]
  simp only [exec, i3, jumpTo, this]
  rfl

theorem pc1 (s : State) : (st1 s).pc = s.pc + 4 := by simp [st1, State.setPc]
theorem pc2 (s : State) : (st2 s).pc = s.pc + 4 + 4 := by simp [st2, st1, State.setPc, State.setReg]
theorem exit1 (s : State) : (st1 s).exit = s.exit := by simp [st1, State.setPc, State.setReg]
theorem exit2 (s : State) : (st2 s).exit = s.exit := by
  simp [st2, State.setPc, State.setReg, ← exit1 s]
theorem exit3 (s : State) : (st3 s).exit = s.exit := by
  simp [st3, State.setPc, State.setReg, ← exit2 s]
theorem pc3 (s : State) : (st3 s).pc = 0x11104#64 := by simp [st3, State.setPc]
theorem a0_3 (s : State) : (st3 s).reg 10 = s.reg 2 := by
  simp [st3, st2, st1, State.setPc, State.setReg, State.reg, State.upd, evalI]
theorem ra_3 (s : State) : (st3 s).reg 1 = 0 := by
  simp [st3, st2, st1, State.setPc, State.setReg, State.reg, State.upd, evalI]
theorem sp_3 (s : State) : (st3 s).reg 2 = s.reg 2 := by
  simp [st3, st2, st1, State.setPc, State.setReg, State.reg, State.upd, evalI]

theorem region_range {r : Region} {x : Word} (h : r.mem x) (hb : r.base.toNat + r.size ≤ 2 ^ 64) :
    r.base.toNat ≤ x.toNat ∧ x.toNat < r.base.toNat + r.size := by
  unfold Region.mem at h
  have e : x = r.base + (x - r.base) := by bv_omega
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_add] at this
  have := x.isLt
  omega

/-- The logical arguments of `main` at its start: `ρ = sp`, `x = a1`. -/
def arg (s : State) : Val × TokFp :=
  (fun v => if v = 0 then ((s.reg 2).toNat : Int) else if v = 1 then (((st3 s).reg 11).toNat : Int) else 0,
    fun _ => [])

theorem start_entry (s : State) (live : s.exit = none) (sp16 : aligned (s.reg 2) 16) :
    Entry Typed.Dmain Typed.fn_main.entry (st3 s) :=
  ⟨by rw [pc3]; rfl, by rw [exit3]; exact live, by rw [ra_3]; decide, by rw [ra_3]; decide,
    by rw [sp_3]; exact sp16⟩

theorem start_pre (TE : TokEnv) (s : State) (sp16 : aligned (s.reg 2) 16) (lo : 16 ≤ (s.reg 2).toNat)
    (hi : (s.reg 2).toNat + 8 ≤ 2 ^ 64) : (Typed.sig_main.spec TE).pre (arg s) (st3 s) := by
  have sp := sp_3 s
  have a0 := a0_3 s
  unfold aligned at sp16
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [Typed.sig_main, RelTests.WalkZoneToy.Typed.sig_main, List.mem_cons, List.mem_nil_iff,
      or_false] at hp
    rcases hp with rfl | rfl <;> simp [HasInt, IExpr.eval, arg, a0]
  · simp [Typed.sig_main, RelTests.WalkZoneToy.Typed.sig_main, Constr.holds, Constr.eval, IExpr.eval, arg]
    omega
  · intro c hc
    simp [Typed.sig_main, RelTests.WalkZoneToy.Typed.sig_main, Sig.entryCaps] at hc
    subst hc
    simp [Cap.valid, IExpr.eval, arg, Constr.holds, Constr.eval]
    omega
  · intro i j hi hj ne
    simp [Typed.sig_main, RelTests.WalkZoneToy.Typed.sig_main, Sig.entryCaps] at hi hj
    omega
  · intro c hc x hx hst
    simp [Typed.sig_main, RelTests.WalkZoneToy.Typed.sig_main, Sig.entryCaps] at hc
    subst hc
    simp [Cap.fp, Cap.regions, Constr.eval, BytesCap.region, IExpr.eval, arg] at hx
    have r1 := region_range hx (by simp; omega)
    have r2 := region_range hst (by
      simp only [Spec.stackRegion, sp, Typed.sig_main, RelTests.WalkZoneToy.Typed.sig_main]
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega)
    simp only [Spec.stackRegion, sp, Typed.sig_main, RelTests.WalkZoneToy.Typed.sig_main] at r2
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)] at r2
    simp at r1 r2
    omega
  · simp [Typed.sig_main, RelTests.WalkZoneToy.Typed.sig_main, sp]; omega

/-- The start's permission (the `argc` word and the 16-byte frame below sp) misses `f`'s code. -/
theorem avoid (TE : TokEnv) (s : State) (lo : 16 ≤ (s.reg 2).toNat) (hi : (s.reg 2).toNat + 8 ≤ 2 ^ 64)
    (hdis : 0x1113c + 16 ≤ (s.reg 2).toNat ∨ (s.reg 2).toNat + 8 ≤ 0x11120) :
    ∀ x, ((Typed.sig_main.spec TE).perm (arg s) (st3 s)).readable x → ¬ R.mem x := by
  have sp := sp_3 s
  intro x ⟨r, hr, hx⟩ hR
  have rR := region_range hR (by decide)
  simp only [R] at rR
  simp [Spec.perm, Sig.spec, Typed.sig_main, RelTests.WalkZoneToy.Typed.sig_main, Sig.readRegions,
    Sig.writeRegions, Sig.entryCaps, Cap.exclusive, Cap.regions, Constr.eval, BytesCap.region,
    IExpr.eval, arg] at hr
  have le16 : (16#64 : Word) ≤ s.reg 2 := by rw [BitVec.le_def]; simp; omega
  rcases hr with rfl | rfl
  · have r1 := region_range hx (by simp; omega)
    simp at r1
    simp at rR
    omega
  · have r2 := region_range hx (by
      simp only [Spec.stackRegion, sp]
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega)
    simp only [Spec.stackRegion, sp] at r2
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)] at r2
    simp at r2 rR
    omega

end RelTests.WalkStartToy.Start
