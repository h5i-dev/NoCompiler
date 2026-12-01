import NoCompiler.A64.Rel.SoundMem

/-!
Each instruction class: the symbolic step covers the machine step (`Gen.Covers`).
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

abbrev Cov (ρ : Env) (s' : Arm64.State) (r : Res) : Prop := Rel.Gen.Covers mach 30 ρ s' r

theorem writeReg_pc (s : Arm64.State) (w : Width) (r : Arm64.Reg) (v : Word) :
    (s.writeReg w r v).pc = s.pc := by cases r <;> rfl

theorem writeReg64_pc (s : Arm64.State) (r : Arm64.Reg) (v : Word) :
    (s.writeReg64 r v).pc = s.pc := by cases r <;> rfl

/-- The hypotheses every class lemma takes. -/
structure Ctx (ld : LdOp → Tm → Tm → Tm) (ρ : Env) (σ : Side) (s : Arm64.State) (p : Word) : Prop where
  ld : ∀ op m a, (ld op m a).eval ρ = (Tm.ld op m a).eval ρ
  rep : Rep ρ σ s
  pc : s.pc = p

section
variable {ld : LdOp → Tm → Tm → Tm} {ρ : Env} {σ : Side} {s : Arm64.State} {p : Word}

theorem cov_ldr (C : Ctx ld ρ σ s p) (w : Width) (sz : MemWidth) (signed : Bool) (rt : Arm64.Reg)
    (addr : AddrMode) (hs : (exec (.ldr w sz signed rt addr) s).status = .Running) :
    Cov ρ (exec (.ldr w sz signed rt addr) s) (step1 ld p (.ldr w sz signed rt addr) σ) := by
  rw [exec_ldr_ok w sz signed rt addr s hs C.rep.2.1]
  have hok := addrT_ok C.rep addr
  have hw := rep_wb C.rep hok
  have hv := ld_W C.ld C.rep sz signed (ea := (addrT σ addr).1) hok.1
  have r := rep_ldDest hw w sz signed rt hv
  have r2 := rep_advance r (p := p) (by rw [writeReg_pc, wbS_pc, C.pc])
  exact r2

theorem cov_str (C : Ctx ld ρ σ s p) (sz : MemWidth) (rt : Arm64.Reg) (addr : AddrMode)
    (hs : (exec (.str sz rt addr) s).status = .Running) :
    Cov ρ (exec (.str sz rt addr) s) (step1 ld p (.str sz rt addr) σ) := by
  rw [exec_str_ok sz rt addr s hs C.rep.2.1]
  have hok := addrT_ok C.rep addr
  have hm : (Tm.st sz.bytes σ.mem (addrT σ addr).1 (rd64 σ rt)).M ρ =
      view (s.mem.writeSized sz (evalAddrMode s addr).1 (s.readReg64 rt)) := by
    rw [Tm.M_st, C.rep.memEq, hok.1, rd64_W C.rep, view_writeSized]
  have h1 := rep_setMem C.rep hm
  have hok' : AddrOk ρ (addrT σ addr) (evalAddrMode s addr) := hok
  have hw := rep_wb (σ := { σ with mem := .st sz.bytes σ.mem (addrT σ addr).1 (rd64 σ rt) }) h1
    (p := (addrT σ addr)) hok'
  exact rep_advance hw (p := p) (by rw [wbS_pc, ← C.pc]; rfl)

theorem cov_ldp (C : Ctx ld ρ σ s p) (w : Width) (signed : Bool) (rt1 rt2 : Arm64.Reg)
    (addr : AddrMode) (hs : (exec (.ldp w signed rt1 rt2 addr) s).status = .Running) :
    Cov ρ (exec (.ldp w signed rt1 rt2 addr) s) (step1 ld p (.ldp w signed rt1 rt2 addr) σ) := by
  rw [exec_ldp_ok w signed rt1 rt2 addr s hs C.rep.2.1]
  have hok := addrT_ok C.rep addr
  have hw := rep_wb C.rep hok
  have hv1 := ld_W C.ld C.rep (pairSz w signed) signed (ea := (addrT σ addr).1) hok.1
  have hea2 : (nf (.rop .add (addrT σ addr).1 (.lit (pairStep w signed)))).W ρ =
      (evalAddrMode s addr).1 + pairStep w signed := by
    rw [nf_W]; simp only [Tm.W_rop, evalR, Tm.W_lit, hok.1]
  have hv2 := ld_W C.ld C.rep (pairSz w signed) signed hea2
  have r1 := rep_ldDest hw (if signed then .W64 else w) (pairSz w signed) signed rt1 hv1
  have r2 := rep_ldDest r1 (if signed then .W64 else w) (pairSz w signed) signed rt2 hv2
  exact rep_advance r2 (p := p) (by rw [writeReg_pc, writeReg_pc, wbS_pc, C.pc])

theorem cov_stp (C : Ctx ld ρ σ s p) (w : Width) (rt1 rt2 : Arm64.Reg) (addr : AddrMode)
    (hs : (exec (.stp w rt1 rt2 addr) s).status = .Running) :
    Cov ρ (exec (.stp w rt1 rt2 addr) s) (step1 ld p (.stp w rt1 rt2 addr) σ) := by
  rw [exec_stp_ok w rt1 rt2 addr s hs C.rep.2.1]
  have hok := addrT_ok C.rep addr
  have hea2 : (nf (.rop .add (addrT σ addr).1 (.lit (pairStep w false)))).W ρ =
      (evalAddrMode s addr).1 + pairStep w false := by
    rw [nf_W]; simp only [Tm.W_rop, evalR, Tm.W_lit, hok.1]
  have hm : (Tm.st (pairSz w false).bytes (.st (pairSz w false).bytes σ.mem (addrT σ addr).1 (rd64 σ rt1))
        (nf (.rop .add (addrT σ addr).1 (.lit (pairStep w false)))) (rd64 σ rt2)).M ρ =
      view ((s.mem.writeSized (pairSz w false) (evalAddrMode s addr).1 (s.readReg64 rt1)).writeSized
          (pairSz w false) ((evalAddrMode s addr).1 + pairStep w false) (s.readReg64 rt2)) := by
    rw [Tm.M_st, Tm.M_st, C.rep.memEq, hok.1, hea2, rd64_W C.rep, rd64_W C.rep, view_writeSized,
      view_writeSized]
  have h1 := rep_setMem C.rep hm
  have hw := rep_wb h1 (p := (addrT σ addr)) hok
  exact rep_advance hw (p := p) (by rw [wbS_pc, ← C.pc]; rfl)

end

end NoCompiler.A64.Rel
