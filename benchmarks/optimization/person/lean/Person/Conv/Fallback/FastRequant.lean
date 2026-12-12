import Person.Conv.Fallback.Basic
import Person.Generated.Mask.Requant
import Person.Requant.Region
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # The fallback (guard false) with the fast requant: `cRF`

The original's body runs in lockstep with the candidate's as in `Person.Conv.Fallback.Lockstep.lockstep`
(the same instructions there); at each requant call the candidate runs the fast requant
(`Person.RqFastL4.codeR`) where the original runs its own. That segment: `region_equiv` from the
original's state at the call (both sides from the same state) relates the original's requant run
to a fast one, and a lockstep of the fast requant (`codeR` reads none of `t0..t6`, `a4..a7` before
writing them: the table `Person.Generated.Mask.Requant`, `nocompiler equiv dev fn-mask` over
`benchmarks/optimization/person/requant/requant_fast_pad.s` linked at `0x8dbf4`) carries it to the candidate's state. After
it the two may differ in `a1..a7` (`region_equiv` does not observe them; the body writes them
before reading them, in the table with `--clobber 11..17`).

The hypothesis beyond `fallback_same`'s: `RqPre T s`, requant's signature precondition (`fn_rq`:
the shift in `[-31, 31]`, the sign-extended arguments) at each call reached on the original's run
(the function-level counterpart of the whole-program `EntryHypE`).
-/

set_option maxRecDepth 100000

namespace Person.ConvFn
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context NoCompiler.Deployment.RV64
open NoCompiler.Machine NoCompiler.Rel.Replacement NoCompiler.ISA.RV64.Rel.Replacement.Congr NoCompiler.Logic
open Person.ConvHot (Drc ec Dq)
open Person.Conv.FinalImage (cLc)
open Person.ConvGuard (codeI eI certAlI stepA stepA_pc)
open Person.Conv.Fallback.Lockstep (Inv M Zof inRD inPro inRQ vLeR vLeR_sound pcs succs exec_succ
  exec_jalr step_rel)
open Person.Generated.Mask.Conv (calls exits)
open Person.RqFastL4 (codeL codeR fnL fnR obsV region_equiv)

/-! ## Runs -/

theorem step_det {c : Code} {x a b : State} (h1 : stepOf c x a) (h2 : stepOf c x b)
    (hne : c.instr x.pc ≠ some .ecall) : a = b := by
  cases h1 with
  | exec _ hi _ he =>
    cases h2 with
    | exec _ hi' _ he' => rw [hi] at hi'; cases hi'; rw [he] at he'; cases he'; rfl
    | sys _ hi' _ _ => exact absurd hi' hne
  | sys _ hi _ _ => exact absurd hi hne

theorem run_split {c : Code} {D1 D2 : Dom} (hsub : ∀ u, inDom D2 u → inDom D1 u) {x x' : State}
    (run : Core.Run (stepOf c) (inDom D1) x x') :
    ∃ xr, Core.Run (stepOf c) (inDom D2) x xr ∧ Core.Run (stepOf c) (inDom D1) xr x' ∧
      Core.Steps (stepOf c) (inDom D1) x xr := by
  induction run with
  | done hn => exact ⟨_, .done (fun h => hn (hsub _ h)), .done hn, .refl _⟩
  | @step x x1 x' hin st rest ih =>
    by_cases h2 : inDom D2 x
    · obtain ⟨xr, h1, h3, h4⟩ := ih
      exact ⟨xr, .step h2 st h1, h3, .step hin st h4⟩
    · exact ⟨x, .done h2, .step hin st rest, .refl _⟩

theorem run_code {c1 c2 : Code} {D : Dom} (hag : Person.Conv.Code.instrEqDomB c1 c2 D = true)
    {x x' : State} (run : Core.Run (stepOf c1) (inDom D) x x') : Core.Run (stepOf c2) (inDom D) x x' := by
  induction run with
  | done hn => exact .done hn
  | step hin st _ ih =>
    exact .step hin (Person.Conv.Compose.step_code (Person.Conv.Code.instrEqDom_sound hag _ hin) st) ih

theorem dq_sub : ∀ u, inDom Dq u → inDom Drc u := fun _ h => ⟨Person.ConvHot.dq_drc _ h.1, h.2⟩

/-! ## The tables -/

theorem eq_dqL : Person.Conv.Code.instrEqDomB cLc codeL Dq = true := by native_decide
theorem eq_dqR : Person.Conv.Code.instrEqDomB codeR cRF Dq = true := by native_decide
theorem entry_eq : fnL.entry = 0x8dbf4#64 := by native_decide
theorem dq_eq : Dq = regionDL fnL [] := rfl

def tDead : List Reg := [5, 6, 7, 28, 29, 30, 31]

def Vt : NoCompiler.ISA.RV64.Lowering.Reg → Bool
  | none => true
  | some r => !tDead.contains r

def MR (p : Word) : NoCompiler.ISA.RV64.Lowering.Reg → Bool
  | none => true
  | some r => !((Person.Generated.Mask.Requant.K.lookup p).getD []).contains r

def inQ (p : Word) : Bool := (Person.Generated.Mask.Requant.K.map Prod.fst).contains p

def kindOk (p : Word) (i : Instr) (a : Ab NoCompiler.ISA.RV64.Lowering.Reg) : Bool :=
  match i with
  | .jalr rd rs1 off => rd == 0 && rs1 == 1 && off == 0 && vLeR Vt a.1
  | .jal .. => false
  | .branch .. => false
  | _ => inQ (p + 4) && vLeR (MR (p + 4)) a.1

def okR (p : Word) : Bool :=
  match codeR.instr p with
  | none => false
  | some i =>
    match NoCompiler.ISA.RV64.Lowering.lower i with
    | none => false
    | some ops =>
      match postList (fun _ => 1) true (MR p) (fun _ => true) ops with
      | none => false
      | some a => i != .ecall && instrDst i != some 1 && kindOk p i a

def rqOk (p : Word) : Bool := okR p && decide (Dq.mem p)

theorem rq_ok : (Person.Generated.Mask.Requant.K.map Prod.fst).all rqOk = true := by native_decide

/-- At the calls: the target is requant's entry, the return site outside requant, aligned, and
    there the registers that agree are observed by `region_equiv` and not `t0..t6`; at requant's
    entry the agreeing registers are those of the fast requant's table. -/
def callsOk : Bool :=
  Person.Conv.Fallback.Lockstep.rets.all (fun r => !decide (Dq.mem r) && r.toNat % 4 == 0 && inRQ r == false &&
    inPro r == false && vLeR (M r) (fun x => obsV x && Vt x)) &&
  vLeR (MR 0x8dbf4#64) (M 0x8dbf4#64) && inQ 0x8dbf4#64 && inPro 0x8dbf4#64 == false

theorem calls_ok : callsOk = true := by native_decide

/-- `sp` stays 16-aligned: no instruction of the body or requant writes it but `addi sp, sp, k`
    with `16 ∣ k`. -/
def spOkAt (p : Word) : Bool :=
  match cLc.instr p with
  | none => true
  | some (.iop .addi rd rs1 imm) =>
    rd != 2 || (rs1 == 2 && (imm.signExtend 64).toNat % 16 == 0)
  | some i => instrDst i != some 2

def bodyOk (p : Word) : Bool := spOkAt p && (inRQ p || decide (bodyD.mem p)) &&
  (!decide (Dq.mem p) || (inRQ p && !exits.contains p)) && (!inRQ p || decide (Dq.mem p)) &&
  (!inRQ p || (Person.Conv.Fallback.Lockstep.succsAt p).all
    (fun q => inRQ q || Person.Conv.Fallback.Lockstep.rets.contains q))

theorem body_ok : pcs.all bodyOk = true := by native_decide

theorem body_of {p : Word} (h : inRD p = true) : bodyOk p = true :=
  List.all_eq_true.mp body_ok p (List.contains_iff_mem.mp h)

theorem okR_of {p : Word} (h : inQ p = true) : rqOk p = true :=
  List.all_eq_true.mp rq_ok p (List.contains_iff_mem.mp h)

/-! ## `sp` -/

theorem sp_step {x x1 : State} (hrd : inRD x.pc = true) (st : stepOf cLc x x1)
    (hsp : aligned (x.reg 2) 16) : aligned (x1.reg 2) 16 := by
  have hb := body_of hrd
  simp only [bodyOk, Bool.and_eq_true] at hb
  have hs := hb.1.1.1.1
  cases st with
  | sys _ hi _ _ =>
    have := (Person.Conv.Fallback.Lockstep.atOk hrd)
    obtain ⟨i, _, _, ok⟩ := this
    rw [ok.instr] at hi; cases hi; exact absurd rfl ok.ne
  | @exec i _ hi _ he =>
    unfold spOkAt at hs
    rw [hi] at hs
    by_cases hd : instrDst i = some 2
    · cases i with
      | iop op rd rs1 imm =>
        cases op with
        | addi =>
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at hs
          have hrd2 : rd = 2 := by simpa [instrDst] using hd
          rcases hs with h | ⟨h1, h2⟩
          · exact absurd hrd2 h
          · subst hrd2 h1
            simp only [exec, Option.some.injEq] at he
            subst he
            have e : ((x.setReg 2 (evalI .addi (x.reg 2) (imm.signExtend 64))).setPc (x.pc + 4)).reg 2 =
                evalI .addi (x.reg 2) (imm.signExtend 64) := reg_setReg_self (s := x) (by decide)
            rw [e]
            simp only [evalI, aligned, BitVec.toNat_add] at hsp ⊢
            omega
        | _ => simp [instrDst] at hd; simp_all [instrDst]
      | _ => simp_all [instrDst]
    · rw [exec_reg_other he hd]; exact hsp

/-! ## The fast requant in lockstep -/

theorem missFalse (e : Ev 64) : MissesRd (fun _ : Word => False) e := by
  cases e <;> simp [MissesRd]

theorem ret_target {r : Word} (h : aligned r 4) : (r + (0 : BitVec 12).signExtend 64) &&& ~~~1#64 = r := by
  have h' : r % 4#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_umod, BitVec.toNat_ofNat]
    exact h
  have : (0 : BitVec 12).signExtend 64 = 0#64 := by decide
  rw [this]
  bv_decide

theorem lockR {u u' : State} (run : Core.Run (stepOf codeR) (inDom Dq) u u') :
    ∀ v, inQ u.pc = true → ¬ Dq.mem (u.reg 1) → aligned (u.reg 1) 4 → u.exit = none →
      MAgree (MR u.pc) (fun _ => true) (fun _ => False) (NoCompiler.ISA.RV64.Lowering.view u) (NoCompiler.ISA.RV64.Lowering.view v) →
      ∃ v', Core.Run (stepOf codeR) (inDom Dq) v v' ∧
        MAgree Vt (fun _ => true) (fun _ => False) (NoCompiler.ISA.RV64.Lowering.view u') (NoCompiler.ISA.RV64.Lowering.view v') := by
  induction run with
  | done hn =>
    intro v hq _ _ hl _
    have h := okR_of hq
    simp only [rqOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact absurd ⟨h.2, hl⟩ hn
  | @step x x1 x' hin st rest ih =>
    intro v hq hra hal hl ag
    have h := okR_of hq
    simp only [rqOk, Bool.and_eq_true] at h
    have h := h.1
    unfold okR at h
    split at h
    · cases h
    rename_i i hi
    split at h
    · cases h
    rename_i ops hlow
    split at h
    · cases h
    rename_i a hp
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨hne, hdst⟩, hk⟩ := h
    have hx1 : exec i x = some x1 := by
      cases st with
      | exec _ hi' _ he => rw [hi] at hi'; cases hi'; exact he
      | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; exact absurd rfl hne
    obtain ⟨v1, sv, ag1⟩ := step_congrVZ st hi hi hne hlow hp ag (fun e _ => missFalse e)
    have hpv : v.pc = x.pc := ag.pc.symm
    have hinv : inDom Dq v := by
      have hex : v.exit = x.exit := by
        have := ag.aux; simp only [NoCompiler.ISA.RV64.Lowering.view, Prod.mk.injEq] at this; exact this.2.2.symm
      exact ⟨hpv ▸ hin.1, hex ▸ hin.2⟩
    by_cases hj : ∃ rd rs1 off, i = .jalr rd rs1 off
    · obtain ⟨rd, rs1, off, rfl⟩ := hj
      simp only [kindOk, Bool.and_eq_true, beq_iff_eq] at hk
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, hv⟩ := hk
      subst h0 h1 h2
      obtain ⟨hpc1, -⟩ := exec_jalr hx1
      rw [ret_target hal] at hpc1
      have hn1 : ¬ inDom Dq x1 := fun h => hra (hpc1 ▸ h.1)
      have hx' : x' = x1 := by
        cases rest with
        | done _ => rfl
        | step h _ _ => exact absurd h hn1
      subst hx'
      have hn1v : ¬ inDom Dq v1 := by
        intro h; apply hn1
        have hp : x'.pc = v1.pc := ag1.pc
        have hx : x'.exit = v1.exit := by
          have := ag1.aux; simp only [NoCompiler.ISA.RV64.Lowering.view, Prod.mk.injEq] at this; exact this.2.2
        exact ⟨hp ▸ h.1, hx ▸ h.2⟩
      exact ⟨v1, .step hinv sv (.done hn1v),
        ⟨fun r hr => ag1.reg r (vLeR_sound hv r hr), fun _ _ => rfl, ag1.mem, ag1.pc, ag1.aux⟩⟩
    · have hj' : ∀ rd rs1 off, i ≠ .jalr rd rs1 off := fun rd rs1 off e => hj ⟨rd, rs1, off, e⟩
      have hnext : inQ (x.pc + 4) = true ∧ vLeR (MR (x.pc + 4)) a.1 = true ∧
          succs x.pc i = [x.pc + 4] := by
        cases i <;> simp_all [kindOk, succs]
      have hpc1 : x1.pc = x.pc + 4 := by
        have := exec_succ hx1 hj'; rw [hnext.2.2] at this; simpa using this
      have hra1 : x1.reg 1 = x.reg 1 := exec_reg_other hx1 hdst
      obtain ⟨v', hv', ag'⟩ := ih v1 (hpc1 ▸ hnext.1) (hra1 ▸ hra) (hra1 ▸ hal)
        ((Person.Conv.Fallback.Lockstep.exec_exit hx1).trans hl)
        ⟨fun r hr => ag1.reg r (vLeR_sound hnext.2.1 r (hpc1 ▸ hr)), fun _ _ => rfl, ag1.mem,
          ag1.pc, ag1.aux⟩
      exact ⟨v', .step hinv sv hv', ag'⟩

theorem ret_facts {r : Word} (h : Person.Conv.Fallback.Lockstep.rets.contains r = true) :
    ¬ Dq.mem r ∧ aligned r 4 ∧ inRQ r = false ∧ inPro r = false ∧
      vLeR (M r) (fun x => obsV x && Vt x) = true := by
  have hc := calls_ok
  simp only [callsOk, Bool.and_eq_true] at hc
  have h0 := List.all_eq_true.mp hc.1.1.1 r (List.contains_iff_mem.mp h)
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at h0
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h0
  exact ⟨a1, a2, a3, a4, a5⟩

theorem entry_facts : vLeR (MR 0x8dbf4#64) (M 0x8dbf4#64) = true ∧ inQ 0x8dbf4#64 = true ∧
    inPro 0x8dbf4#64 = false := by
  have hc := calls_ok
  simp only [callsOk, Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨hc.1.1.2, hc.1.2, hc.2⟩

theorem rd_facts {p : Word} (h : inRD p = true) :
    (inRQ p = false → bodyD.mem p) ∧ (Dq.mem p → inRQ p = true ∧ exits.contains p = false) ∧
      (inRQ p = true → Dq.mem p) ∧
      (inRQ p = true → ∀ q ∈ Person.Conv.Fallback.Lockstep.succsAt p,
        inRQ q = true ∨ Person.Conv.Fallback.Lockstep.rets.contains q = true) := by
  have hb := body_of h
  simp only [bodyOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true] at hb
  obtain ⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩ := hb
  refine ⟨fun hq => ?_, fun hd => ?_, fun hq => ?_, fun hq => ?_⟩
  · rcases h1 with h1 | h1
    · rw [hq] at h1; cases h1
    · exact h1
  · rcases h2 with h2 | ⟨h2, h2'⟩
    · exact absurd hd h2
    · exact ⟨h2, h2'⟩
  · rcases h3 with h3 | h3
    · rw [hq] at h3; cases h3
    · exact h3
  · rcases h4 with h4 | h4
    · rw [hq] at h4; cases h4
    · exact h4

theorem R_refl (x : State) : Person.Conv.Fallback.Lockstep.R x x :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

/-- The original through requant: the invariant, `sp`'s alignment, and the return site. -/
theorem inv_run {x xr : State} (run : Core.Run (stepOf cLc) (inDom Dq) x xr) :
    Inv x → aligned (x.reg 2) 16 → inDom Dq x →
      Inv xr ∧ aligned (xr.reg 2) 16 ∧ Person.Conv.Fallback.Lockstep.rets.contains xr.pc = true := by
  induction run with
  | done hn => intro _ _ h; exact absurd h hn
  | @step x x1 xr' hin st rest ih =>
    intro hi hsp _
    have hf := rd_facts hi.rd
    obtain ⟨hrq, hne⟩ := hf.2.1 hin.1
    obtain ⟨_, _, _, _, hinv⟩ := step_rel (d := cLc) (y := x) rfl hi (R_refl x) st
      (fun h => by rw [hne] at h; cases h)
    obtain ⟨hinv1, hsa, _⟩ := hinv hne
    have hsp1 := sp_step hi.rd st hsp
    by_cases hd1 : inDom Dq x1
    · exact ih hinv1 hsp1 hd1
    · have hx : xr' = x1 := by
        cases rest with
        | done _ => rfl
        | step h _ _ => exact absurd h hd1
      subst hx
      refine ⟨hinv1, hsp1, ?_⟩
      rcases hf.2.2.2 hrq _ hsa with h | h
      · exact absurd ⟨(rd_facts hinv1.rd).2.2.1 h, hinv1.live⟩ hd1
      · exact h

structure NormS (x y : State) : Prop where
  inv : Inv x
  body : inRQ x.pc = false
  sp : aligned (x.reg 2) 16
  rel : Person.Conv.Fallback.Lockstep.R x y

/-- **The requant segment**: from a call's entry into requant, the original's run of its requant
    and the candidate's of the fast one end related at the return site. -/
theorem segment (T : Typed.TokEnv) {x1 y1 x' : State} (hi : Inv x1) (hq : x1.pc = 0x8dbf4#64)
    (hsp : aligned (x1.reg 2) 16) (hpre : ∃ a : Logic.Val × Typed.TokFp, fnL.sig.Pre T a.1 a.2 x1)
    (hr : Person.Conv.Fallback.Lockstep.R x1 y1) (run : Core.Run (stepOf cLc) (inDom Drc) x1 x') :
    ∃ xr yr, Core.Run (stepOf cLc) (inDom Dq) x1 xr ∧
      Core.Steps (stepOf cRF) (inDom Drc) y1 yr ∧ NormS xr yr := by
  obtain ⟨xr, hq1, _, _⟩ := run_split dq_sub run
  have hrq : inRQ x1.pc = true := by rw [hq]; native_decide
  have hdq : Dq.mem x1.pc := (rd_facts hi.rd).2.2.1 hrq
  obtain ⟨hinvr, hspr, hretr⟩ := inv_run hq1 hi hsp ⟨hdq, hi.live⟩
  have hra := hi.ra.2 hrq
  obtain ⟨hraD, hraA, _, _, _⟩ := ret_facts hra
  have runL : Core.Run (stepOf codeL) (inDom (regionDL fnL [])) x1 xr := run_code eq_dqL hq1
  have heL : Entry (regionDL fnL []) fnL.entry x1 := ⟨hq.trans entry_eq.symm, hi.live, hraD, hraA, hsp⟩
  obtain ⟨_, seg⟩ := region_equiv T (fun _ => False) x1 x1 heL
    (by obtain ⟨a, ha⟩ := hpre; exact ⟨a, ha, fun _ _ h => h⟩)
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  obtain ⟨r', hr', agR⟩ := seg xr runL
  obtain ⟨hmr, hinq, hpro⟩ := entry_facts
  have ag1 : MAgree (MR x1.pc) (fun _ => true) (fun _ => False) (NoCompiler.ISA.RV64.Lowering.view x1)
      (NoCompiler.ISA.RV64.Lowering.view y1) := by
    refine ⟨fun r h => hr.reg r ?_, fun _ _ => rfl, fun p _ => hr.mem p ?_, hr.pc, hr.aux⟩
    · rw [hq] at h ⊢; exact vLeR_sound hmr r h
    · intro hz; have h1 := hz.1; rw [hq, hpro] at h1; cases h1
  obtain ⟨yr, hyr, agY⟩ := lockR hr' y1 (hq ▸ hinq) hraD hraA hi.live ag1
  refine ⟨xr, yr, hq1, Person.ConvFn.steps_lift eq_dqR Person.ConvHot.dq_drc hyr,
    ⟨hinvr, (ret_facts hretr).2.2.1, hspr, ?_⟩⟩
  have hv := (ret_facts hretr).2.2.2.2
  refine ⟨fun r h => ?_, fun _ _ => rfl, fun p _ => (agR.mem p id).trans (agY.mem p id),
    agR.pc.trans agY.pc, agR.aux.trans agY.aux⟩
  have h2 := vLeR_sound hv r h
  simp only [Bool.and_eq_true] at h2
  exact (agR.reg r h2.1).trans (agY.reg r h2.2)

/-- The original inside requant, the candidate already at the return site. -/
def PendS (x y : State) : Prop := ∃ xr, Core.Run (stepOf cLc) (inDom Dq) x xr ∧ NormS xr y

/-- **The lockstep with the fast requant.** -/
theorem lockstepB (T : Typed.TokEnv) {x x' : State}
    (run : Core.Run (stepOf cLc) (inDom Drc) x x') :
    ∀ y, (NormS x y ∨ PendS x y) →
      (∀ u u1, Core.Steps (stepOf cLc) (inDom Drc) x u → exits.contains u.pc = true →
        stepOf cLc u u1 → ¬ Drc.mem u1.pc) →
      (∀ u, Core.Steps (stepOf cLc) (inDom Drc) x u → u.pc = 0x8dbf4#64 →
        ∃ a : Logic.Val × Typed.TokFp, fnL.sig.Pre T a.1 a.2 u) →
      ∃ y', Core.Run (stepOf cRF) (inDom Drc) y y' ∧
        MAgree (M 0) (fun _ => true) (fun _ => False) (NoCompiler.ISA.RV64.Lowering.view x') (NoCompiler.ISA.RV64.Lowering.view y') := by
  induction run with
  | done hn =>
    intro y hs _ _
    rcases hs with hn' | ⟨xr, hq, hn'⟩
    · exact absurd ⟨Person.Conv.Fallback.Lockstep.rd_drc hn'.inv.rd, hn'.inv.live⟩ hn
    · cases hq with
      | done _ => exact absurd ⟨Person.Conv.Fallback.Lockstep.rd_drc hn'.inv.rd, hn'.inv.live⟩ hn
      | step h _ _ => exact absurd (dq_sub _ h) hn
  | @step x x1 x' hin st rest ih =>
    intro y hs hx hpre
    have hx1 : ∀ u u1, Core.Steps (stepOf cLc) (inDom Drc) x1 u → exits.contains u.pc = true →
        stepOf cLc u u1 → ¬ Drc.mem u1.pc :=
      fun u u1 hs hu st' => hx u u1 (.step hin st hs) hu st'
    have hpre1 : ∀ u, Core.Steps (stepOf cLc) (inDom Drc) x1 u → u.pc = 0x8dbf4#64 →
        ∃ a : Logic.Val × Typed.TokFp, fnL.sig.Pre T a.1 a.2 u :=
      fun u hs hu => hpre u (.step hin st hs) hu
    have norm : NormS x y → ∃ y', Core.Run (stepOf cRF) (inDom Drc) y y' ∧
        MAgree (M 0) (fun _ => true) (fun _ => False) (NoCompiler.ISA.RV64.Lowering.view x')
          (NoCompiler.ISA.RV64.Lowering.view y') := by
      intro hn
      have hbody : bodyD.mem x.pc := (rd_facts hn.inv.rd).1 hn.body
      have hd : cRF.instr x.pc = cLc.instr x.pc :=
        (Person.Conv.Code.instrEqDom_sound eq_body x ⟨hbody, hn.inv.live⟩).symm
      have hexit : exits.contains x.pc = true → inRD x1.pc = false := by
        intro hc
        cases h : inRD x1.pc
        · rfl
        · exact absurd (Person.Conv.Fallback.Lockstep.rd_drc h) (hx x x1 (.refl _) hc st)
      obtain ⟨y1, sty, hr1, hlive1, hinv⟩ := step_rel hd hn.inv hn.rel st hexit
      have hiny : inDom Drc y := by
        have hpc : y.pc = x.pc := hn.rel.pc.symm
        have hex : y.exit = x.exit := by
          have := hn.rel.aux; simp only [NoCompiler.ISA.RV64.Lowering.view, Prod.mk.injEq] at this
          exact this.2.2.symm
        exact ⟨hpc ▸ hin.1, hex ▸ hin.2⟩
      cases hc : exits.contains x.pc
      · obtain ⟨hinv1, _, hrq1⟩ := hinv hc
        have hsp1 := sp_step hn.inv.rd st hn.sp
        cases hq1 : inRQ x1.pc
        · obtain ⟨y', hy', ag⟩ := ih y1 (.inl ⟨hinv1, hq1, hsp1, hr1⟩) hx1 hpre1
          exact ⟨y', .step hiny sty hy', ag⟩
        · rcases hrq1 hq1 with h | ⟨_, hpc1⟩
          · rw [hn.body] at h; cases h
          · obtain ⟨xr, yr, hq', hsy, hnr⟩ :=
              segment T hinv1 hpc1 hsp1 (hpre1 x1 (.refl _) hpc1) hr1 rest
            obtain ⟨y', hy', ag⟩ := ih yr (.inr ⟨xr, hq', hnr⟩) hx1 hpre1
            exact ⟨y', .step hiny sty (Person.ConvFn.run_of_steps hsy hy'), ag⟩
      · have hout := hexit hc
        have hn1 : ¬ inDom Drc x1 := fun h => hx x x1 (.refl _) hc st h.1
        have hx' : x' = x1 := by
          cases rest with
          | done _ => rfl
          | step h _ _ => exact absurd h hn1
        subst hx'
        have hpc1 : y1.pc = x'.pc := hr1.pc.symm
        have hn1y : ¬ inDom Drc y1 := fun h => hn1 ⟨hpc1 ▸ h.1, hlive1⟩
        refine ⟨y1, .step hiny sty (.done hn1y), ?_⟩
        have hM := Person.Conv.Fallback.Lockstep.M_out hout
        have hz0 : ∀ p, ¬ Zof x' p := by
          intro p hz
          have h1 := hz.1
          rw [Person.Conv.Fallback.Lockstep.inPro_of_not_rd hout] at h1
          cases h1
        exact ⟨fun r h => hr1.reg r (by rw [hM]; exact h), fun f _ => rfl,
          fun p _ => hr1.mem p (hz0 p), hr1.pc, hr1.aux⟩
    rcases hs with hn | ⟨xr, hq, hn⟩
    · exact norm hn
    · cases hq with
      | done _ => exact norm hn
      | step hq' st' rest' =>
        have e := step_det st' st (Person.Conv.Code.hneL _ (dq_sub _ hq'))
        subst e
        exact ih y (.inr ⟨_, rest', hn⟩) hx1 hpre1

/-- Requant's signature precondition at each call on the original's run from `stepA s`. -/
def RqPre (T : Typed.TokEnv) (s : State) : Prop :=
  ∀ u, Core.Steps (stepOf cLc) (inDom Drc) (stepA s) u → u.pc = 0x8dbf4#64 →
    ∃ a : Logic.Val × Typed.TokFp, fnL.sig.Pre T a.1 a.2 u

/-- **The fallback with the fast requant** (`cRF`, person's image): `fallback_orig`'s hypotheses
    and requant's precondition at its calls (`RqPre`). -/
theorem fallback_fast (T : Typed.TokEnv) :
    ∀ s g, Entry Drc ec s → certAlI.obs.Eq (s.setPc eI) g (stepA s) →
      g.regs 0 = (stepA s).regs 0 → RetLeaves s → RqPre T s →
      ∀ s', Core.Run (stepOf cLc) (inDom Drc) (stepA s) s' →
        ∃ g', Core.Run (stepOf cRF) (inDom Drc) g g' ∧ Obs s s' g' := by
  intro s g he hob h0 hret hrq s' run
  obtain ⟨hinv, hr⟩ := start_rel he hob h0
  have hsp : aligned ((stepA s).reg 2) 16 := by
    rw [stepA_sp]
    have h1 : (s.reg 2).toNat % 16 = 0 := he.sp
    show (s.reg 2 - 352#64).toNat % 16 = 0
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hbody : inRQ (stepA s).pc = false := by rw [stepA_pc]; exact start_rq
  have hx : ∀ u u1, Core.Steps (stepOf cLc) (inDom Drc) (stepA s) u → exits.contains u.pc = true →
      stepOf cLc u u1 → ¬ Drc.mem u1.pc := by
    intro u u1 hs hu st
    have : u.pc = 0x8d4c4#64 := by simpa [exits] using hu
    exact hret u u1 hs this st
  obtain ⟨g', hg', ag⟩ := lockstepB T run g (.inl ⟨hinv, hbody, hsp, hr⟩) hx hrq
  exact ⟨g', hg', ⟨fun r h => ag.reg r (vLeR_sound abi_le r h), fun _ _ => rfl,
    fun p _ => ag.mem p id, ag.pc, ag.aux⟩⟩

#print axioms fallback_fast

end Person.ConvFn
