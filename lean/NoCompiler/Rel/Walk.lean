import NoCompiler.Rel.Agree
import NoCompiler.Rel.Compose
import NoCompiler.Env

/-!
# Whole programs `C[B]` vs `C[B′]` (same layout): one induction, Bool tables, no per-instruction proofs

The unchanged code `C` is everything outside the changed region `D` of the two whole images
`WL`, `WR`. `walk` is the only semantic proof about `C`: an induction over the left run. What
is specific to a program is a Bool table (`ctxOk`, kernel `decide`):

* identity: every instruction of `WL` outside `D` is the same word in `WR`;
* register agreement `V pc` (the registers known equal on both sides at `pc`): each instruction
  reads only agreeing registers (`readsOk`), and every successor's set is covered;
* left constants `K pc` (`li rd, imm` facts), used only to know that an ECALL is `exit`;
* calls into `D`: only `jal ra, e` to the entry `e`, the entry set `Ein` is covered, and the return
  site `p + 4` lies outside `D`, is aligned, and needs no more than `Eret`.

The changed region is a black box (`box`): from entry states agreeing on `Ein` its two runs
end alike, returning to `ra` and agreeing on `Eret`. The box is discharged per changed function
by the existing relational and typed theorems (`RelTests/E2EWalk.lean`: `call_abi` =
`Rel.equiv_of_typed` + `Agree.run_transport`). The states are never required to be equal:
only `V`, `Ein`, `Eret` registers, pc, memory, trace, exit.

Syscalls (O5): two independent runs may get different kernel answers, so runs are compared
under one common environment `E` (`StepE`: at an ECALL take `E`'s answer). The theorem holds
for every `E`. `exit` needs no environment (it is deterministic).
-/
namespace NoCompiler.Rel.Walk
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree

/-! ## Common environment -/

/-- A kernel answer (the free choices of `Sys`). -/
inductive Answer where
  | write (r : Nat)
  | read (ds : List Byte)
  | err (e : Nat)
  | exit

/-- A common environment: an answer for each history and request (a7, a0, a1, a2). -/
def Env : Type := List Event → Word → Word → Word → Word → Answer

def Answer.apply : Answer → State → State
  | .write r, s => (s.sysRet (BitVec.ofNat 64 r)).emit
      (.write (s.reg Reg.a0 &&& 0xffffffff#64) (readBytes s.mem (s.reg Reg.a1) r))
  | .read ds, s => ((s.sysRet (BitVec.ofNat 64 ds.length)).setMem
      (writeBytes s.mem (s.reg Reg.a1) ds)).emit (.read (s.reg Reg.a0 &&& 0xffffffff#64) ds)
  | .err e, s => s.sysRet (-(BitVec.ofNat 64 e))
  | .exit, s => (s.halt (s.reg Reg.a0)).emit (.exit (s.reg Reg.a0))

/-- The environment sees the buffer and length only for `read`/`write`. -/
def Env.ans (E : Env) (s : State) : Answer :=
  let rw := decide (s.reg Reg.a7 = sysRead ∨ s.reg Reg.a7 = sysWrite)
  E s.trace (s.reg Reg.a7) (s.reg Reg.a0) (if rw then s.reg Reg.a1 else 0)
    (if rw then s.reg Reg.a2 else 0)

/-- Every kernel step is some answer: `StepE` loses no behaviour of `Step` locally. -/
theorem Sys.answer {s s' : State} (h : Sys s s') : ∃ a : Answer, s' = a.apply s := by
  cases h with
  | writeOk r => exact ⟨.write r, rfl⟩
  | writeErr e => exact ⟨.err e, rfl⟩
  | readOk ds => exact ⟨.read ds, rfl⟩
  | readErr e => exact ⟨.err e, rfl⟩
  | exit _ => exact ⟨.exit, rfl⟩

/-- A step in environment `E`. -/
def StepE (E : Env) (c : Code) (P : Perm) (s s' : State) : Prop :=
  Step c P s s' ∧ (c.instr s.pc = some .ecall → s' = (E.ans s).apply s)

def Live (u : State) : Prop := u.exit = none

inductive Reach (E : Env) (W : Code) (s0 : State) : State → Prop
  | refl : Reach E W s0 s0
  | step {u u' : State} : Reach E W s0 u → StepE E W Perm.top u u' → Reach E W s0 u'

/-! ## Agreement through a syscall -/

def sysRegs (V : Reg → Bool) : Bool := V 10 && V 11 && V 12 && V 17

theorem ans_eq {V : Reg → Bool} {u t : State} (E : Env) (h : Agree V u t) (ok : sysRegs V = true) :
    E.ans t = E.ans u := by
  simp only [sysRegs, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨o10, o11⟩, o12⟩, o17⟩ := ok
  simp only [Env.ans, ← h.trace, ← h.reg 10 o10, ← h.reg 11 o11, ← h.reg 12 o12, ← h.reg 17 o17]

theorem sys_agree {V : Reg → Bool} {u t : State} (h : Agree V u t) (ok : sysRegs V = true)
    (a : Answer) : Agree (add V 10) (a.apply u) (a.apply t) := by
  simp only [sysRegs, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨o10, o11⟩, -⟩, -⟩ := ok
  have e10 : t.reg Reg.a0 = u.reg Reg.a0 := (h.reg 10 o10).symm
  have e11 : t.reg Reg.a1 = u.reg Reg.a1 := (h.reg 11 o11).symm
  have hp : t.pc = u.pc := h.pc.symm
  have hm : t.mem = u.mem := h.mem.symm
  cases a with
  | write r =>
    simp only [Answer.apply, State.sysRet, e10, e11, hp, hm]
    exact ((h.setReg 10 _).setPc _).emit _
  | read ds =>
    simp only [Answer.apply, State.sysRet, e10, e11, hp, hm]
    exact (((h.setReg 10 _).setPc _).setMem _).emit _
  | err e =>
    simp only [Answer.apply, State.sysRet, hp]
    exact (h.setReg 10 _).setPc _
  | exit =>
    simp only [Answer.apply, e10]
    exact ((h.halt _).emit _).mono (fun r hr => by
      simp only [add, Bool.or_eq_true, beq_iff_eq] at hr
      rcases hr with rfl | hr
      · exact o10
      · exact hr)

theorem apply_pc {a : Answer} {u : State} (h : (a.apply u).exit = none) :
    (a.apply u).pc = u.pc + 4 := by
  cases a <;> simp_all [Answer.apply]

theorem apply_reg {a : Answer} {u : State} {r : Reg} (h : r ≠ 10) : (a.apply u).reg r = u.reg r := by
  cases a <;> simp [Answer.apply, State.sysRet, reg_setReg_ne (Ne.symm h)]


theorem ans_eq_exit {V : Reg → Bool} {u t : State} (E : Env) (h : Agree V u t) (o10 : V 10 = true)
    (o17 : V 17 = true) (h7 : u.reg Reg.a7 = 93#64 ∨ u.reg Reg.a7 = 94#64) : E.ans t = E.ans u := by
  have n : ¬ (u.reg Reg.a7 = sysRead ∨ u.reg Reg.a7 = sysWrite) := by
    rcases h7 with h7 | h7 <;> rw [h7] <;> decide
  simp only [Env.ans, ← h.trace, ← h.reg 10 o10, ← h.reg 17 o17, n, decide_false]
  rfl

/-- The kernel's answer to `u` is also an answer to an agreeing `t` (same request). -/
theorem sys_transfer {V : Reg → Bool} {u t : State} {a : Answer} (h : Agree V u t)
    (ok : sysRegs V = true) (hs : Sys u (a.apply u)) : Sys t (a.apply t) := by
  simp only [sysRegs, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨-, -⟩, o12⟩, o17⟩ := ok
  have e7 : t.reg Reg.a7 = u.reg Reg.a7 := (h.reg 17 o17).symm
  have e2 : t.reg Reg.a2 = u.reg Reg.a2 := (h.reg 12 o12).symm
  generalize hv : a.apply u = v at hs
  have tr := congrArg State.trace hv
  have a0 := congrArg (State.reg · Reg.a0) hv
  cases hs with
  | writeOk r h7 hr hm hp =>
    cases a with
    | write r' =>
      simp only [Answer.apply, State.emit_trace, sysRet_trace, List.append_cancel_left_eq, List.cons.injEq,
        Event.write.injEq, and_true] at tr
      have : r' = r := by simpa [readBytes_length] using congrArg List.length tr.2
      subst this
      exact .writeOk r' (e7.trans h7) (by rw [e2]; exact hr) hm (by rw [e2]; exact hp)
    | _ => simp [Answer.apply] at tr
  | writeErr e h7 h1 h2 =>
    cases a with
    | err e' =>
      have v : (-(BitVec.ofNat 64 e') : Word) = -(BitVec.ofNat 64 e) := by
        simpa [Answer.apply, State.sysRet, State.reg_setReg_same _ _ _ (show Reg.a0 ≠ 0 by decide)]
          using a0
      show Sys t (t.sysRet (-(BitVec.ofNat 64 e')))
      rw [v]
      exact .writeErr e (e7.trans h7) h1 h2
    | _ => simp [Answer.apply] at tr
  | readOk ds h7 hl hm =>
    cases a with
    | read ds' =>
      simp only [Answer.apply, State.emit_trace, State.setMem_trace, sysRet_trace, List.append_cancel_left_eq,
        List.cons.injEq, Event.read.injEq, and_true] at tr
      obtain ⟨-, rfl⟩ := tr
      exact .readOk ds' (e7.trans h7) (by rw [e2]; exact hl) hm
    | _ => simp [Answer.apply] at tr
  | readErr e h7 h1 h2 =>
    cases a with
    | err e' =>
      have v : (-(BitVec.ofNat 64 e') : Word) = -(BitVec.ofNat 64 e) := by
        simpa [Answer.apply, State.sysRet, State.reg_setReg_same _ _ _ (show Reg.a0 ≠ 0 by decide)]
          using a0
      show Sys t (t.sysRet (-(BitVec.ofNat 64 e')))
      rw [v]
      exact .readErr e (e7.trans h7) h1 h2
    | _ => simp [Answer.apply] at tr
  | exit h7 =>
    cases a with
    | exit => exact .exit (by rw [e7]; exact h7)
    | _ => simp [Answer.apply] at tr

theorem sysOk_transfer {V : Reg → Bool} {P : Perm} {u t : State} (h : Agree V u t)
    (ok : sysRegs V = true) (hs : SysOk P u) : SysOk P t := by
  simp only [sysRegs, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨-, o11⟩, o12⟩, o17⟩ := ok
  simp only [SysOk, ← h.reg 17 o17, ← h.reg 11 o11, ← h.reg 12 o12]
  exact hs

theorem sysOk_exit {P : Perm} {t : State} (h7 : t.reg Reg.a7 = 93#64 ∨ t.reg Reg.a7 = 94#64) :
    SysOk P t := by
  constructor <;> intro h <;> rcases h7 with h7 | h7 <;> rw [h7] at h <;> exact absurd h (by decide)

/-- `exit`: the kernel step is determined. -/
theorem sys_exit {u u' : State} (h7 : u.reg Reg.a7 = 93#64 ∨ u.reg Reg.a7 = 94#64)
    (h : Sys u u') : u' = (u.halt (u.reg Reg.a0)).emit (.exit (u.reg Reg.a0)) := by
  cases h with
  | writeOk _ hw => rcases h7 with h7 | h7 <;> rw [h7] at hw <;> exact absurd hw (by decide)
  | writeErr _ hw => rcases h7 with h7 | h7 <;> rw [h7] at hw <;> exact absurd hw (by decide)
  | readOk _ hw => rcases h7 with h7 | h7 <;> rw [h7] at hw <;> exact absurd hw (by decide)
  | readErr _ hw => rcases h7 with h7 | h7 <;> rw [h7] at hw <;> exact absurd hw (by decide)
  | exit _ => rfl

/-! ## Left constants (only to recognise `exit` at an ECALL) -/

abbrev Konst := List (Reg × Word)

def KHolds (K : Konst) (u : State) : Prop := ∀ x ∈ K, u.reg x.1 = x.2

def kBase (K : Konst) (i : Instr) : Konst :=
  match dest i with
  | some rd => K.filter (·.1 != rd)
  | none => K

def kAfter (K : Konst) (i : Instr) : Konst :=
  match i with
  | .iop .addi rd rs imm =>
    if rs == 0 && rd != 0 then (rd, imm.signExtend 64) :: kBase K i else kBase K i
  | _ => kBase K i

def ksub (K1 K2 : Konst) : Bool := K1.all fun x => K2.any (· == x)

theorem ksub_sound {K1 K2 : Konst} {u : State} (h : ksub K1 K2 = true) (k : KHolds K2 u) :
    KHolds K1 u := fun x hx => by
  obtain ⟨y, hy, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 h x hx)
  simp only [beq_iff_eq] at e
  exact e ▸ k y hy

theorem kBase_sound {i : Instr} {u u₁ : State} {K : Konst} (hx : exec i u = some u₁)
    (k : KHolds K u) : KHolds (kBase K i) u₁ := by
  intro x hx'
  unfold kBase at hx'
  cases hd : dest i with
  | none =>
    rw [hd] at hx'
    rw [exec_reg hx (by rw [hd]; simp)]; exact k x hx'
  | some rd =>
    rw [hd] at hx'
    obtain ⟨hm, hne⟩ := List.mem_filter.1 hx'
    have : rd ≠ x.1 := fun e => by simp [e] at hne
    rw [exec_reg hx (by rw [hd]; simpa using this)]; exact k x hm

theorem kAfter_sound {i : Instr} {u u₁ : State} {K : Konst} (hx : exec i u = some u₁)
    (k : KHolds K u) : KHolds (kAfter K i) u₁ := by
  have hb := kBase_sound hx k
  cases i with
  | iop op rd rs imm =>
    cases op <;> try exact hb
    simp only [kAfter]
    split
    · rename_i c
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at c
      obtain ⟨rfl, nz⟩ := c
      intro x hx'
      rcases List.mem_cons.1 hx' with rfl | hx'
      · simp only [exec] at hx; cases hx
        simp [State.reg_setReg_same _ _ _ nz, evalI]
      · exact hb x hx'
    · exact hb
  | _ => exact hb

theorem kSys_sound {K : Konst} {a : Answer} {u : State} (k : KHolds K u) :
    KHolds (K.filter (·.1 != 10)) (a.apply u) := by
  intro x hx'
  obtain ⟨hm, hne⟩ := List.mem_filter.1 hx'
  have : x.1 ≠ 10 := fun e => by simp [e] at hne
  rw [apply_reg this]; exact k x hm

/-! ## The table -/

/-- What the unchanged code `C` is checked against. `D`: the changed region, entered only at `e`;
    `V pc`: registers known equal at `pc`; `K pc`: left constants; `Ein`/`Eret`: the agreement
    at the changed function's entry/return; `cov`: the addresses of `C` that have a row;
    `J pc`: the targets an indirect jump at `pc` may take (for a `ret` of function `f`, the return
    sites of the calls of `f`; from the typed checker, `Rel/CallObs.lean`). -/
structure Tab where
  D : Dom
  e : Word
  V : Word → Reg → Bool
  K : Word → Konst
  Ein : Reg → Bool
  Eret : Reg → Bool
  cov : Word → Bool
  J : Word → List Word

def isCallRa : Instr → Bool
  | .jal rd _ => rd == 1
  | _ => false

def exitKnown (K : Konst) : Bool := K.any fun x => x.1 == 17 && (x.2 == 93#64 || x.2 == 94#64)

/-- Successor `q` of instruction `i` at `p` (after-sets `A` for registers, `Ka` for constants). -/
def succOk (T : Tab) (p : Word) (i : Instr) (A : Reg → Bool) (Ka : Konst) (q : Word) : Bool :=
  if decide (T.D.mem q) then
    q == T.e && isCallRa i && sub T.Ein A && sub (T.V (p + 4)) T.Eret && T.cov (p + 4) &&
      ((p + 4).toNat % 4 == 0) &&
      (T.K (p + 4)).all (fun x => decide (x.1 ∈ preservedRegs) && Ka.any (· == x))
  else T.cov q && sub (T.V q) A && ksub (T.K q) Ka

/-- The check of one instruction `w` of `C` at `p` (no image is consulted). An indirect jump is
    checked against its own targets `J p`, like a direct one against `succs`. -/
def rowCore (T : Tab) (p : Word) (w : BitVec 32) : Bool :=
    match decode w with
    | none => true
    | some i =>
      if i == .ecall then
        T.V p 10 && T.V p 17 &&
          (exitKnown (T.K p) || (sysRegs (T.V p) &&
            succOk T p i (add (T.V p) 10) ((T.K p).filter (·.1 != 10)) (p + 4)))
      else
        readsOk (T.V p) i &&
          (match succs p i with
           | some qs => qs
           | none => T.J p).all (succOk T p i (after (T.V p) i) (kAfter (T.K p) i))

/-- Every covered instruction of the left image is the same word on the right and passes. -/
def RowsOk (WL WR : Code) (T : Tab) : Prop :=
  ∀ p w, T.cov p = true → WL.fetch p = some w → WR.fetch p = some w ∧ rowCore T p w = true

/-- The part of `RowsOk` about the original image alone: checked once, for every candidate. -/
def RowsOkL (WL : Code) (T : Tab) : Prop :=
  ∀ p w, T.cov p = true → WL.fetch p = some w → rowCore T p w = true

/-- `RowsOk` from the one-time check and the candidate's identity on the covered words. -/
theorem rowsOk_of_left {WL WR : Code} {T : Tab} (h : RowsOkL WL T)
    (same : ∀ p, T.cov p = true → WR.fetch p = WL.fetch p) : RowsOk WL WR T :=
  fun p w cv hw => ⟨by rw [same p cv]; exact hw, h p w cv hw⟩

/-! ## The walk -/

theorem run_exited {step : State → State → Prop} {m l : State} (ex : m.exit ≠ none)
    (run : Core.Run step Live m l) : l = m := by
  cases run with
  | done _ => rfl
  | step h _ _ => exact absurd h ex

theorem finish {stepL stepR : State → State → Prop} {A : Reg → Bool} {u t l r : State}
    (ag : Agree A u t) (hx : u.exit ≠ none) (rl : Core.Run stepL Live u l)
    (rr : Core.Run stepR Live t r) : l.exit = r.exit ∧ l.trace = r.trace := by
  cases run_exited hx rl; cases run_exited (ag.exit ▸ hx) rr; exact ⟨ag.exit, ag.trace⟩

/-- Split a whole-image run at the first state that leaves `D` (for `StepE`). -/
theorem run_splitE {E : Env} {W B : Code} {D : Dom} {s l : State}
    (agree : ∀ pc, D.mem pc → W.instr pc = B.instr pc)
    (run : Core.Run (StepE E W Perm.top) Live s l) :
    ∃ m, Rel.Run B D s m ∧ Core.Run (StepE E W Perm.top) Live m l := by
  induction run with
  | done h => exact ⟨_, .done (Or.inr h), .done h⟩
  | @step u u₁ _ live st rest ih =>
    by_cases hd : D.mem u.pc
    · obtain ⟨m, hB, hW⟩ := ih
      exact ⟨m, .step hd ((step_iff_of_same_decode (agree _ hd)).mp st.1) hB, hW⟩
    · exact ⟨u, .done (Or.inl hd), .step live st rest⟩

theorem succs_none {p : Word} {i : Instr} (h : succs p i = none) :
    ∃ rd rs off, i = .jalr rd rs off := by
  cases i <;> simp [succs] at h ⊢

theorem jal_ra {u u₁ : State} {off : BitVec 21} (hx : exec (.jal 1 off) u = some u₁) :
    u₁.reg 1 = u.pc + 4 := by
  simp only [exec, jumpTo] at hx
  cases ite_some hx
  simp [State.reg_setReg_same _ _ _ (show (1 : Reg) ≠ 0 by decide)]

theorem fetch_of_instr {c : Code} {pc : Word} {i : Instr} (h : c.instr pc = some i) :
    ∃ w, c.fetch pc = some w ∧ decode w = some i := by
  unfold Code.instr at h
  cases hw : c.fetch pc with
  | none => rw [hw] at h; cases h
  | some w => rw [hw] at h; exact ⟨w, rfl, h⟩

theorem finishT {stepR : State → State → Prop} {A : Reg → Bool} {u t : State}
    (ag : Agree A u t) (hx : u.exit ≠ none) :
    ∃ r, Core.Run stepR Live t r ∧ u.exit = r.exit ∧ u.trace = r.trace :=
  ⟨t, .done (by simpa [Live, ← ag.exit] using hx), ag.exit, ag.trace⟩

/-- A run of the slice inside `D`, then a whole-image run: one whole-image run (`D` has no ECALL). -/
theorem run_lift {E : Env} {W B : Code} {D : Dom} {t m r : State}
    (agree : ∀ pc, D.mem pc → W.instr pc = B.instr pc)
    (noEc : ∀ pc, D.mem pc → W.instr pc ≠ some .ecall)
    (b : Rel.Run B D t m) (rest : Core.Run (StepE E W Perm.top) Live m r) :
    Core.Run (StepE E W Perm.top) Live t r := by
  induction b with
  | done _ => exact rest
  | @step u u₁ _ inD st _ ih =>
    have st' := (step_iff_of_same_decode (agree _ inD)).mpr st
    obtain ⟨_, _, _, live⟩ := st'.instrOk
    exact .step live ⟨st', fun h => absurd h (noEc _ inD)⟩ (ih rest)


theorem rowCore_split {T : Tab} {p : Word} {w : BitVec 32} {i : Instr} (h : rowCore T p w = true)
    (hd : decode w = some i) :
      (if i == .ecall then
        T.V p 10 && T.V p 17 &&
          (exitKnown (T.K p) || (sysRegs (T.V p) &&
            succOk T p i (add (T.V p) 10) ((T.K p).filter (·.1 != 10)) (p + 4)))
      else
        readsOk (T.V p) i &&
          (match succs p i with
           | some qs => qs
           | none => T.J p).all (succOk T p i (after (T.V p) i) (kAfter (T.K p) i))) = true := by
  simpa only [rowCore, hd] using h

/-- `uE` is entered by a live `jal ra` from a reachable state. -/
def CallIn (E : Env) (W : Code) (s0 uE : State) : Prop :=
  ∃ u off, Reach E W s0 u ∧ u.exit = none ∧ W.instr u.pc = some (.jal 1 off) ∧
    exec (.jal 1 off) u = some uE

theorem CallIn.reach {E : Env} {W : Code} {s0 uE : State} (h : CallIn E W s0 uE) :
    Reach E W s0 uE := by
  obtain ⟨u, off, r, live, hi, hx⟩ := h
  refine .step r ⟨.exec live hi trivial hx, fun h => ?_⟩
  rw [hi] at h; cases h

section
variable {E : Env} {WL WR BL BR : Code} {T : Tab} {s0 : State}

/-- The invariant: in `C` the states agree on `V pc` (and the left constants hold); inside the
    box the left run is a prefix of a call from `uE`, the right side waits at its entry `t`. -/
def Inv (E : Env) (WL BL : Code) (T : Tab) (s0 u t : State) : Prop :=
  (T.cov u.pc = true ∧ Agree (T.V u.pc) u t ∧ KHolds (T.K u.pc) u) ∨
  (∃ uE, CallIn E WL s0 uE ∧ uE.pc = T.e ∧ uE.exit = none ∧ Agree T.Ein uE t ∧
    T.cov (uE.reg Reg.ra) = true ∧ aligned (uE.reg Reg.ra) 4 ∧
    sub (T.V (uE.reg Reg.ra)) T.Eret = true ∧
    (∀ x ∈ T.K (uE.reg Reg.ra), x.1 ∈ preservedRegs ∧ uE.reg x.1 = x.2) ∧
    (∀ m, Rel.Run BL T.D u m → Rel.Run BL T.D uE m) ∧ T.D.mem u.pc ∧ u.exit = none)

/-- What one step of `C` leads to: both sides finished alike, or the invariant again, or a left
    state with no step (which cannot be on a finished run). -/
def Next (E : Env) (WL BL : Code) (T : Tab) (s0 u₁ t₁ : State) : Prop :=
  (u₁.exit ≠ none ∧ u₁.exit = t₁.exit ∧ u₁.trace = t₁.trace) ∨ Inv E WL BL T s0 u₁ t₁ ∨
  (u₁.exit = none ∧ ∀ v, ¬ StepE E WL Perm.top u₁ v)

/-- **One step of the unchanged code**: from agreeing states, the right side has exactly one
    step, and it leads to agreeing states again. All the instruction-level reasoning about `C`. -/
theorem ctx_step
    (rows : RowsOk WL WR T) (covD : ∀ q, T.cov q = true → ¬ T.D.mem q)
    (indirect : ∀ u u' rd rs off, Reach E WL s0 u → T.cov u.pc = true →
      WL.instr u.pc = some (.jalr rd rs off) → StepE E WL Perm.top u u' → u'.pc ∈ T.J u.pc)
    {u u₁ t : State} (reach : Reach E WL s0 u) (cv : T.cov u.pc = true)
    (ag : Agree (T.V u.pc) u t) (kh : KHolds (T.K u.pc) u) (st : StepE E WL Perm.top u u₁) :
    ∃ t₁, StepE E WR Perm.top t t₁ ∧ (∀ t', StepE E WR Perm.top t t' → t' = t₁) ∧
      Next E WL BL T s0 u₁ t₁ := by
  have reach₁ : Reach E WL s0 u₁ := .step reach st
  obtain ⟨i, hi, _, live⟩ := st.1.instrOk
  obtain ⟨w, hw, hd⟩ := fetch_of_instr hi
  obtain ⟨fR, row⟩ := rows _ _ cv hw
  have row := rowCore_split row hd
  have hiR : WR.instr t.pc = some i := by
    rw [← ag.pc]; unfold Code.instr; rw [fR]; exact hd
  have liveR : t.exit = none := ag.exit ▸ live
  by_cases hE : i = .ecall
  · subst hE
    simp only [beq_self_eq_true, ite_true, Bool.and_eq_true, Bool.or_eq_true] at row
    obtain ⟨⟨o10, o17⟩, row⟩ := row
    have sL : Sys u u₁ := by
      cases st.1 with
      | exec _ hi' _ hx' => rw [hi] at hi'; cases hi'; simp [exec_ecall] at hx'
      | sys _ _ _ hs => exact hs
    have u₁e := st.2 hi
    have uniq : ∀ t', StepE E WR Perm.top t t' → t' = (E.ans t).apply t := fun t' h => h.2 hiR
    rcases row with ek | ⟨sr, sc⟩
    · -- `exit`: deterministic
      obtain ⟨x, hxK, hx⟩ := List.any_eq_true.1 ek
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hx
      have h7 : u.reg Reg.a7 = 93#64 ∨ u.reg Reg.a7 = 94#64 := by
        rw [show Reg.a7 = x.1 from hx.1.symm, kh x hxK]; exact hx.2
      have h7' : t.reg Reg.a7 = 93#64 ∨ t.reg Reg.a7 = 94#64 := by
        rw [← ag.reg 17 o17]; exact h7
      have ex := sys_exit h7 sL
      have ans : E.ans u = .exit := by
        rw [u₁e] at ex
        cases ha : E.ans u <;> rw [ha] at ex <;>
          first | rfl |
            (have := congrArg State.exit ex
             simp [Answer.apply, show u.exit = none from live] at this)
      have ansR : E.ans t = .exit := by rw [ans_eq_exit E ag o10 o17 h7, ans]
      have a0 : t.reg Reg.a0 = u.reg Reg.a0 := (ag.reg 10 o10).symm
      refine ⟨_, ⟨.sys liveR hiR (sysOk_exit h7') (.exit h7'), fun _ => by rw [ansR]; rfl⟩,
        fun t' h => by rw [uniq t' h, ansR]; rfl, Or.inl ⟨by rw [ex]; simp, ?_, ?_⟩⟩
      · rw [ex, a0]; simp
      · rw [ex, a0]; simp [ag.trace]
    · have hs : Sys u ((E.ans u).apply u) := u₁e ▸ sL
      have okR : SysOk Perm.top t := by
        cases st.1 with
        | exec _ hi' _ hx' => rw [hi] at hi'; cases hi'; simp [exec_ecall] at hx'
        | sys _ _ ok _ => exact sysOk_transfer ag sr ok
      have eqA := ans_eq E ag sr
      refine ⟨(E.ans u).apply t, ⟨.sys liveR hiR okR (sys_transfer ag sr hs), fun _ => by rw [eqA]⟩,
        fun t' h => by rw [uniq t' h, eqA], ?_⟩
      subst u₁e
      have ag₁ := sys_agree ag sr (E.ans u)
      by_cases hx : ((E.ans u).apply u).exit = none
      · have pc₁ := apply_pc hx
        unfold succOk at sc
        split at sc
        · simp [isCallRa] at sc
        · simp only [Bool.and_eq_true] at sc
          obtain ⟨⟨cq, s1⟩, s2⟩ := sc
          exact Or.inr (Or.inl (Or.inl ⟨by rw [pc₁]; exact cq,
            ag₁.mono (by rw [pc₁]; exact sub_sound s1),
            by rw [pc₁]; exact ksub_sound s2 (kSys_sound kh)⟩))
      · exact Or.inl ⟨hx, ag₁.exit, ag₁.trace⟩
  · simp only [beq_iff_eq, hE, ite_false, Bool.and_eq_true] at row
    obtain ⟨rd, sc⟩ := row
    obtain ⟨t₁, stR0, ag₁, uniq0⟩ := step_agree ag hi hiR rd hE st.1
    refine ⟨t₁, ⟨stR0, fun h => absurd (Option.some.inj (hiR.symm.trans h)) hE⟩,
      fun t' h => uniq0 t' h.1, ?_⟩
    have hx : exec i u = some u₁ := by
      cases st.1 with
      | exec _ hi' _ hx => rw [hi] at hi'; cases hi'; exact hx
      | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; exact absurd rfl hE
    have kh₁ := kAfter_sound hx kh
    by_cases hxn : u₁.exit ≠ none
    · exact Or.inl ⟨hxn, ag₁.exit, ag₁.trace⟩
    simp only [ne_eq, Decidable.not_not] at hxn
    refine Or.inr (Or.inl ?_)
    -- the successor is one the row checked: a direct one (`succs`) or an indirect one (`J`)
    have sq : succOk T u.pc i (after (T.V u.pc) i) (kAfter (T.K u.pc) i) u₁.pc = true := by
      cases hs : succs u.pc i with
      | some qs =>
        rw [hs] at sc
        exact List.all_eq_true.1 sc _ (exec_succ hx qs hs)
      | none =>
        rw [hs] at sc
        obtain ⟨rd', rs', off', rfl⟩ := succs_none hs
        exact List.all_eq_true.1 sc _ (indirect u u₁ rd' rs' off' reach cv hi st)
    unfold succOk at sq
    split at sq
    · rename_i hD
      simp only [Bool.and_eq_true, beq_iff_eq] at sq
      obtain ⟨⟨⟨⟨⟨⟨qe, call⟩, ein⟩, vret⟩, c4⟩, al4⟩, kret⟩ := sq
      cases i with
      | jal rd off =>
        simp only [isCallRa, beq_iff_eq] at call
        subst call
        have ra₁ : u₁.reg Reg.ra = u.pc + 4 := jal_ra hx
        refine Or.inr ⟨u₁, ⟨u, off, reach, live, hi, hx⟩, qe, hxn, ag₁.mono (sub_sound ein),
          by rw [ra₁]; exact c4, by rw [ra₁]; simpa [aligned] using al4,
          by rw [ra₁]; exact vret, ?_, fun m h => h, by simpa using hD, hxn⟩
        intro x hx'
        rw [ra₁] at hx'
        have := List.all_eq_true.1 kret x hx'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        obtain ⟨y, hy, ey⟩ := List.any_eq_true.1 this.2
        simp only [beq_iff_eq] at ey
        exact ⟨this.1, ey ▸ kh₁ y hy⟩
      | _ => simp [isCallRa] at call
    · simp only [Bool.and_eq_true] at sq
      obtain ⟨⟨cq, s1⟩, s2⟩ := sq
      exact Or.inl ⟨cq, ag₁.mono (sub_sound s1), ksub_sound s2 kh₁⟩

/-- No finished run starts at a live state without a step. -/
theorem stuck_run {u l : State} (st : u.exit = none ∧ ∀ v, ¬ StepE E WL Perm.top u v)
    (run : Core.Run (StepE E WL Perm.top) Live u l) : False := by
  cases run with
  | done h => exact h st.1
  | step _ s _ => exact st.2 _ s

theorem walk_aux (rows : RowsOk WL WR T) (covD : ∀ q, T.cov q = true → ¬ T.D.mem q)
    (aL : ∀ pc, T.D.mem pc → WL.instr pc = BL.instr pc)
    (aR : ∀ pc, T.D.mem pc → WR.instr pc = BR.instr pc)
    (indirect : ∀ u u' rd rs off, Reach E WL s0 u → T.cov u.pc = true →
      WL.instr u.pc = some (.jalr rd rs off) → StepE E WL Perm.top u u' → u'.pc ∈ T.J u.pc)
    (box : ∀ uE t m mR, CallIn E WL s0 uE → uE.pc = T.e → uE.exit = none → Agree T.Ein uE t →
      ¬ T.D.mem (uE.reg Reg.ra) → aligned (uE.reg Reg.ra) 4 →
      Rel.Run BL T.D uE m → Rel.Run BR T.D t mR →
      m.exit = mR.exit ∧ m.trace = mR.trace ∧
        (m.exit = none → Agree T.Eret m mR ∧ m.pc = uE.reg Reg.ra ∧ Preserved uE m)) :
    ∀ {u l}, Core.Run (StepE E WL Perm.top) Live u l → Reach E WL s0 u →
      ∀ {t r}, Inv E WL BL T s0 u t →
        Core.Run (StepE E WR Perm.top) Live t r → l.exit = r.exit ∧ l.trace = r.trace := by
  intro u l run
  induction run with
  | done hl =>
    intro _ t r inv runR
    rcases inv with ⟨_, ag, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hx⟩
    · exact finish (stepL := StepE E WL Perm.top) ag hl (.done hl) runR
    · exact absurd hx hl
  | @step u u₁ l live st rest ih =>
    intro reach t r inv runR
    have reach₁ : Reach E WL s0 u₁ := .step reach st
    rcases inv with ⟨cv, ag, kh⟩ |
      ⟨uE, rE, pE, xE, agE, raC, raA, raV, raK, path, inD, ux⟩
    · obtain ⟨t₁, _, uniq, nx⟩ := ctx_step (BL := BL) rows covD indirect reach cv ag kh st
      cases runR with
      | done h => exact absurd (show Live t by simpa [Live, ← ag.exit] using live) h
      | step _ stR restR =>
      obtain rfl := uniq _ stR
      rcases nx with ⟨hx, ex, tr⟩ | inv₁ | stk
      · cases run_exited hx rest; cases run_exited (ex ▸ hx) restR; exact ⟨ex, tr⟩
      · exact ih reach₁ inv₁ restR
      · exact (stuck_run stk rest).elim
    · have stB : Step BL Perm.top u u₁ := (step_iff_of_same_decode (aL _ inD)).mp st.1
      have path₁ : ∀ m, Rel.Run BL T.D u₁ m → Rel.Run BL T.D uE m :=
        fun m h => path m (.step inD stB h)
      by_cases leave : ¬ T.D.mem u₁.pc ∨ u₁.exit ≠ none
      · have bL : Rel.Run BL T.D uE u₁ := path₁ u₁ (.done leave)
        obtain ⟨mR, bR, cR⟩ := run_splitE aR runR
        obtain ⟨ex, tr, ret⟩ := box uE t u₁ mR rE pE xE agE (covD _ raC) raA bL bR
        by_cases hx : u₁.exit = none
        · obtain ⟨ag, pc, pres⟩ := ret hx
          refine ih reach₁ (Or.inl ⟨by rw [pc]; exact raC,
            ag.mono (by rw [pc]; exact sub_sound raV), ?_⟩) cR
          intro x hx'
          rw [pc] at hx'
          obtain ⟨hp, hv⟩ := raK x hx'
          rw [pres x.1 hp]; exact hv
        · cases run_exited hx rest; cases run_exited (ex ▸ hx) cR; exact ⟨ex, tr⟩
      · simp only [not_or, Decidable.not_not] at leave
        exact ih reach₁ (Or.inr ⟨uE, rE, pE, xE, agE, raC, raA, raV, raK, path₁, leave.1,
          leave.2⟩) runR

/-- **Whole-program partial equivalence of `C[B]` and `C[B′]`** in a common environment `E`,
    from the start state `s0` (in `C`): the rows of `C`, the black box for the changed region,
    and indirect jumps of `C` landing in `C`. -/
theorem walk (rows : RowsOk WL WR T) (covD : ∀ q, T.cov q = true → ¬ T.D.mem q)
    (aL : ∀ pc, T.D.mem pc → WL.instr pc = BL.instr pc)
    (aR : ∀ pc, T.D.mem pc → WR.instr pc = BR.instr pc)
    (indirect : ∀ u u' rd rs off, Reach E WL s0 u → T.cov u.pc = true →
      WL.instr u.pc = some (.jalr rd rs off) → StepE E WL Perm.top u u' → u'.pc ∈ T.J u.pc)
    (box : ∀ uE t m mR, CallIn E WL s0 uE → uE.pc = T.e → uE.exit = none → Agree T.Ein uE t →
      ¬ T.D.mem (uE.reg Reg.ra) → aligned (uE.reg Reg.ra) 4 →
      Rel.Run BL T.D uE m → Rel.Run BR T.D t mR →
      m.exit = mR.exit ∧ m.trace = mR.trace ∧
        (m.exit = none → Agree T.Eret m mR ∧ m.pc = uE.reg Reg.ra ∧ Preserved uE m))
    (h0 : T.cov s0.pc = true) (k0 : KHolds (T.K s0.pc) s0) {l r : State}
    (runL : Core.Run (StepE E WL Perm.top) Live s0 l)
    (runR : Core.Run (StepE E WR Perm.top) Live s0 r) :
    l.exit = r.exit ∧ l.trace = r.trace :=
  walk_aux rows covD aL aR indirect box runL .refl
    (Or.inl ⟨h0, ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, k0⟩) runR

/-! ## Termination and no-stuck transfer (left finishes ⇒ right finishes alike) -/

theorem walk_total_aux (rows : RowsOk WL WR T) (covD : ∀ q, T.cov q = true → ¬ T.D.mem q)
    (aL : ∀ pc, T.D.mem pc → WL.instr pc = BL.instr pc)
    (aR : ∀ pc, T.D.mem pc → WR.instr pc = BR.instr pc)
    (noEcR : ∀ pc, T.D.mem pc → WR.instr pc ≠ some .ecall)
    (indirect : ∀ u u' rd rs off, Reach E WL s0 u → T.cov u.pc = true →
      WL.instr u.pc = some (.jalr rd rs off) → StepE E WL Perm.top u u' → u'.pc ∈ T.J u.pc)
    (box : ∀ uE t m mR, CallIn E WL s0 uE → uE.pc = T.e → uE.exit = none → Agree T.Ein uE t →
      ¬ T.D.mem (uE.reg Reg.ra) → aligned (uE.reg Reg.ra) 4 →
      Rel.Run BL T.D uE m → Rel.Run BR T.D t mR →
      m.exit = mR.exit ∧ m.trace = mR.trace ∧
        (m.exit = none → Agree T.Eret m mR ∧ m.pc = uE.reg Reg.ra ∧ Preserved uE m))
    (boxT : ∀ uE t m, CallIn E WL s0 uE → uE.pc = T.e → uE.exit = none → Agree T.Ein uE t →
      ¬ T.D.mem (uE.reg Reg.ra) → aligned (uE.reg Reg.ra) 4 →
      Rel.Run BL T.D uE m → ∃ mR, Rel.Run BR T.D t mR) :
    ∀ {u l}, Core.Run (StepE E WL Perm.top) Live u l → Reach E WL s0 u →
      ∀ {t}, Inv E WL BL T s0 u t →
        ∃ r, Core.Run (StepE E WR Perm.top) Live t r ∧ l.exit = r.exit ∧ l.trace = r.trace := by
  intro u l run
  induction run with
  | done hl =>
    intro _ t inv
    rcases inv with ⟨_, ag, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hx⟩
    · exact finishT ag hl
    · exact absurd hx hl
  | @step u u₁ l live st rest ih =>
    intro reach t inv
    have reach₁ : Reach E WL s0 u₁ := .step reach st
    rcases inv with ⟨cv, ag, kh⟩ |
      ⟨uE, rE, pE, xE, agE, raC, raA, raV, raK, path, inD, ux⟩
    · obtain ⟨t₁, stR, _, nx⟩ := ctx_step (BL := BL) rows covD indirect reach cv ag kh st
      have liveR : Live t := by simpa [Live, ← ag.exit] using live
      rcases nx with ⟨hx, ex, tr⟩ | inv₁ | stk
      · cases run_exited hx rest
        exact ⟨t₁, .step liveR stR (.done (by simpa [Live, ← ex] using hx)), ex, tr⟩
      · obtain ⟨r, rr, er, tr⟩ := ih reach₁ inv₁
        exact ⟨r, .step liveR stR rr, er, tr⟩
      · exact (stuck_run stk rest).elim
    · have stB : Step BL Perm.top u u₁ := (step_iff_of_same_decode (aL _ inD)).mp st.1
      have path₁ : ∀ m, Rel.Run BL T.D u₁ m → Rel.Run BL T.D uE m :=
        fun m h => path m (.step inD stB h)
      by_cases leave : ¬ T.D.mem u₁.pc ∨ u₁.exit ≠ none
      · have bL : Rel.Run BL T.D uE u₁ := path₁ u₁ (.done leave)
        obtain ⟨mR, bR⟩ := boxT uE t u₁ rE pE xE agE (covD _ raC) raA bL
        obtain ⟨ex, tr, ret⟩ := box uE t u₁ mR rE pE xE agE (covD _ raC) raA bL bR
        by_cases hx : u₁.exit = none
        · obtain ⟨ag, pc, pres⟩ := ret hx
          obtain ⟨r, rr, er, tr'⟩ := ih reach₁ (Or.inl ⟨by rw [pc]; exact raC,
            ag.mono (by rw [pc]; exact sub_sound raV), by
              intro x hx'
              rw [pc] at hx'
              obtain ⟨hp, hv⟩ := raK x hx'
              rw [pres x.1 hp]; exact hv⟩)
          exact ⟨r, run_lift aR noEcR bR rr, er, tr'⟩
        · cases run_exited hx rest
          exact ⟨mR, run_lift aR noEcR bR (.done (by simpa [Live, ← ex] using hx)), ex, tr⟩
      · simp only [not_or, Decidable.not_not] at leave
        exact ih reach₁ (Or.inr ⟨uE, rE, pE, xE, agE, raC, raA, raV, raK, path₁, leave.1,
          leave.2⟩)

/-- **Left finishes ⇒ right finishes alike**: in environment `E`, if `C[B]` finishes, then
    `C[B′]` has a finished run with the same exit and events (it is never stuck or diverging
    where `C[B]` is not). With `walk` and the determinism of `StepE` (`ctx_step`'s uniqueness),
    the right run is that one. Extra hypotheses: `B′` has no ECALL, and the right box run exists
    (for typed B′: `Rel.equiv_of_typed`'s first conjunct, totality). -/
theorem walk_total (rows : RowsOk WL WR T) (covD : ∀ q, T.cov q = true → ¬ T.D.mem q)
    (aL : ∀ pc, T.D.mem pc → WL.instr pc = BL.instr pc)
    (aR : ∀ pc, T.D.mem pc → WR.instr pc = BR.instr pc)
    (noEcR : ∀ pc, T.D.mem pc → WR.instr pc ≠ some .ecall)
    (indirect : ∀ u u' rd rs off, Reach E WL s0 u → T.cov u.pc = true →
      WL.instr u.pc = some (.jalr rd rs off) → StepE E WL Perm.top u u' → u'.pc ∈ T.J u.pc)
    (box : ∀ uE t m mR, CallIn E WL s0 uE → uE.pc = T.e → uE.exit = none → Agree T.Ein uE t →
      ¬ T.D.mem (uE.reg Reg.ra) → aligned (uE.reg Reg.ra) 4 →
      Rel.Run BL T.D uE m → Rel.Run BR T.D t mR →
      m.exit = mR.exit ∧ m.trace = mR.trace ∧
        (m.exit = none → Agree T.Eret m mR ∧ m.pc = uE.reg Reg.ra ∧ Preserved uE m))
    (boxT : ∀ uE t m, CallIn E WL s0 uE → uE.pc = T.e → uE.exit = none → Agree T.Ein uE t →
      ¬ T.D.mem (uE.reg Reg.ra) → aligned (uE.reg Reg.ra) 4 →
      Rel.Run BL T.D uE m → ∃ mR, Rel.Run BR T.D t mR)
    (h0 : T.cov s0.pc = true) (k0 : KHolds (T.K s0.pc) s0) {l : State}
    (runL : Core.Run (StepE E WL Perm.top) Live s0 l) :
    ∃ r, Core.Run (StepE E WR Perm.top) Live s0 r ∧ l.exit = r.exit ∧ l.trace = r.trace :=
  walk_total_aux rows covD aL aR noEcR indirect box boxT runL .refl
    (Or.inl ⟨h0, ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, k0⟩)

/-- No `jalr` among the covered instructions: the `indirect` hypothesis holds. -/
theorem indirect_of_noJalr (rows : RowsOk WL WR T)
    (h : ∀ p w, T.cov p = true → WL.fetch p = some w → ∀ rd rs off, decode w ≠ some (.jalr rd rs off)) :
    ∀ u u' rd rs off, Reach E WL s0 u → T.cov u.pc = true →
      WL.instr u.pc = some (.jalr rd rs off) → StepE E WL Perm.top u u' → u'.pc ∈ T.J u.pc := by
  intro u _ rd rs off _ cv hi _
  obtain ⟨w, hw, hd⟩ := fetch_of_instr hi
  exact absurd hd (h _ _ cv hw rd rs off)

end

end NoCompiler.Rel.Walk
