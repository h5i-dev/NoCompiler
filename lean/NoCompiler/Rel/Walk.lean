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

def isCallRa : Instr → Bool
  | .jal rd _ => rd == 1
  | _ => false

def exitKnown (K : Konst) : Bool := K.any fun x => x.1 == 17 && (x.2 == 93#64 || x.2 == 94#64)

/-- Successor `q` of instruction `i` at `p` (after-sets `A` for registers, `Ka` for constants). -/
def succOk (D : Dom) (e : Word) (V : Word → Reg → Bool) (K : Word → Konst) (Ein Eret : Reg → Bool)
    (p : Word) (i : Instr) (A : Reg → Bool) (Ka : Konst) (q : Word) : Bool :=
  if decide (D.mem q) then
    q == e && isCallRa i && sub Ein A && sub (V (p + 4)) Eret && !decide (D.mem (p + 4)) &&
      ((p + 4).toNat % 4 == 0) &&
      (K (p + 4)).all (fun x => decide (x.1 ∈ preservedRegs) && Ka.any (· == x))
  else sub (V q) A && ksub (K q) Ka

def rowOk (WL WR : Code) (D : Dom) (e : Word) (V : Word → Reg → Bool) (K : Word → Konst)
    (Ein Eret : Reg → Bool) (p : Word) (w : BitVec 32) : Bool :=
  decide (D.mem p) || (WR.fetch p == some w &&
    match decode w with
    | none => true
    | some i =>
      if i == .ecall then
        V p 10 && V p 17 &&
          (exitKnown (K p) || (sysRegs (V p) &&
            succOk D e V K Ein Eret p i (add (V p) 10) ((K p).filter (·.1 != 10)) (p + 4)))
      else
        readsOk (V p) i &&
          match succs p i with
          | some qs => qs.all (succOk D e V K Ein Eret p i (after (V p) i) (kAfter (K p) i))
          | none => WL.entries.all fun q =>
              decide (D.mem q.1) || (sub (V q.1) (after (V p) i) && ksub (K q.1) (kAfter (K p) i)))

def ctxOk (WL WR : Code) (D : Dom) (e : Word) (V : Word → Reg → Bool) (K : Word → Konst)
    (Ein Eret : Reg → Bool) : Bool :=
  WL.entries.all fun x => rowOk WL WR D e V K Ein Eret x.1 x.2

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

/-- Split a whole-image run at the first state that leaves `D` (`E2EToy.run_split`, for `StepE`). -/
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

section
variable {E : Env} {WL WR BL BR : Code} {D : Dom} {e : Word} {V : Word → Reg → Bool}
  {K : Word → Konst} {Ein Eret : Reg → Bool} {s0 : State}

/-- The invariant: in `C` the states agree on `V pc` (and the left constants hold); inside the
    box the left run is a prefix of a call from `uE`, the right side waits at its entry `t`. -/
def Inv (E : Env) (WL BL : Code) (D : Dom) (e : Word) (V : Word → Reg → Bool) (K : Word → Konst)
    (Ein Eret : Reg → Bool) (s0 u t : State) : Prop :=
  (¬ D.mem u.pc ∧ Agree (V u.pc) u t ∧ KHolds (K u.pc) u) ∨
  (∃ uE, Reach E WL s0 uE ∧ uE.pc = e ∧ uE.exit = none ∧ Agree Ein uE t ∧
    ¬ D.mem (uE.reg Reg.ra) ∧ aligned (uE.reg Reg.ra) 4 ∧ sub (V (uE.reg Reg.ra)) Eret = true ∧
    (∀ x ∈ K (uE.reg Reg.ra), x.1 ∈ preservedRegs ∧ uE.reg x.1 = x.2) ∧
    (∀ m, Rel.Run BL D u m → Rel.Run BL D uE m) ∧ D.mem u.pc ∧ u.exit = none)

theorem walk_aux (hctx : ctxOk WL WR D e V K Ein Eret = true)
    (aL : ∀ pc, D.mem pc → WL.instr pc = BL.instr pc)
    (aR : ∀ pc, D.mem pc → WR.instr pc = BR.instr pc)
    (indirect : ∀ u u' rd rs off, Reach E WL s0 u → ¬ D.mem u.pc →
      WL.instr u.pc = some (.jalr rd rs off) → StepE E WL Perm.top u u' → ¬ D.mem u'.pc)
    (box : ∀ uE t m mR, Reach E WL s0 uE → uE.pc = e → uE.exit = none → Agree Ein uE t →
      ¬ D.mem (uE.reg Reg.ra) → aligned (uE.reg Reg.ra) 4 →
      Rel.Run BL D uE m → Rel.Run BR D t mR →
      m.exit = mR.exit ∧ m.trace = mR.trace ∧
        (m.exit = none → Agree Eret m mR ∧ m.pc = uE.reg Reg.ra ∧ Preserved uE m)) :
    ∀ {u l}, Core.Run (StepE E WL Perm.top) Live u l → Reach E WL s0 u →
      ∀ {t r}, Inv E WL BL D e V K Ein Eret s0 u t →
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
    rcases inv with ⟨nD, ag, kh⟩ |
      ⟨uE, rE, pE, xE, agE, raD, raA, raV, raK, path, inD, ux⟩
    · ----- unchanged code
      obtain ⟨i, hi, _, _⟩ := st.1.instrOk
      obtain ⟨w, hw, hd⟩ := fetch_of_instr hi
      have row := List.all_eq_true.1 hctx _ (Code.mem_entries_of_fetch hw)
      simp only [rowOk, Bool.or_eq_true, decide_eq_true_eq] at row
      rcases row with h | row
      · exact absurd h nD
      simp only [Bool.and_eq_true, beq_iff_eq, hd] at row
      obtain ⟨fR, row⟩ := row
      have hiR : WR.instr t.pc = some i := by
        rw [← ag.pc]; unfold Code.instr; rw [fR]; exact hd
      cases runR with
      | done h => exact absurd (show Live t by simpa [Live, ← ag.exit] using live) h
      | @step _ t' _ _ stR restR =>
      by_cases hE : i = .ecall
      · subst hE
        simp only [beq_self_eq_true, if_true, Bool.and_eq_true, Bool.or_eq_true] at row
        obtain ⟨⟨o10, o17⟩, row⟩ := row
        rcases row with ek | ⟨sr, sc⟩
        · -- exit: deterministic
          obtain ⟨x, hxK, hx⟩ := List.any_eq_true.1 ek
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hx
          have h7 : u.reg Reg.a7 = 93#64 ∨ u.reg Reg.a7 = 94#64 := by
            rw [show Reg.a7 = x.1 from hx.1.symm, kh x hxK]; exact hx.2
          have h7' : t.reg Reg.a7 = 93#64 ∨ t.reg Reg.a7 = 94#64 := by
            rw [← ag.reg 17 o17]; exact h7
          have sL : Sys u u₁ := by
            cases st.1 with
            | exec _ hi' _ hx' => rw [hi] at hi'; cases hi'; simp [exec_ecall] at hx'
            | sys _ _ _ hs => exact hs
          have sR : Sys t t' := by
            cases stR.1 with
            | exec _ hi' _ hx' => rw [hiR] at hi'; cases hi'; simp [exec_ecall] at hx'
            | sys _ _ _ hs => exact hs
          cases sys_exit h7 sL; cases sys_exit h7' sR
          have a0 : t.reg Reg.a0 = u.reg Reg.a0 := (ag.reg 10 o10).symm
          rw [a0] at restR
          exact finish ((ag.halt _).emit _) (by simp) rest restR
        · have u₁e := st.2 hi
          have t'e := stR.2 hiR
          rw [ans_eq E ag sr] at t'e
          subst u₁e t'e
          have ag₁ := sys_agree ag sr (E.ans u)
          by_cases hx : ((E.ans u).apply u).exit = none
          · have pc₁ := apply_pc hx
            unfold succOk at sc
            split at sc
            · simp [isCallRa] at sc
            · rename_i hD
              simp only [Bool.and_eq_true] at sc
              refine ih reach₁ (Or.inl ⟨by rw [pc₁]; simpa using hD,
                ag₁.mono (by rw [pc₁]; exact sub_sound sc.1), ?_⟩) restR
              rw [pc₁]; exact ksub_sound sc.2 (kSys_sound kh)
          · exact finish ag₁ hx rest restR
      · simp only [beq_iff_eq, hE, if_false, Bool.and_eq_true] at row
        obtain ⟨rd, sc⟩ := row
        obtain ⟨t₁, _, ag₁, uniq⟩ := step_agree ag hi hiR rd hE st.1
        obtain rfl := uniq _ stR.1
        have hx : exec i u = some u₁ := by
          cases st.1 with
          | exec _ hi' _ hx => rw [hi] at hi'; cases hi'; exact hx
          | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; exact absurd rfl hE
        have kh₁ := kAfter_sound hx kh
        by_cases hxn : u₁.exit ≠ none
        · exact finish ag₁ hxn rest restR
        simp only [ne_eq, Decidable.not_not] at hxn
        cases hs : succs u.pc i with
        | some qs =>
          rw [hs] at sc
          have sq := List.all_eq_true.1 sc _ (exec_succ hx qs hs)
          unfold succOk at sq
          split at sq
          · rename_i hD
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not,
              decide_eq_true_eq] at sq
            obtain ⟨⟨⟨⟨⟨⟨qe, call⟩, ein⟩, vret⟩, nd4⟩, al4⟩, kret⟩ := sq
            cases i with
            | jal rd off =>
              simp only [isCallRa, beq_iff_eq] at call
              subst call
              have ra₁ : u₁.reg Reg.ra = u.pc + 4 := jal_ra hx
              refine ih reach₁ (Or.inr ⟨u₁, reach₁, qe, hxn, ag₁.mono (sub_sound ein),
                by rw [ra₁]; exact nd4, by rw [ra₁]; simpa [aligned] using al4,
                by rw [ra₁]; exact vret, ?_, fun m h => h, by simpa using hD, hxn⟩) restR
              intro x hx'
              rw [ra₁] at hx'
              have := List.all_eq_true.1 kret x hx'
              simp only [Bool.and_eq_true, decide_eq_true_eq] at this
              obtain ⟨y, hy, ey⟩ := List.any_eq_true.1 this.2
              simp only [beq_iff_eq] at ey
              exact ⟨this.1, ey ▸ kh₁ y hy⟩
            | _ => simp [isCallRa] at call
          · rename_i hD
            simp only [Bool.and_eq_true] at sq
            exact ih reach₁ (Or.inl ⟨by simpa using hD, ag₁.mono (sub_sound sq.1),
              ksub_sound sq.2 kh₁⟩) restR
        | none =>
          rw [hs] at sc
          obtain ⟨rd', rs', off', rfl⟩ := succs_none hs
          have hD := indirect u u₁ rd' rs' off' reach nD hi st
          by_cases hin : ∃ w', (u₁.pc, w') ∈ WL.entries
          · obtain ⟨w', hw'⟩ := hin
            have sq := List.all_eq_true.1 sc _ hw'
            simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at sq
            rcases sq with h | sq
            · exact absurd h hD
            exact ih reach₁ (Or.inl ⟨hD, ag₁.mono (sub_sound sq.1), ksub_sound sq.2 kh₁⟩) restR
          · exfalso
            cases rest with
            | done h => exact h hxn
            | step _ st' _ =>
              obtain ⟨_, hi', _, _⟩ := st'.1.instrOk
              obtain ⟨w', hw', _⟩ := fetch_of_instr hi'
              exact hin ⟨w', Code.mem_entries_of_fetch hw'⟩
    · ----- inside the changed region: the left runs on, the right waits at its entry
      have stB : Step BL Perm.top u u₁ := (step_iff_of_same_decode (aL _ inD)).mp st.1
      have path₁ : ∀ m, Rel.Run BL D u₁ m → Rel.Run BL D uE m := fun m h => path m (.step inD stB h)
      by_cases leave : ¬ D.mem u₁.pc ∨ u₁.exit ≠ none
      · have bL : Rel.Run BL D uE u₁ := path₁ u₁ (.done leave)
        obtain ⟨mR, bR, cR⟩ := run_splitE aR runR
        obtain ⟨ex, tr, ret⟩ := box uE t u₁ mR rE pE xE agE raD raA bL bR
        by_cases hx : u₁.exit = none
        · obtain ⟨ag, pc, pres⟩ := ret hx
          refine ih reach₁ (Or.inl ⟨by rw [pc]; exact raD,
            ag.mono (by rw [pc]; exact sub_sound raV), ?_⟩) cR
          intro x hx'
          rw [pc] at hx'
          obtain ⟨hp, hv⟩ := raK x hx'
          rw [pres x.1 hp]; exact hv
        · cases run_exited hx rest; cases run_exited (ex ▸ hx) cR; exact ⟨ex, tr⟩
      · simp only [not_or, Decidable.not_not] at leave
        exact ih reach₁ (Or.inr ⟨uE, rE, pE, xE, agE, raD, raA, raV, raK, path₁, leave.1,
          leave.2⟩) runR

/-- **Whole-program partial equivalence of `C[B]` and `C[B′]`** in a common environment `E`,
    from the start state `s0` (in `C`): the Bool table `ctxOk` for `C`, the black box for the
    changed region, and no indirect jump of `C` into it. -/
theorem walk (hctx : ctxOk WL WR D e V K Ein Eret = true)
    (aL : ∀ pc, D.mem pc → WL.instr pc = BL.instr pc)
    (aR : ∀ pc, D.mem pc → WR.instr pc = BR.instr pc)
    (indirect : ∀ u u' rd rs off, Reach E WL s0 u → ¬ D.mem u.pc →
      WL.instr u.pc = some (.jalr rd rs off) → StepE E WL Perm.top u u' → ¬ D.mem u'.pc)
    (box : ∀ uE t m mR, Reach E WL s0 uE → uE.pc = e → uE.exit = none → Agree Ein uE t →
      ¬ D.mem (uE.reg Reg.ra) → aligned (uE.reg Reg.ra) 4 →
      Rel.Run BL D uE m → Rel.Run BR D t mR →
      m.exit = mR.exit ∧ m.trace = mR.trace ∧
        (m.exit = none → Agree Eret m mR ∧ m.pc = uE.reg Reg.ra ∧ Preserved uE m))
    (h0 : ¬ D.mem s0.pc) (k0 : KHolds (K s0.pc) s0) {l r : State}
    (runL : Core.Run (StepE E WL Perm.top) Live s0 l)
    (runR : Core.Run (StepE E WR Perm.top) Live s0 r) :
    l.exit = r.exit ∧ l.trace = r.trace :=
  walk_aux hctx aL aR indirect box runL .refl (Or.inl ⟨h0, ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, k0⟩)
    runR


/-! ## Termination and no-stuck transfer (left finishes ⇒ right finishes alike) -/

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

theorem walk_total_aux (hctx : ctxOk WL WR D e V K Ein Eret = true)
    (aL : ∀ pc, D.mem pc → WL.instr pc = BL.instr pc)
    (aR : ∀ pc, D.mem pc → WR.instr pc = BR.instr pc)
    (noEcR : ∀ pc, D.mem pc → WR.instr pc ≠ some .ecall)
    (indirect : ∀ u u' rd rs off, Reach E WL s0 u → ¬ D.mem u.pc →
      WL.instr u.pc = some (.jalr rd rs off) → StepE E WL Perm.top u u' → ¬ D.mem u'.pc)
    (box : ∀ uE t m mR, Reach E WL s0 uE → uE.pc = e → uE.exit = none → Agree Ein uE t →
      ¬ D.mem (uE.reg Reg.ra) → aligned (uE.reg Reg.ra) 4 →
      Rel.Run BL D uE m → Rel.Run BR D t mR →
      m.exit = mR.exit ∧ m.trace = mR.trace ∧
        (m.exit = none → Agree Eret m mR ∧ m.pc = uE.reg Reg.ra ∧ Preserved uE m))
    (boxT : ∀ uE t m, Reach E WL s0 uE → uE.pc = e → uE.exit = none → Agree Ein uE t →
      ¬ D.mem (uE.reg Reg.ra) → aligned (uE.reg Reg.ra) 4 →
      Rel.Run BL D uE m → ∃ mR, Rel.Run BR D t mR) :
    ∀ {u l}, Core.Run (StepE E WL Perm.top) Live u l → Reach E WL s0 u →
      ∀ {t}, Inv E WL BL D e V K Ein Eret s0 u t →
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
    rcases inv with ⟨nD, ag, kh⟩ |
      ⟨uE, rE, pE, xE, agE, raD, raA, raV, raK, path, inD, ux⟩
    · obtain ⟨i, hi, okI, _⟩ := st.1.instrOk
      obtain ⟨w, hw, hd⟩ := fetch_of_instr hi
      have row := List.all_eq_true.1 hctx _ (Code.mem_entries_of_fetch hw)
      simp only [rowOk, Bool.or_eq_true, decide_eq_true_eq] at row
      rcases row with h | row
      · exact absurd h nD
      simp only [Bool.and_eq_true, beq_iff_eq, hd] at row
      obtain ⟨fR, row⟩ := row
      have hiR : WR.instr t.pc = some i := by
        rw [← ag.pc]; unfold Code.instr; rw [fR]; exact hd
      have liveR : t.exit = none := ag.exit ▸ live
      have uE' : WL.instr u.pc = some .ecall → u₁ = (E.ans u).apply u := st.2
      by_cases hE : i = .ecall
      · subst hE
        simp only [beq_self_eq_true, if_true, Bool.and_eq_true, Bool.or_eq_true] at row
        obtain ⟨⟨o10, o17⟩, row⟩ := row
        have sL : Sys u u₁ := by
          cases st.1 with
          | exec _ hi' _ hx' => rw [hi] at hi'; cases hi'; simp [exec_ecall] at hx'
          | sys _ _ _ hs => exact hs
        have u₁e := uE' hi
        rcases row with ek | ⟨sr, sc⟩
        · obtain ⟨x, hxK, hx⟩ := List.any_eq_true.1 ek
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hx
          have h7 : u.reg Reg.a7 = 93#64 ∨ u.reg Reg.a7 = 94#64 := by
            rw [show Reg.a7 = x.1 from hx.1.symm, kh x hxK]; exact hx.2
          have h7' : t.reg Reg.a7 = 93#64 ∨ t.reg Reg.a7 = 94#64 := by
            rw [← ag.reg 17 o17]; exact h7
          have ex := sys_exit h7 sL
          -- the environment answered `exit`
          have ans : E.ans u = .exit := by
            rw [u₁e] at ex
            cases ha : E.ans u <;> rw [ha] at ex <;>
              first | rfl |
                (have := congrArg State.exit ex
                 simp [Answer.apply, show u.exit = none from live] at this)
          have a0 : t.reg Reg.a0 = u.reg Reg.a0 := (ag.reg 10 o10).symm
          have stR : StepE E WR Perm.top t ((t.halt (t.reg Reg.a0)).emit (.exit (t.reg Reg.a0))) :=
            ⟨.sys liveR hiR (sysOk_exit h7') (.exit h7'), fun _ => by
              rw [ans_eq_exit E ag o10 o17 h7, ans]; rfl⟩
          cases run_exited (by rw [ex]; simp) rest
          refine ⟨_, .step liveR stR (.done (by simp [Live])), ?_, ?_⟩
          · rw [ex, a0]; simp
          · rw [ex, a0]; simp [ag.trace]
        · have hs : Sys u ((E.ans u).apply u) := u₁e ▸ sL
          have okR : SysOk Perm.top t := by
            cases st.1 with
            | exec _ hi' _ hx' => rw [hi] at hi'; cases hi'; simp [exec_ecall] at hx'
            | sys _ _ ok _ => exact sysOk_transfer ag sr ok
          have stR : StepE E WR Perm.top t ((E.ans u).apply t) :=
            ⟨.sys liveR hiR okR (sys_transfer ag sr hs), fun _ => by rw [ans_eq E ag sr]⟩
          subst u₁e
          have ag₁ := sys_agree ag sr (E.ans u)
          by_cases hx : ((E.ans u).apply u).exit = none
          · have pc₁ := apply_pc hx
            unfold succOk at sc
            split at sc
            · simp [isCallRa] at sc
            · rename_i hD
              simp only [Bool.and_eq_true] at sc
              obtain ⟨r, rr, er, tr⟩ := ih reach₁ (Or.inl ⟨by rw [pc₁]; simpa using hD,
                ag₁.mono (by rw [pc₁]; exact sub_sound sc.1),
                by rw [pc₁]; exact ksub_sound sc.2 (kSys_sound kh)⟩)
              exact ⟨r, .step liveR stR rr, er, tr⟩
          · cases run_exited hx rest
            obtain ⟨r, rr, er, tr⟩ := finishT (stepR := StepE E WR Perm.top) ag₁ hx
            exact ⟨r, .step liveR stR rr, er, tr⟩
      · simp only [beq_iff_eq, hE, if_false, Bool.and_eq_true] at row
        obtain ⟨rd, sc⟩ := row
        obtain ⟨t₁, stR0, ag₁, -⟩ := step_agree ag hi hiR rd hE st.1
        have stR : StepE E WR Perm.top t t₁ :=
          ⟨stR0, fun h => absurd (Option.some.inj (hiR.symm.trans h)) hE⟩
        have hx : exec i u = some u₁ := by
          cases st.1 with
          | exec _ hi' _ hx => rw [hi] at hi'; cases hi'; exact hx
          | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; exact absurd rfl hE
        have kh₁ := kAfter_sound hx kh
        suffices ∃ r, Core.Run (StepE E WR Perm.top) Live t₁ r ∧ l.exit = r.exit ∧
            l.trace = r.trace by
          obtain ⟨r, rr, er, tr⟩ := this
          exact ⟨r, .step liveR stR rr, er, tr⟩
        by_cases hxn : u₁.exit ≠ none
        · cases run_exited hxn rest; exact finishT ag₁ hxn
        simp only [ne_eq, Decidable.not_not] at hxn
        cases hs : succs u.pc i with
        | some qs =>
          rw [hs] at sc
          have sq := List.all_eq_true.1 sc _ (exec_succ hx qs hs)
          unfold succOk at sq
          split at sq
          · rename_i hD
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not,
              decide_eq_true_eq] at sq
            obtain ⟨⟨⟨⟨⟨⟨qe, call⟩, ein⟩, vret⟩, nd4⟩, al4⟩, kret⟩ := sq
            cases i with
            | jal rd off =>
              simp only [isCallRa, beq_iff_eq] at call
              subst call
              have ra₁ : u₁.reg Reg.ra = u.pc + 4 := jal_ra hx
              refine ih reach₁ (Or.inr ⟨u₁, reach₁, qe, hxn, ag₁.mono (sub_sound ein),
                by rw [ra₁]; exact nd4, by rw [ra₁]; simpa [aligned] using al4,
                by rw [ra₁]; exact vret, ?_, fun m h => h, by simpa using hD, hxn⟩)
              intro x hx'
              rw [ra₁] at hx'
              have := List.all_eq_true.1 kret x hx'
              simp only [Bool.and_eq_true, decide_eq_true_eq] at this
              obtain ⟨y, hy, ey⟩ := List.any_eq_true.1 this.2
              simp only [beq_iff_eq] at ey
              exact ⟨this.1, ey ▸ kh₁ y hy⟩
            | _ => simp [isCallRa] at call
          · rename_i hD
            simp only [Bool.and_eq_true] at sq
            exact ih reach₁ (Or.inl ⟨by simpa using hD, ag₁.mono (sub_sound sq.1),
              ksub_sound sq.2 kh₁⟩)
        | none =>
          rw [hs] at sc
          obtain ⟨rd', rs', off', rfl⟩ := succs_none hs
          have hD := indirect u u₁ rd' rs' off' reach nD hi st
          by_cases hin : ∃ w', (u₁.pc, w') ∈ WL.entries
          · obtain ⟨w', hw'⟩ := hin
            have sq := List.all_eq_true.1 sc _ hw'
            simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at sq
            rcases sq with h | sq
            · exact absurd h hD
            exact ih reach₁ (Or.inl ⟨hD, ag₁.mono (sub_sound sq.1), ksub_sound sq.2 kh₁⟩)
          · exfalso
            cases rest with
            | done h => exact h hxn
            | step _ st' _ =>
              obtain ⟨_, hi', _, _⟩ := st'.1.instrOk
              obtain ⟨w', hw', _⟩ := fetch_of_instr hi'
              exact hin ⟨w', Code.mem_entries_of_fetch hw'⟩
    · have stB : Step BL Perm.top u u₁ := (step_iff_of_same_decode (aL _ inD)).mp st.1
      have path₁ : ∀ m, Rel.Run BL D u₁ m → Rel.Run BL D uE m := fun m h => path m (.step inD stB h)
      by_cases leave : ¬ D.mem u₁.pc ∨ u₁.exit ≠ none
      · have bL : Rel.Run BL D uE u₁ := path₁ u₁ (.done leave)
        obtain ⟨mR, bR⟩ := boxT uE t u₁ rE pE xE agE raD raA bL
        obtain ⟨ex, tr, ret⟩ := box uE t u₁ mR rE pE xE agE raD raA bL bR
        by_cases hx : u₁.exit = none
        · obtain ⟨ag, pc, pres⟩ := ret hx
          obtain ⟨r, rr, er, tr'⟩ := ih reach₁ (Or.inl ⟨by rw [pc]; exact raD,
            ag.mono (by rw [pc]; exact sub_sound raV), by
              intro x hx'
              rw [pc] at hx'
              obtain ⟨hp, hv⟩ := raK x hx'
              rw [pres x.1 hp]; exact hv⟩)
          exact ⟨r, run_lift aR noEcR bR rr, er, tr'⟩
        · cases run_exited hx rest
          exact ⟨mR, run_lift aR noEcR bR (.done (by simpa [Live, ← ex] using hx)), ex, tr⟩
      · simp only [not_or, Decidable.not_not] at leave
        exact ih reach₁ (Or.inr ⟨uE, rE, pE, xE, agE, raD, raA, raV, raK, path₁, leave.1,
          leave.2⟩)

/-- **Left finishes ⇒ right finishes alike**: in environment `E`, if `C[B]` finishes, then
    `C[B′]` has a finished run with the same exit and events (it is never stuck or diverging
    where `C[B]` is not). Together with `walk` (every finished right run agrees) and the
    determinism of `StepE`. Extra hypotheses: `B′` has no ECALL, and the right box run exists
    (for typed B′: `Rel.equiv_of_typed`'s first conjunct, totality). -/
theorem walk_total (hctx : ctxOk WL WR D e V K Ein Eret = true)
    (aL : ∀ pc, D.mem pc → WL.instr pc = BL.instr pc)
    (aR : ∀ pc, D.mem pc → WR.instr pc = BR.instr pc)
    (noEcR : ∀ pc, D.mem pc → WR.instr pc ≠ some .ecall)
    (indirect : ∀ u u' rd rs off, Reach E WL s0 u → ¬ D.mem u.pc →
      WL.instr u.pc = some (.jalr rd rs off) → StepE E WL Perm.top u u' → ¬ D.mem u'.pc)
    (box : ∀ uE t m mR, Reach E WL s0 uE → uE.pc = e → uE.exit = none → Agree Ein uE t →
      ¬ D.mem (uE.reg Reg.ra) → aligned (uE.reg Reg.ra) 4 →
      Rel.Run BL D uE m → Rel.Run BR D t mR →
      m.exit = mR.exit ∧ m.trace = mR.trace ∧
        (m.exit = none → Agree Eret m mR ∧ m.pc = uE.reg Reg.ra ∧ Preserved uE m))
    (boxT : ∀ uE t m, Reach E WL s0 uE → uE.pc = e → uE.exit = none → Agree Ein uE t →
      ¬ D.mem (uE.reg Reg.ra) → aligned (uE.reg Reg.ra) 4 →
      Rel.Run BL D uE m → ∃ mR, Rel.Run BR D t mR)
    (h0 : ¬ D.mem s0.pc) (k0 : KHolds (K s0.pc) s0) {l : State}
    (runL : Core.Run (StepE E WL Perm.top) Live s0 l) :
    ∃ r, Core.Run (StepE E WR Perm.top) Live s0 r ∧ l.exit = r.exit ∧ l.trace = r.trace :=
  walk_total_aux hctx aL aR noEcR indirect box boxT runL .refl
    (Or.inl ⟨h0, ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, k0⟩)

/-- `C` has no indirect jump outside `D`: the `indirect` hypothesis holds (Bool). -/
def noJalr (WL : Code) (D : Dom) : Bool :=
  WL.entries.all fun x => decide (D.mem x.1) || match decode x.2 with
    | some (.jalr ..) => false
    | _ => true

theorem indirect_of_noJalr {WL : Code} {D : Dom} (h : noJalr WL D = true) :
    ∀ u u' rd rs off, Reach E WL s0 u → ¬ D.mem u.pc →
      WL.instr u.pc = some (.jalr rd rs off) → StepE E WL Perm.top u u' → ¬ D.mem u'.pc := by
  intro u _ rd rs off _ nD hi _
  obtain ⟨w, hw, hd⟩ := fetch_of_instr hi
  have := List.all_eq_true.1 h _ (Code.mem_entries_of_fetch hw)
  simp [nD, hd] at this

end

end NoCompiler.Rel.Walk
