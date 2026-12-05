import RelTests.E2ETyped
import NoCompiler.Rel.Agree
-- O4 on a toy: two calls of the replaced function, related at each return only at the ABI level.
--
--   0x11100 mv s1, a0 ; mv s2, a1 ; jal ra, B ; mv a0, s1 ; mv a1, s2 ; jal ra, B ;
--           li a7, 93 ; ecall            (exit with the second result)
--   0x11120 B = sumL (left) / sumR (right), RelTests/SumTotal.lean
--
-- After a call the two states agree only on `Eret` = x0, a0 and the callee-saved registers
-- (+ pc, memory, trace, exit): what `Spec.Done` (Preserved) and `Obs.Eq` (a0, memory) give.
-- The other registers (a1–a7, t0–t6, ra) are NOT required to be equal: sumR leaves the end
-- pointer in a1, sumL leaves 0.
-- Context instructions are stepped with `Agree.step_agree` (each reads only agreeing
-- registers: a Bool check per instruction). The second call starts from states that differ in
-- dead registers; `total_equiv` needs one common entry state, so the right run is first moved
-- to the left entry state with `Agree.run_transport` (an agreement certificate over B′'s own
-- nine instructions: B′ reads only a0, a1, ra and registers it wrote itself).
namespace RelTests.E2ETwoCalls
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree RelTests.SumTotal
open RelTests.E2ETyped (Live c2_run)

def ofList (l : List Nat) : Reg → Bool := fun r => l.contains r.val

/-- Callee-saved registers and x0 (`Spec.preservedRegs` + 0). -/
def saved : List Nat := [0, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
/-- Agreeing at B's entry: arguments a0, a1, the return address, callee-saved. -/
def E : Reg → Bool := ofList (saved ++ [1, 10, 11])
/-- Agreeing after B returns: a0 and callee-saved. -/
def Eret : Reg → Bool := ofList (saved ++ [10])

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p t ih =>
    rcases p with ⟨k, v⟩
    simp only [List.lookup] at h
    by_cases e : a = k
    · subst e; simp at h; subst h; simp
    · have : (a == k) = false := by simpa using e
      rw [this] at h; exact List.mem_cons_of_mem _ (ih h)

/-- The agreement certificate of B′ (`sumR` at 0x11120). -/
def tbl : List (Word × (Reg → Bool)) :=
  [(0x11120, E), (0x11124, ofList (saved ++ [1, 10, 11, 12])),
   (0x11128, ofList (saved ++ [1, 10, 11, 12])), (0x1112c, ofList (saved ++ [1, 10, 11, 12])),
   (0x11130, ofList (saved ++ [1, 10, 11, 12, 13])), (0x11134, ofList (saved ++ [1, 10, 11, 12, 13])),
   (0x11138, ofList (saved ++ [1, 10, 11, 12, 13])), (0x1113c, ofList (saved ++ [1, 10, 11, 12])),
   (0x11140, ofList (saved ++ [1, 10, 11, 12]))]
def VR (q : Word) : Reg → Bool := match tbl.lookup q with | some v => v | none => Eret

theorem certR : certOk codeR VR Eret = true := by decide +kernel

theorem tbl_keys : tbl.all (fun e => codeR.entries.any (·.1 == e.1)) = true := by decide +kernel

theorem outsideR : ∀ q, (∀ w, (q, w) ∉ codeR.entries) → VR q = Eret := by
  intro q hq
  unfold VR
  cases hl : tbl.lookup q with
  | none => rfl
  | some v =>
    exfalso
    obtain ⟨e, he, hk⟩ := List.any_eq_true.1 (List.all_eq_true.1 tbl_keys (q, v) (lookup_mem hl))
    exact hq e.2 (by simp only [beq_iff_eq] at hk; rw [← hk]; exact he)

theorem VR_ret : ∀ q, sub Eret (VR q) = true := by
  intro q
  unfold VR
  cases hl : tbl.lookup q with
  | none => decide
  | some v =>
    have all : tbl.all (fun e => sub Eret e.2) = true := by decide +kernel
    exact List.all_eq_true.1 all _ (lookup_mem hl)

theorem entries_in : codeR.entries.all (fun e => decide (DR.mem e.1)) = true := by decide +kernel

theorem Agree.symm {V : Reg → Bool} {s t : State} (h : Agree V s t) : Agree V t s :=
  ⟨h.pc.symm, h.mem.symm, h.trace.symm, h.exit.symm, fun r hr => (h.reg r hr).symm⟩

theorem Agree.refl (V : Reg → Bool) (s : State) : Agree V s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem ret_mask (x : Word) (h : aligned x 4) : (x + (0 : BitVec 12).signExtend 64) &&& ~~~1 = x := by
  have h0 : x.getLsbD 0 = false := by
    unfold aligned at h
    simp [BitVec.getLsbD, Nat.testBit]; omega
  have z : x + (0 : BitVec 12).signExtend 64 = x := by
    have : (0 : BitVec 12).signExtend 64 = 0 := by decide
    rw [this]; bv_omega
  ext i hi
  rw [z]
  simp only [BitVec.getElem_and, BitVec.getElem_not]
  by_cases e : i = 0
  · subst e; simp_all [BitVec.getLsbD_eq_getElem]
  · simp [e]

theorem saved_cases : ∀ r : Reg, Eret r = true → r ≠ 10 → r = 0 ∨ r ∈ preservedRegs := by
  decide

/-- One call of B / B′ from entry states agreeing on `E` (O4's step). The left entry state
    satisfies both signatures (the caller's side of the contract). Result: the same exit and
    events; if no exit, the states agree on `Eret`, the left returns to its `ra`, and the left
    memory is unchanged (sum's signature has no writable capability and no stack). -/
theorem call_abi (T : Typed.TokEnv) (a b : Typed.Val × Typed.TokFp) {tL tR mL mR : State}
    (ag : Agree E tL tR) (heL : Entry DL eL tL)
    (hpL : fnL.sig.Pre T a.1 a.2 tL) (hpR : fnR.sig.Pre T b.1 b.2 tL)
    (bL : NoCompiler.Rel.Run codeL DL tL mL) (bR : NoCompiler.Rel.Run codeR DR tR mR) :
    mL.exit = mR.exit ∧ mL.trace = mR.trace ∧
      (mL.exit = none → Agree Eret mL mR ∧ mL.pc = tL.reg Reg.ra ∧ mL.mem = tL.mem ∧
        Preserved tL mL) := by
  -- move the right run to the left entry state
  have pcR : tR.pc = 0x11120#64 := ag.pc ▸ heL.pc
  have raR : ∀ w, ((tR.reg 1 + (0 : BitVec 12).signExtend 64) &&& ~~~1, w) ∉ codeR.entries := by
    intro w hw
    have e1 : tR.reg 1 = tL.reg 1 := (ag.reg 1 (by decide)).symm
    rw [e1, ret_mask _ heL.retAligned] at hw
    apply heL.ret
    have := of_decide_eq_true (List.all_eq_true.1 entries_in _ hw)
    simpa [DR, DL, fnR, fnL, RelTests.SumTotal.Right.fn_sum_endptr,
      RelTests.SumTotal.Left.fn_sum] using this
  have agR : Agree (VR tR.pc) tR tL := by
    rw [pcR]; exact Agree.symm ag
  obtain ⟨mR', bR', agm⟩ := run_transport certR outsideR bR agR raR
  -- the typed contracts and the certificate, from the one left entry state
  have hcs : tL.setPc eR = tL := by
    have : tL.pc = eR := heL.pc
    cases tL; simp_all [State.setPc]
  have heR : Entry DR eR (tL.setPc eR) := hcs ▸ heL
  obtain ⟨-, doneL, doneR, obs⟩ := total_equiv T tL a b heL hpL heR (hcs ▸ hpR)
  have bR'' : NoCompiler.Rel.Run codeR DR (tL.setPc eR) mR' := hcs ▸ bR'
  obtain ⟨hpc, hex, htr, hregs, hmem⟩ := obs mL mR' bL bR''
  have agm' := Agree.symm (agm.mono (sub_sound (VR_ret mR.pc)))
  refine ⟨hex.trans agm'.exit, htr.trans agm'.trace, fun ex => ?_⟩
  obtain ⟨_, hra, presL, _⟩ : mL.exit = none ∧ mL.pc = tL.reg Reg.ra ∧ Preserved tL mL ∧ _ := by
    rcases doneL mL bL with h | ⟨hx, _⟩
    · exact h
    · exact absurd ex hx
  obtain ⟨_, _, presR, _⟩ : mR'.exit = none ∧ _ ∧ Preserved (tL.setPc eR) mR' ∧ _ := by
    rcases doneR mR' bR'' with h | ⟨hx, _⟩
    · exact h
    · exact absurd (hex ▸ ex) hx
  have frame : mL.mem = tL.mem := by
    have hv := (Typed.Fn.check_sound_leaf fnL codeL T chkL rfl).frame a tL heL hpL
    funext x
    refine (Exec.run_all hv mL bL).2 x ?_
    rintro ⟨r, hr, hm⟩
    simp [Spec.perm, Typed.Sig.spec, Typed.Sig.writeRegions, Typed.Sig.entryCaps, fnL,
      RelTests.SumTotal.Left.fn_sum, RelTests.SumTotal.Left.sig_sum, Typed.Cap.exclusive,
      Spec.stackRegion] at hr
    subst hr
    simp [Region.mem] at hm
  have mem0 : ∀ x, mL.mem x = mR'.mem x := fun x => hmem x (by
    rw [show cert.obs.zone = 0 from rfl]; simp [Spec.stackRegion, Region.mem])
  refine ⟨⟨hpc.trans agm'.pc, funext fun x => (mem0 x).trans (congrFun agm'.mem x),
    htr.trans agm'.trace, hex.trans agm'.exit, fun r hr => ?_⟩, hra, frame, presL⟩
  by_cases r10 : r = 10
  · subst r10; exact (hregs 10 (by decide)).trans (agm'.reg 10 (by decide))
  · rcases saved_cases r hr r10 with h0 | hs
    · subst h0; simp [State.reg]
    · -- callee-saved: both sides preserve the common entry value
      have hR := presR r hs
      rw [hcs] at hR
      rw [presL r hs, ← agm'.reg r hr, hR]

/-! ## The context -/

def ctx2 : Array (BitVec 32) :=
  #[0x00050493#32, 0x00058913#32, 0x018000ef#32, 0x00048513#32,
    0x00090593#32, 0x00c000ef#32, 0x05d00893#32, 0x00000073#32]
def PA : Code := ⟨0x11100#64, ctx2 ++ codeL.words⟩
def PB : Code := ⟨0x11100#64, ctx2 ++ codeR.words⟩

theorem agree_range {W B : Code} (hb : B.base = W.base + 32#64) (hw : W.words = ctx2 ++ B.words)
    (pc : Word) (inside : (pc - B.base).toNat < 36) : W.instr pc = B.instr pc := by
  unfold Code.instr Code.fetch
  have e : (pc - W.base).toNat = (pc - B.base).toNat + 32 := by
    have : pc - W.base = (pc - B.base) + 32#64 := by rw [hb]; bv_omega
    rw [this, BitVec.toNat_add, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [e, hw]
  generalize (pc - B.base).toNat = k at inside ⊢
  have h8 : (k + 32) / 4 = k / 4 + 8 := by omega
  have hm : (k + 32) % 4 = k % 4 := by omega
  simp only [hm, h8]
  split
  · rw [Array.getElem?_append_right (by simp [ctx2])]
    simp [ctx2]
  · rfl

theorem agreeL : ∀ pc, DL.mem pc → PA.instr pc = codeL.instr pc := fun pc h => by
  apply agree_range rfl rfl
  simpa [DL, Dom.mem, fnL, eL, RelTests.SumTotal.Left.fn_sum, codeL] using h

theorem agreeR : ∀ pc, DR.mem pc → PB.instr pc = codeR.instr pc := fun pc h => by
  apply agree_range rfl rfl
  simpa [DR, Dom.mem, fnR, eR, RelTests.SumTotal.Right.fn_sum_endptr, codeR] using h

/-- One shared context instruction (not ECALL, one successor `q`) on agreeing states. -/
theorem ctx_step {V : Reg → Bool} {u t l r : State} {p q : Word} {i : Instr}
    (ag : Agree V u t) (hp : u.pc = p) (hiL : PA.instr p = some i) (hiR : PB.instr p = some i)
    (ok : readsOk V i = true) (ne : i ≠ .ecall) (hs : succs p i = some [q])
    (live : u.exit = none)
    (runL : Core.Run (Step PA Perm.top) Live u l) (runR : Core.Run (Step PB Perm.top) Live t r) :
    ∃ u' t', exec i u = some u' ∧ u'.pc = q ∧ u'.exit = none ∧ Agree (after V i) u' t' ∧
      Core.Run (Step PA Perm.top) Live u' l ∧ Core.Run (Step PB Perm.top) Live t' r := by
  cases runL with
  | done h => exact absurd live h
  | @step _ u' _ _ stL restL =>
  cases runR with
  | done h => exact absurd (show Live t by simpa [Live, ← ag.exit] using live) h
  | @step _ t'' _ _ stR restR =>
  obtain ⟨t', _, ag', uniq⟩ := step_agree ag (hp ▸ hiL) (ag.pc ▸ hp ▸ hiR) ok ne stL
  have hx : exec i u = some u' := by
    cases stL with
    | exec _ hi' _ hx => rw [hp, hiL] at hi'; cases hi'; exact hx
    | sys _ hi' _ _ => rw [hp, hiL] at hi'; cases hi'; exact absurd rfl ne
  cases uniq _ stR
  have pc' : u'.pc = q := by simpa using exec_succ hx [q] (hp ▸ hs)
  exact ⟨u', _, hx, pc', (exec_exit hx).1.trans live, ag', restL, restR⟩

/-- Pre of a signature reading `a0`, `a1`, `sp` and memory transfers between states equal there. -/
theorem pre_transfer {σ : Typed.Sig} {T : Typed.TokEnv} {ι : Typed.Val} {F : Typed.TokFp}
    {u v : State} (h : σ.Pre T ι F u) (hin : ∀ p ∈ σ.inRegs, v.reg p.1 = u.reg p.1)
    (esp : v.reg Reg.sp = u.reg Reg.sp) (em : v.mem = u.mem) : σ.Pre T ι F v := by
  obtain ⟨r, p, c, sep, st, sk⟩ := h
  have sr : Spec.stackRegion v σ.stack = Spec.stackRegion u σ.stack := by
    simp only [Spec.stackRegion, esp]
  refine ⟨fun q hq => (hin q hq) ▸ r q hq, p, em ▸ c, sep, sr ▸ st, esp ▸ sk⟩

theorem inL : ∀ p ∈ fnL.sig.inRegs, p.1 = 10 ∨ p.1 = 11 := by
  intro p hp; simp [fnL, RelTests.SumTotal.Left.fn_sum, RelTests.SumTotal.Left.sig_sum] at hp
  rcases hp with rfl | rfl <;> simp
theorem inR : ∀ p ∈ fnR.sig.inRegs, p.1 = 10 ∨ p.1 = 11 := by
  intro p hp
  simp [fnR, RelTests.SumTotal.Right.fn_sum_endptr, RelTests.SumTotal.Right.sig_sum_endptr] at hp
  rcases hp with rfl | rfl <;> simp

theorem pre_both {T : Typed.TokEnv} {a b : Typed.Val × Typed.TokFp} {u v : State}
    (hpL : fnL.sig.Pre T a.1 a.2 u) (hpR : fnR.sig.Pre T b.1 b.2 u)
    (e10 : v.reg 10 = u.reg 10) (e11 : v.reg 11 = u.reg 11)
    (esp : v.reg Reg.sp = u.reg Reg.sp) (em : v.mem = u.mem) :
    fnL.sig.Pre T a.1 a.2 v ∧ fnR.sig.Pre T b.1 b.2 v :=
  ⟨pre_transfer hpL (fun p hp => by rcases inL p hp with h | h <;> rw [h] <;> assumption) esp em,
   pre_transfer hpR (fun p hp => by rcases inR p hp with h | h <;> rw [h] <;> assumption) esp em⟩

theorem reg_setReg_self {u : State} {rd : Reg} {v : Word} (h : rd ≠ 0) :
    (u.setReg rd v).reg rd = v := by
  unfold State.setReg; split
  · contradiction
  · simp [State.reg, State.upd, h]

theorem mv_val {u u' : State} {rd rs : Reg} (h0 : rd ≠ 0)
    (hx : exec (.iop .addi rd rs 0) u = some u') : u'.reg rd = u.reg rs := by
  simp only [exec] at hx; cases hx
  have se0 : (0 : BitVec 12).signExtend 64 = 0 := by decide
  simp [reg_setReg_self h0, evalI]

theorem jal_val {u u' : State} {off : BitVec 21}
    (hx : exec (.jal 1 off) u = some u') : u'.reg 1 = u.pc + 4 := by
  simp only [exec, jumpTo] at hx
  cases ite_some hx
  simp [reg_setReg_self (show (1 : Reg) ≠ 0 by decide)]

theorem mem_same {i : Instr} {u u' : State} (hx : exec i u = some u')
    (ns : ∀ op rs1 rs2 off, i ≠ .store op rs1 rs2 off) : u'.mem = u.mem := by
  rcases exec_frame hx with h | ⟨op, rs1, rs2, off, e, _⟩
  · exact h
  · exact absurd e (ns _ _ _ _)

/-- A run that has already exited is finished. -/
theorem run_exited {W : Code} {m l : State} (ex : m.exit ≠ none)
    (run : Core.Run (Step W Perm.top) Live m l) : l = m := by
  cases run with
  | done _ => rfl
  | step h _ _ => exact absurd h ex

/-- Whole-program partial equivalence with two calls of the replaced function. Hypotheses:
    the program starts at 0x11100 live with a 16-byte aligned sp, and the arguments in a0, a1
    and memory satisfy both signatures (the caller's side of the contract, at the first call;
    the second call's `Pre` is derived: a0, a1 restored from s1, s2, sp preserved, memory
    unchanged by the left function). -/
theorem e2e (T : Typed.TokEnv) (a b : Typed.Val × Typed.TokFp)
    (s l r : State) (hpc : s.pc = 0x11100#64) (hlive : s.exit = none)
    (hsp : aligned (s.reg Reg.sp) 16)
    (hpL : fnL.sig.Pre T a.1 a.2 s) (hpR : fnR.sig.Pre T b.1 b.2 s)
    (runL : Core.Run (Step PA Perm.top) Live s l) (runR : Core.Run (Step PB Perm.top) Live s r) :
    l.exit = r.exit ∧ l.trace = r.trace := by
  have all : Agree (fun _ => true) s s := Agree.refl _ s
  -- mv s1, a0 ; mv s2, a1 ; jal ra, B
  obtain ⟨u1, t1, x1, p1, l1, ag1, rL1, rR1⟩ := ctx_step (i := .iop .addi 9 10 0)
    (q := 0x11104#64) all hpc (by decide) (by decide) (by decide) (by decide) (by decide)
    hlive runL runR
  obtain ⟨u2, t2, x2, p2, l2, ag2, rL2, rR2⟩ := ctx_step (i := .iop .addi 18 11 0)
    (q := 0x11108#64) ag1 p1 (by decide) (by decide) (by decide) (by decide) (by decide)
    l1 rL1 rR1
  obtain ⟨c1, d1, x3, p3, l3, ag3, rL3, rR3⟩ := ctx_step (i := .jal 1 0x18#21)
    (q := 0x11120#64) ag2 p2 (by decide) (by decide) (by decide) (by decide) (by decide)
    l2 rL2 rR2
  -- facts of the first call state (left), from the three instructions
  have k1 : ∀ q : Reg, q ≠ 9 → _ := fun q h => exec_reg x1 (r := q)
    (by simp only [dest, ne_eq, Option.some.injEq]; exact fun e => h e.symm)
  have k2 : ∀ q : Reg, q ≠ 18 → _ := fun q h => exec_reg x2 (r := q)
    (by simp only [dest, ne_eq, Option.some.injEq]; exact fun e => h e.symm)
  have k3 : ∀ q : Reg, q ≠ 1 → _ := fun q h => exec_reg x3 (r := q)
    (by simp only [dest, ne_eq, Option.some.injEq]; exact fun e => h e.symm)
  have c1_10 : c1.reg 10 = s.reg 10 := by rw [k3 10 (by decide), k2 10 (by decide), k1 10 (by decide)]
  have c1_11 : c1.reg 11 = s.reg 11 := by rw [k3 11 (by decide), k2 11 (by decide), k1 11 (by decide)]
  have c1_sp : c1.reg Reg.sp = s.reg Reg.sp := by
    rw [k3 2 (by decide), k2 2 (by decide), k1 2 (by decide)]
  have c1_9 : c1.reg 9 = s.reg 10 := by
    rw [k3 9 (by decide), k2 9 (by decide), mv_val (by decide) x1]
  have c1_18 : c1.reg 18 = s.reg 11 := by
    rw [k3 18 (by decide), mv_val (by decide) x2, k1 11 (by decide)]
  have c1_ra : c1.reg Reg.ra = 0x1110c#64 := by rw [show Reg.ra = 1 from rfl, jal_val x3, p2]; rfl
  have c1_mem : c1.mem = s.mem := by
    rw [mem_same x3 (by intros; simp), mem_same x2 (by intros; simp), mem_same x1 (by intros; simp)]
  have heL1 : Entry DL eL c1 :=
    ⟨p3, l3, by rw [c1_ra]; decide, by rw [c1_ra]; decide, c1_sp ▸ hsp⟩
  obtain ⟨hpL1, hpR1⟩ := pre_both hpL hpR c1_10 c1_11 c1_sp c1_mem
  have agE1 : Agree E c1 d1 := ag3.mono (sub_sound (by decide))
  -- first call
  obtain ⟨mL, bL, cL⟩ := E2EToy.run_split agreeL rL3
  obtain ⟨mR, bR, cR⟩ := E2EToy.run_split agreeR rR3
  obtain ⟨ex1, tr1, ret1⟩ := call_abi T a b agE1 heL1 hpL1 hpR1 bL bR
  by_cases e1 : mL.exit = none
  rotate_left
  · cases run_exited e1 cL; cases run_exited (ex1 ▸ e1) cR; exact ⟨ex1, tr1⟩
  obtain ⟨agm, pm, memm, presm⟩ := ret1 e1
  -- mv a0, s1 ; mv a1, s2 ; jal ra, B
  obtain ⟨v1, w1, y1, q1, n1, bg1, sL1, sR1⟩ := ctx_step (i := .iop .addi 10 9 0)
    (q := 0x11110#64) agm (pm.trans c1_ra) (by decide) (by decide) (by decide) (by decide)
    (by decide) e1 cL cR
  obtain ⟨v2, w2, y2, q2, n2, bg2, sL2, sR2⟩ := ctx_step (i := .iop .addi 11 18 0)
    (q := 0x11114#64) bg1 q1 (by decide) (by decide) (by decide) (by decide) (by decide)
    n1 sL1 sR1
  obtain ⟨c2, d2, y3, q3, n3, bg3, sL3, sR3⟩ := ctx_step (i := .jal 1 0xc#21)
    (q := 0x11120#64) bg2 q2 (by decide) (by decide) (by decide) (by decide) (by decide)
    n2 sL2 sR2
  have j1 : ∀ q : Reg, q ≠ 10 → _ := fun q h => exec_reg y1 (r := q)
    (by simp only [dest, ne_eq, Option.some.injEq]; exact fun e => h e.symm)
  have j2 : ∀ q : Reg, q ≠ 11 → _ := fun q h => exec_reg y2 (r := q)
    (by simp only [dest, ne_eq, Option.some.injEq]; exact fun e => h e.symm)
  have j3 : ∀ q : Reg, q ≠ 1 → _ := fun q h => exec_reg y3 (r := q)
    (by simp only [dest, ne_eq, Option.some.injEq]; exact fun e => h e.symm)
  have pres := fun q (h : q ∈ preservedRegs) => presm q h
  have c2_10 : c2.reg 10 = s.reg 10 := by
    rw [j3 10 (by decide), j2 10 (by decide), mv_val (by decide) y1, pres 9 (by decide), c1_9]
  have c2_11 : c2.reg 11 = s.reg 11 := by
    rw [j3 11 (by decide), mv_val (by decide) y2, j1 18 (by decide), pres 18 (by decide), c1_18]
  have c2_sp : c2.reg Reg.sp = s.reg Reg.sp := by
    rw [show Reg.sp = 2 from rfl, j3 2 (by decide), j2 2 (by decide), j1 2 (by decide),
      pres 2 (by decide)]
    exact c1_sp
  have c2_ra : c2.reg Reg.ra = 0x11118#64 := by rw [show Reg.ra = 1 from rfl, jal_val y3, q2]; rfl
  have c2_mem : c2.mem = s.mem := by
    rw [mem_same y3 (by intros; simp), mem_same y2 (by intros; simp), mem_same y1 (by intros; simp),
      memm, c1_mem]
  have heL2 : Entry DL eL c2 :=
    ⟨q3, n3, by rw [c2_ra]; decide, by rw [c2_ra]; decide, c2_sp ▸ hsp⟩
  obtain ⟨hpL2, hpR2⟩ := pre_both hpL hpR c2_10 c2_11 c2_sp c2_mem
  have agE2 : Agree E c2 d2 := bg3.mono (sub_sound (by decide))
  -- second call
  obtain ⟨mL2, bL2, cL2⟩ := E2EToy.run_split agreeL sL3
  obtain ⟨mR2, bR2, cR2⟩ := E2EToy.run_split agreeR sR3
  obtain ⟨ex2, tr2, ret2⟩ := call_abi T a b agE2 heL2 hpL2 hpR2 bL2 bR2
  by_cases e2 : mL2.exit = none
  rotate_left
  · cases run_exited e2 cL2; cases run_exited (ex2 ▸ e2) cR2; exact ⟨ex2, tr2⟩
  obtain ⟨agm2, pm2, -, -⟩ := ret2 e2
  -- li a7, 93 ; ecall
  have pL : mL2.pc = 0x11118#64 := pm2.trans c2_ra
  obtain ⟨xL, tL⟩ := c2_run pL e2 (by decide) (by decide) cL2
  obtain ⟨xR, tR⟩ := c2_run (agm2.pc ▸ pL) (ex2 ▸ e2) (by decide) (by decide) cR2
  have a0 : mL2.reg 10 = mR2.reg 10 := agm2.reg 10 (by decide)
  exact ⟨by rw [xL, xR, a0], by rw [tL, tR, tr2, a0]⟩

end RelTests.E2ETwoCalls
-- Axiom audit (expected: propext, Classical.choice, Quot.sound).
#print axioms RelTests.E2ETwoCalls.e2e
#print axioms NoCompiler.Rel.Agree.run_transport
