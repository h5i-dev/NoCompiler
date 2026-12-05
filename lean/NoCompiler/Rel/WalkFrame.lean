import NoCompiler.Rel.Walk

/-
Bytes a run never reads (review of #82, P0-1 (d)).

Two Linux processes started from the two executables have the same registers and the same
memory except the changed function's code bytes (the ELF's text mapping is in the memory too).
The original program never reads them: its every step is allowed by the type checker's
permission (`Reach W P …`), and `P`'s regions (the stack and the borrowed objects) miss the code.
So its run from either memory ends alike (`frame_total`): every register agrees, memory agrees
outside the region `z`, and loads (`LoadMiss`) and system-call buffers miss `z`.
-/
namespace NoCompiler.Rel.Walk
open NoCompiler NoCompiler.Rel.Agree

theorem writeBytes_congr {m m' : Word → Byte} {x : Word} (h : m x = m' x) :
    ∀ (a : Word) (bs : List Byte), writeBytes m a bs x = writeBytes m' a bs x
  | _, [] => h
  | a, b :: bs => by
    simp only [writeBytes]
    split
    · rfl
    · exact writeBytes_congr h (a + 1) bs

theorem ans_eqZ {z : Region} {u t : State} (E : Env) (h : AgreeZ (fun _ => true) z u t) :
    E.ans t = E.ans u := by
  simp only [Env.ans, ← h.trace, ← h.reg 10 rfl, ← h.reg 11 rfl, ← h.reg 12 rfl, ← h.reg 17 rfl]

/-- The kernel's answer to `u` is an answer to `t` (same registers). -/
theorem sys_transferZ {z : Region} {u t : State} {a : Answer} (h : AgreeZ (fun _ => true) z u t)
    (hs : Sys u (a.apply u)) : Sys t (a.apply t) := by
  have e7 : t.reg Reg.a7 = u.reg Reg.a7 := (h.reg 17 rfl).symm
  have e2 : t.reg Reg.a2 = u.reg Reg.a2 := (h.reg 12 rfl).symm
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

/-- After the same answer, the states agree again, if a `write`'s buffer misses `z`. -/
theorem sys_agreeZ {P : Perm} {z : Region} {u t : State} {a : Answer}
    (hav : ∀ x, P.readable x → ¬ z.mem x) (h : AgreeZ (fun _ => true) z u t) (ok : SysOk P u)
    (hs : Sys u (a.apply u)) : AgreeZ (fun _ => true) z (a.apply u) (a.apply t) := by
  have e10 : t.reg Reg.a0 = u.reg Reg.a0 := (h.reg 10 rfl).symm
  have e11 : t.reg Reg.a1 = u.reg Reg.a1 := (h.reg 11 rfl).symm
  have regs : ∀ r, t.reg r = u.reg r := fun r => (h.reg r rfl).symm
  have hp : t.pc = u.pc := h.pc.symm
  have base : ∀ v : Word, AgreeZ (fun _ => true) z (u.sysRet v) (t.sysRet v) := fun v =>
    ⟨by simp [State.sysRet, hp], fun x hx => by simpa [State.sysRet] using h.mem x hx,
      by simpa [State.sysRet] using h.trace, by simpa [State.sysRet] using h.exit,
      fun r _ => by
        simp only [State.sysRet, State.setPc_reg]
        by_cases hr : r = 10
        · subst hr; rfl
        · rw [State.reg_setReg_other _ _ _ _ hr, State.reg_setReg_other _ _ _ _ hr, regs]⟩
  cases a with
  | write r =>
    generalize hv : (Answer.write r).apply u = v at hs
    have tr := congrArg State.trace hv
    cases hs with
    | writeOk r' h7 hr _ _ =>
      simp only [Answer.apply, State.emit_trace, sysRet_trace, List.append_cancel_left_eq, List.cons.injEq,
        Event.write.injEq, and_true] at tr
      have er : r = r' := by simpa [readBytes_length] using congrArg List.length tr.2
      subst er
      have rb : readBytes t.mem (u.reg Reg.a1) r = readBytes u.mem (u.reg Reg.a1) r :=
        readBytes_congr fun k hk => (h.mem _ (hav _ (ok.1 h7 k (by omega)))).symm
      have b := base (BitVec.ofNat 64 r)
      simp only [Answer.apply, e10, e11, rb]
      exact ⟨b.pc, fun x hx => b.mem x hx, by simp [h.trace], b.exit, fun r' hr' => b.reg r' hr'⟩
    | _ => simp [Answer.apply] at tr
  | read ds =>
    have b := base (BitVec.ofNat 64 ds.length)
    simp only [Answer.apply, e10, e11]
    exact ⟨b.pc, fun x hx => writeBytes_congr (b.mem x hx) _ _, by simp [h.trace], b.exit,
      fun r' hr' => b.reg r' hr'⟩
  | err e => exact base _
  | exit =>
    simp only [Answer.apply, e10]
    exact ⟨h.pc, h.mem, by simp [h.trace], by simp, fun r hr => h.reg r hr⟩

theorem le_top (P : Perm) : P.le Perm.top := by
  have w : ∀ x, Perm.top.writable x := fun x =>
    ⟨⟨0, 2 ^ 64⟩, by simp [Perm.top], by simp only [Region.mem]; exact (x - 0).isLt⟩
  exact ⟨fun x _ => Perm.readable_of_writable (w x), fun x _ => w x⟩

theorem readsOk_all (i : Instr) : readsOk (fun _ => true) i = true := by
  simp [readsOk]

/-- **Frame.** A run of `W` from `s` (whose paths the permission `P` covers, `Reach`, ending only
    by exiting) finishes alike from any `t` that agrees with `s` on every register and on the
    memory outside `z`, if `P` cannot read `z`. -/
theorem frame_total {E : Env} {W : Code} {P : Perm} {D : Dom} {Q : State → Prop} {z : Region}
    (hav : ∀ x, P.readable x → ¬ z.mem x) (hQ : ∀ m, Q m → m.exit ≠ none) :
    ∀ {s l : State}, Core.Run (StepE E W Perm.top) Live s l → NoCompiler.Reach W P D Q s →
      ∀ t, AgreeZ (fun _ => true) z s t →
        ∃ r, Core.Run (StepE E W Perm.top) Live t r ∧ l.exit = r.exit ∧ l.trace = r.trace := by
  intro s l run
  induction run with
  | done h =>
    intro _ t ag
    exact ⟨t, .done (fun ht => h (by rw [Live, ag.exit]; exact ht)), ag.exit, ag.trace⟩
  | @step s s₁ l live st _ ih =>
    intro hR t ag
    cases hR with
    | done hq => exact absurd live (hQ _ hq)
    | step _ hex hall =>
      obtain ⟨t0, h0⟩ := hex
      have stP := h0.restrict st.1
      obtain ⟨i, hi, okI, _⟩ := stP.instrOk
      have hiR : W.instr t.pc = some i := by rw [← ag.pc]; exact hi
      have liveR : t.exit = none := ag.exit ▸ live
      by_cases hE : i = .ecall
      · subst hE
        cases stP with
        | exec _ hi' _ hx => rw [hi] at hi'; cases hi'; simp [exec_ecall] at hx
        | sys _ _ sok sys =>
          have e1 := st.2 hi
          have hs : Sys s ((E.ans s).apply s) := e1 ▸ sys
          have eqA := ans_eqZ E ag
          have ag₁ := sys_agreeZ hav ag sok hs
          have sokR : SysOk P t := by
            simp only [SysOk, ← ag.reg 17 rfl, ← ag.reg 11 rfl, ← ag.reg 12 rfl]; exact sok
          have ag₂ : AgreeZ (fun _ => true) z s₁ ((E.ans s).apply t) := by rw [e1]; exact ag₁
          obtain ⟨r, runR, ex, tr⟩ := ih (hall _ (h0.restrict st.1)) _ ag₂
          have sokT : SysOk Perm.top t :=
            ⟨fun h7 => Perm.canRead_mono (le_top P) (sokR.1 h7),
              fun h7 => Perm.canWrite_mono (le_top P) (sokR.2 h7)⟩
          exact ⟨r, .step liveR ⟨.sys liveR hiR sokT (sys_transferZ ag hs), fun _ => by rw [eqA]⟩ runR,
            ex, tr⟩
      · have miss : LoadMiss z s i := by
          intro op rd rs1 off e k hk
          subst e
          exact hav _ (okI k hk)
        obtain ⟨t₁, stR, ag₁, _⟩ := step_agreeZ ag hi hiR (readsOk_all i) miss hE stP
        obtain ⟨r, runR, ex, tr⟩ := ih (hall _ stP) t₁ (ag₁.mono fun r _ => by simp only [after]; cases dest i <;> simp [add])
        exact ⟨r, .step liveR ⟨stR.mono (le_top P),
          fun h => absurd (Option.some.inj (hiR.symm.trans h)) hE⟩ runR, ex, tr⟩

/-! ## Deterministic steps before the walker's start (an entry stub such as `_start`) -/

theorem step_det {E : Env} {W : Code} {P : Perm} {s s' v : State} {i : Instr}
    (hi : W.instr s.pc = some i) (ne : i ≠ .ecall) (hx : exec i s = some s')
    (st : Step W P s v) : v = s' := by
  cases st with
  | exec _ hi' _ hx' => rw [hi] at hi'; cases hi'; exact Option.some.inj (hx'.symm.trans hx)
  | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; exact absurd rfl ne

/-- Drop a first step that has only one outcome. -/
theorem run_peel {E : Env} {W : Code} {s s' l : State} {i : Instr} (hi : W.instr s.pc = some i)
    (ne : i ≠ .ecall) (hx : exec i s = some s') (live : s.exit = none)
    (run : Core.Run (StepE E W Perm.top) Live s l) : Core.Run (StepE E W Perm.top) Live s' l := by
  cases run with
  | done h => exact absurd live h
  | step _ st r => rw [← step_det (E := E) hi ne hx st.1]; exact r

/-- Add a first step. -/
theorem run_prepend {E : Env} {W : Code} {s s' r : State} {i : Instr} (hi : W.instr s.pc = some i)
    (ne : i ≠ .ecall) (hok : InstrOk Perm.top i s) (hx : exec i s = some s') (live : s.exit = none)
    (run : Core.Run (StepE E W Perm.top) Live s' r) : Core.Run (StepE E W Perm.top) Live s r :=
  .step live ⟨.exec live hi hok hx, fun h => absurd (Option.some.inj (hi.symm.trans h)) ne⟩ run

/-- `Reach` through a first step that has only one outcome. -/
theorem reach_prepend {W : Code} {P : Perm} {D : Dom} {Q : State → Prop} {s s' : State} {i : Instr}
    (hd : D.mem s.pc) (hi : W.instr s.pc = some i) (ne : i ≠ .ecall) (hok : InstrOk P i s)
    (hx : exec i s = some s') (live : s.exit = none) (h : NoCompiler.Reach W P D Q s') :
    NoCompiler.Reach W P D Q s :=
  .step hd ⟨s', .exec live hi hok hx⟩ fun v st => by
    rw [step_det (E := fun _ _ _ _ _ => .exit) hi ne hx st]; exact h

theorem reach_widen {W : Code} {P : Perm} {D D' : Dom} {Q : State → Prop}
    (sub : ∀ x, D.mem x → D'.mem x) : ∀ {s : State}, NoCompiler.Reach W P D Q s → NoCompiler.Reach W P D' Q s := by
  intro s h
  induction h with
  | done hq => exact .done hq
  | step hd hex _ ih => exact .step (sub _ hd) hex ih

end NoCompiler.Rel.Walk
