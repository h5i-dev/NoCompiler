import RelTests.WalkToy.Typed
import NoCompiler.Rel.InferTyped
/-
The walker's black box for any candidate `B′` of `sum`, from the candidate's own facts (its
relational theorem in `total_equiv_left`'s form, and its register certificate for
`Agree.run_transport`) and the one-time `callPre` (`Typed.lean`). Nothing here depends on a
particular candidate or on the unchanged code; `Cand*.lean` instantiate `Cand`.
-/
namespace RelTests.WalkToy
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree NoCompiler.Rel.Walk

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

/-- `sum` on its own code (a leaf): it writes no memory. -/
theorem chkB : Typed.fn_sum.check segB.code = true := by decide +kernel

theorem frameB (TE : Typed.TokEnv) (a : Typed.Val × Typed.TokFp) {tL mL : State}
    (heL : Entry DB eB tL) (hpL : Typed.sig_sum.Pre TE a.1 a.2 tL)
    (bL : NoCompiler.Rel.Run segB.code DB tL mL) : mL.mem = tL.mem := by
  have hv := (Typed.Fn.check_sound_leaf Typed.fn_sum segB.code TE chkB rfl).frame a tL heL hpL
  funext x
  refine (Exec.run_all hv mL bL).2 x ?_
  rintro ⟨r, hr, hm⟩
  simp [Spec.perm, Typed.Sig.spec, Typed.Sig.writeRegions, Typed.Sig.entryCaps, Typed.fn_sum,
    Typed.sig_sum, Typed.Cap.exclusive, Spec.stackRegion] at hr
  subst hr
  simp [Region.mem] at hm

section
variable {codeR : Code} {VR : Word → Reg → Bool} {σR : Typed.Sig} {obs : Obs}

/-- What a candidate provides (all about `B` and `B′`; nothing about `C`). -/
structure Cand (codeR : Code) (VR : Word → Reg → Bool) (σR : Typed.Sig) (obs : Obs) : Prop where
  certR : certOk codeR VR Eret = true
  outsideR : ∀ q, (∀ w, (q, w) ∉ codeR.entries) → VR q = Eret
  VR_ret : ∀ q, sub Eret (VR q) = true
  VR0 : VR eB = E
  entries_in : codeR.entries.all (fun e => decide (DB.mem e.1)) = true
  teq : ∀ (TE : Typed.TokEnv) (s : State) (a : Typed.Val × Typed.TokFp),
    Entry DB eB s → Typed.sig_sum.Pre TE a.1 a.2 s → Entry DB eB (s.setPc eB) →
    (∃ sL sR, NoCompiler.Rel.Run segB.code DB s sL ∧ NoCompiler.Rel.Run codeR DB (s.setPc eB) sR) ∧
    (∀ sL, NoCompiler.Rel.Run segB.code DB s sL → (Typed.sig_sum.spec TE).Done a s sL) ∧
    (∀ sR, NoCompiler.Rel.Run codeR DB (s.setPc eB) sR → (σR.spec TE).Done a (s.setPc eB) sR) ∧
    (∀ sL sR, NoCompiler.Rel.Run segB.code DB s sL → NoCompiler.Rel.Run codeR DB (s.setPc eB) sR →
      obs.Eq s sL sR)
  out10 : (10 : Reg) ∈ obs.outs

theorem Cand.raOut (C : Cand codeR VR σR obs) {tL tR : State} (ag : Agree E tL tR)
    (heL : Entry DB eB tL) :
    ∀ w, ((tR.reg 1 + (0 : BitVec 12).signExtend 64) &&& ~~~1, w) ∉ codeR.entries := by
  intro w hw
  have e1 : tR.reg 1 = tL.reg 1 := (ag.reg 1 (by decide)).symm
  rw [e1, ret_mask _ heL.retAligned] at hw
  exact heL.ret (of_decide_eq_true (List.all_eq_true.1 C.entries_in _ hw))

theorem setPc_self {s : State} {p : Word} (h : s.pc = p) : s.setPc p = s := by
  cases s; simp_all [State.setPc]

/-- One call of `B` / `B′` from entry states agreeing on `E`. -/
theorem Cand.call (C : Cand codeR VR σR obs) (TE : Typed.TokEnv) (a : Typed.Val × Typed.TokFp)
    {tL tR mL mR : State} (ag : Agree E tL tR) (heL : Entry DB eB tL)
    (hpL : Typed.sig_sum.Pre TE a.1 a.2 tL)
    (bL : NoCompiler.Rel.Run segB.code DB tL mL) (bR : NoCompiler.Rel.Run codeR DB tR mR) :
    mL.exit = mR.exit ∧ mL.trace = mR.trace ∧
      (mL.exit = none → AgreeZ Eret ⟨tL.reg 2 - BitVec.ofNat 64 obs.zone, obs.zone⟩ mL mR ∧
        mL.pc = tL.reg Reg.ra ∧ Preserved tL mL) := by
  have pcR : tR.pc = eB := ag.pc ▸ heL.pc
  have agR : Agree (VR tR.pc) tR tL := by rw [pcR, C.VR0]; exact Agree.symm ag
  obtain ⟨mR', bR', agm⟩ := run_transport C.certR C.outsideR bR agR (C.raOut ag heL)
  have hcs : tL.setPc eB = tL := setPc_self heL.pc
  obtain ⟨-, doneL, doneR, hobs⟩ := C.teq TE tL a heL hpL (hcs ▸ heL)
  have bR'' : NoCompiler.Rel.Run codeR DB (tL.setPc eB) mR' := hcs ▸ bR'
  obtain ⟨hpc, hex, htr, hregs, hmem⟩ := hobs mL mR' bL bR''
  have agm' := Agree.symm (agm.mono (sub_sound (C.VR_ret mR.pc)))
  refine ⟨hex.trans agm'.exit, htr.trans agm'.trace, fun ex => ?_⟩
  obtain ⟨_, hra, presL, _⟩ : mL.exit = none ∧ mL.pc = tL.reg Reg.ra ∧ Preserved tL mL ∧ _ := by
    rcases doneL mL bL with h | ⟨hx, _⟩
    · exact h
    · exact absurd ex hx
  obtain ⟨_, _, presR, _⟩ : mR'.exit = none ∧ _ ∧ Preserved (tL.setPc eB) mR' ∧ _ := by
    rcases doneR mR' bR'' with h | ⟨hx, _⟩
    · exact h
    · exact absurd (hex ▸ ex) hx
  have memZ : ∀ x, ¬ (Region.mk (tL.reg 2 - BitVec.ofNat 64 obs.zone) obs.zone).mem x →
      mL.mem x = mR.mem x := fun x hx =>
    (hmem x (by simpa [Spec.stackRegion] using hx)).trans (congrFun agm'.mem x)
  refine ⟨⟨hpc.trans agm'.pc, memZ,
    htr.trans agm'.trace, hex.trans agm'.exit, fun r hr => ?_⟩, hra, presL⟩
  by_cases r10 : r = 10
  · subst r10; exact (hregs 10 C.out10).trans (agm'.reg 10 (by decide))
  · rcases saved_cases r hr r10 with h0 | hs
    · subst h0; simp [State.reg]
    · have hR := presR r hs
      rw [hcs] at hR
      rw [presL r hs, ← agm'.reg r hr, hR]

/-- `B′` finishes from an agreeing entry state. -/
theorem Cand.total (C : Cand codeR VR σR obs) (TE : Typed.TokEnv) (a : Typed.Val × Typed.TokFp)
    {tL tR : State} (ag : Agree E tL tR) (heL : Entry DB eB tL)
    (hpL : Typed.sig_sum.Pre TE a.1 a.2 tL) : ∃ mR, NoCompiler.Rel.Run codeR DB tR mR := by
  have hcs : tL.setPc eB = tL := setPc_self heL.pc
  obtain ⟨⟨-, sR, -, bR⟩, -⟩ := C.teq TE tL a heL hpL (hcs ▸ heL)
  rw [hcs] at bR
  have raL : ∀ w, ((tL.reg 1 + (0 : BitVec 12).signExtend 64) &&& ~~~1, w) ∉ codeR.entries :=
    C.raOut (Agree.refl _ _) heL
  have agL : Agree (VR tL.pc) tL tR := by rw [heL.pc, C.VR0]; exact ag
  obtain ⟨mR, bR', -⟩ := run_transport C.certR C.outsideR bR agL raL
  exact ⟨mR, bR'⟩

/-- The walker's `box` for a candidate segment `s'` (its code is `codeR`), in any program whose
    changed region is `sum` (`Tab` fields `D`/`e`/`Ein`/`Eret` as here, original code `sB`), from
    the one-time `callPre` of that program `Wc`. -/
theorem Cand.box (C : Cand codeR VR σR obs) {s' sB : Seg} (hcode : s'.code = codeR)
    (hB : sB.code = segB.code) {T' : Tab} (hD : T'.D = DB) (he : T'.e = eB) (hi : T'.Ein = E)
    (hr : T'.Eret = Eret) (hz : obs.zone ≤ T'.Zret) (hz' : T'.Zret < 2 ^ 64) (hzin : T'.Zin = 0) (TE : Typed.TokEnv) {Wc : Code} {Env : Walk.Env} {s0 : State}
    (callPre : ∀ uE, CallIn Env Wc s0 uE → uE.pc = eB → Typed.G TE uE) :
    ∀ uE t m mR, CallIn Env Wc s0 uE → uE.pc = T'.e → uE.exit = none →
      AgreeZ T'.Ein ⟨uE.reg 2 - BitVec.ofNat 64 T'.Zin, T'.Zin⟩ uE t → ¬ T'.D.mem (uE.reg Reg.ra) → aligned (uE.reg Reg.ra) 4 →
      NoCompiler.Rel.Run sB.code T'.D uE m → NoCompiler.Rel.Run s'.code T'.D t mR →
      m.exit = mR.exit ∧ m.trace = mR.trace ∧
        (m.exit = none → AgreeZ T'.Eret ⟨uE.reg 2 - BitVec.ofNat 64 T'.Zret, T'.Zret⟩ m mR ∧
          m.pc = uE.reg Reg.ra ∧ Preserved uE m) := by
  rw [hD, he, hi, hr, hB, hcode]
  intro uE t m mR cE pE xE agE raD raA bL bR
  have agE := agE.agree hzin
  obtain ⟨sp, a, hp⟩ := callPre uE cE pE
  obtain ⟨ex, tr, ret⟩ := C.call TE a agE ⟨pE, xE, raD, raA, sp⟩ hp bL bR
  refine ⟨ex, tr, fun hx => ?_⟩
  obtain ⟨ag, pc, pres⟩ := ret hx
  exact ⟨ag.widen (below_widen hz hz' _), pc, pres⟩

theorem Cand.boxT (C : Cand codeR VR σR obs) {s' sB : Seg} (hcode : s'.code = codeR)
    (hB : sB.code = segB.code) {T' : Tab} (hD : T'.D = DB) (he : T'.e = eB) (hi : T'.Ein = E)
    (hzin : T'.Zin = 0) (TE : Typed.TokEnv) {Wc : Code} {Env : Walk.Env} {s0 : State}
    (callPre : ∀ uE, CallIn Env Wc s0 uE → uE.pc = eB → Typed.G TE uE) :
    ∀ uE t m, CallIn Env Wc s0 uE → uE.pc = T'.e → uE.exit = none →
      AgreeZ T'.Ein ⟨uE.reg 2 - BitVec.ofNat 64 T'.Zin, T'.Zin⟩ uE t → ¬ T'.D.mem (uE.reg Reg.ra) → aligned (uE.reg Reg.ra) 4 →
      NoCompiler.Rel.Run sB.code T'.D uE m → ∃ mR, NoCompiler.Rel.Run s'.code T'.D t mR := by
  rw [hD, he, hi, hcode]
  intro uE t m cE pE xE agE raD raA _
  have agE := agE.agree hzin
  obtain ⟨sp, a, hp⟩ := callPre uE cE pE
  exact C.total TE a agE ⟨pE, xE, raD, raA, sp⟩ hp

end

end RelTests.WalkToy
