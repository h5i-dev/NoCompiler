import RelTests.WalkZoneToy.Typed
import NoCompiler.Rel.InferTyped
/-
The walker's black box for a candidate `f′` of `f` whose entry memory may differ from `f`'s in the
`ez` bytes below sp (`Tab.Zin`): from the candidate's relational theorem in
`total_equiv_left_zone`'s form (`Rel.equiv_of_typed_leftZ`) and its register certificate for
`Agree.run_transport`, and the one-time `callPre` (`Typed.lean`).

The right run is moved (run transport, registers only) to the state with the left registers and
the right memory; the relational theorem compares it with the left run from the left state.
-/
namespace RelTests.WalkZoneToy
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

/-- The state with `s`'s registers, pc, trace and exit and memory `m`. -/
def withMem (s : State) (m : Word → Byte) : State := { s with mem := m }

section
variable {codeR : Code} {VR : Word → Reg → Bool} {σR : Typed.Sig} {obs : Obs} {ez : Nat}

/-- What a candidate provides (all about `f` and `f′`; nothing about `main`). -/
structure CandZ (codeR : Code) (VR : Word → Reg → Bool) (σR : Typed.Sig) (obs : Obs) (ez : Nat) :
    Prop where
  certR : certOk codeR VR Eret = true
  outsideR : ∀ q, (∀ w, (q, w) ∉ codeR.entries) → VR q = Eret
  VR_ret : ∀ q, sub Eret (VR q) = true
  VR0 : VR eB = E
  entries_in : codeR.entries.all (fun e => decide (DB.mem e.1)) = true
  teq : ∀ (TE : Typed.TokEnv) (s t : State) (a : Typed.Val × Typed.TokFp),
    Entry DB eB s → Typed.sig_f.Pre TE a.1 a.2 s → Entry DB eB t → ZoneEntry ez eB s t →
    (∃ sL sR, NoCompiler.Rel.Run segB.code DB s sL ∧ NoCompiler.Rel.Run codeR DB t sR) ∧
    (∀ sL, NoCompiler.Rel.Run segB.code DB s sL → (Typed.sig_f.spec TE).Done a s sL) ∧
    (∀ sR, NoCompiler.Rel.Run codeR DB t sR → (σR.spec TE).Done a t sR) ∧
    (∀ sL sR, NoCompiler.Rel.Run segB.code DB s sL → NoCompiler.Rel.Run codeR DB t sR →
      ObsFrom obs s sL sR t.mem)
  out10 : (10 : Reg) ∈ obs.outs

theorem CandZ.raOut (C : CandZ codeR VR σR obs ez) {tL t : State} (e1 : t.reg 1 = tL.reg 1)
    (heL : Entry DB eB tL) :
    ∀ w, ((t.reg 1 + (0 : BitVec 12).signExtend 64) &&& ~~~1, w) ∉ codeR.entries := by
  intro w hw
  rw [e1, ret_mask _ heL.retAligned] at hw
  exact heL.ret (of_decide_eq_true (List.all_eq_true.1 C.entries_in _ hw))

/-- From entry states agreeing on `E` and outside the `ez` bytes below sp. -/
theorem zentry {tL tR : State} (ag : AgreeZ E ⟨tL.reg 2 - BitVec.ofNat 64 ez, ez⟩ tL tR)
    (heL : Entry DB eB tL) :
    Agree E tR (withMem tL tR.mem) ∧ Entry DB eB (withMem tL tR.mem) ∧
      ZoneEntry ez eB tL (withMem tL tR.mem) :=
  ⟨⟨ag.pc.symm, rfl, ag.trace.symm, ag.exit.symm, fun r hr => (ag.reg r hr).symm⟩,
    ⟨heL.pc, heL.live, heL.ret, heL.retAligned, heL.sp⟩,
    ⟨heL.pc, fun _ => rfl, rfl, rfl, fun x hx => (ag.mem x hx).symm⟩⟩

/-- One call of `f` / `f′` from entry states agreeing on `E` outside the zone. -/
theorem CandZ.call (C : CandZ codeR VR σR obs ez) (TE : Typed.TokEnv) (a : Typed.Val × Typed.TokFp)
    {tL tR mL mR : State} (ag : AgreeZ E ⟨tL.reg 2 - BitVec.ofNat 64 ez, ez⟩ tL tR)
    (heL : Entry DB eB tL) (hpL : Typed.sig_f.Pre TE a.1 a.2 tL) (hz : ez ≤ obs.zone)
    (hz' : obs.zone < 2 ^ 64)
    (bL : NoCompiler.Rel.Run segB.code DB tL mL) (bR : NoCompiler.Rel.Run codeR DB tR mR) :
    mL.exit = mR.exit ∧ mL.trace = mR.trace ∧
      (mL.exit = none → AgreeZ Eret ⟨tL.reg 2 - BitVec.ofNat 64 obs.zone, obs.zone⟩ mL mR ∧
        mL.pc = tL.reg Reg.ra ∧ Preserved tL mL) := by
  obtain ⟨agT, heT, zt⟩ := zentry ag heL
  have pcR : tR.pc = eB := ag.pc ▸ heL.pc
  have agR : Agree (VR tR.pc) tR (withMem tL tR.mem) := by rw [pcR, C.VR0]; exact agT
  obtain ⟨mR', bR', agm⟩ := run_transport C.certR C.outsideR bR agR
    (C.raOut (ag.reg 1 (by decide)).symm heL)
  obtain ⟨-, doneL, doneR, hobs⟩ := C.teq TE tL _ a heL hpL heT zt
  obtain ⟨hpc, hex, htr, hregs, hmem⟩ := hobs mL mR' bL bR'
  have agm' := Agree.symm (agm.mono (sub_sound (C.VR_ret mR.pc)))
  refine ⟨hex.trans agm'.exit, htr.trans agm'.trace, fun ex => ?_⟩
  obtain ⟨_, hra, presL, _⟩ : mL.exit = none ∧ mL.pc = tL.reg Reg.ra ∧ Preserved tL mL ∧ _ := by
    rcases doneL mL bL with h | ⟨hx, _⟩
    · exact h
    · exact absurd ex hx
  obtain ⟨_, _, presR, _⟩ : mR'.exit = none ∧ _ ∧ Preserved (withMem tL tR.mem) mR' ∧ _ := by
    rcases doneR mR' bR' with h | ⟨hx, _⟩
    · exact h
    · exact absurd (hex ▸ ex) hx
  have memZ : ∀ x, ¬ (Region.mk (tL.reg 2 - BitVec.ofNat 64 obs.zone) obs.zone).mem x →
      mL.mem x = mR.mem x := fun x hx =>
    (hmem x (by simpa [Spec.stackRegion] using hx)
      (ag.mem x fun h => hx (below_widen hz hz' _ x h))).trans (congrFun agm'.mem x)
  refine ⟨⟨hpc.trans agm'.pc, memZ,
    htr.trans agm'.trace, hex.trans agm'.exit, fun r hr => ?_⟩, hra, presL⟩
  by_cases r10 : r = 10
  · subst r10; exact (hregs 10 C.out10).trans (agm'.reg 10 (by decide))
  · rcases saved_cases r hr r10 with h0 | hs
    · subst h0; simp [State.reg]
    · rw [presL r hs, ← agm'.reg r hr, presR r hs]; rfl

/-- `f′` finishes from an entry state agreeing outside the zone. -/
theorem CandZ.total (C : CandZ codeR VR σR obs ez) (TE : Typed.TokEnv) (a : Typed.Val × Typed.TokFp)
    {tL tR : State} (ag : AgreeZ E ⟨tL.reg 2 - BitVec.ofNat 64 ez, ez⟩ tL tR)
    (heL : Entry DB eB tL) (hpL : Typed.sig_f.Pre TE a.1 a.2 tL) :
    ∃ mR, NoCompiler.Rel.Run codeR DB tR mR := by
  obtain ⟨agT, heT, zt⟩ := zentry ag heL
  obtain ⟨⟨-, sR, -, bR⟩, -⟩ := C.teq TE tL _ a heL hpL heT zt
  have agL : Agree (VR (withMem tL tR.mem).pc) (withMem tL tR.mem) tR := by
    rw [show (withMem tL tR.mem).pc = eB from heL.pc, C.VR0]; exact agT.symm
  obtain ⟨mR, bR', -⟩ := run_transport C.certR C.outsideR bR agL (C.raOut rfl heT)
  exact ⟨mR, bR'⟩

/-- The walker's `box` for a candidate segment `s'` (code `codeR`) from the one-time `callPre`. -/
theorem CandZ.box (C : CandZ codeR VR σR obs ez) {s' sB : Seg} (hcode : s'.code = codeR)
    (hB : sB.code = segB.code) {T' : Tab} (hD : T'.D = DB) (he : T'.e = eB) (hi : T'.Ein = E)
    (hr : T'.Eret = Eret) (hzin : T'.Zin = ez) (hz : ez ≤ obs.zone) (hzo : obs.zone ≤ T'.Zret)
    (hz' : T'.Zret < 2 ^ 64) (TE : Typed.TokEnv) {Wc : Code} {Env : Walk.Env} {s0 : State}
    (callPre : ∀ uE, CallIn Env Wc s0 uE → uE.pc = eB → Typed.G TE uE) :
    ∀ uE t m mR, CallIn Env Wc s0 uE → uE.pc = T'.e → uE.exit = none →
      AgreeZ T'.Ein ⟨uE.reg 2 - BitVec.ofNat 64 T'.Zin, T'.Zin⟩ uE t →
      ¬ T'.D.mem (uE.reg Reg.ra) → aligned (uE.reg Reg.ra) 4 →
      NoCompiler.Rel.Run sB.code T'.D uE m → NoCompiler.Rel.Run s'.code T'.D t mR →
      m.exit = mR.exit ∧ m.trace = mR.trace ∧
        (m.exit = none → AgreeZ T'.Eret ⟨uE.reg 2 - BitVec.ofNat 64 T'.Zret, T'.Zret⟩ m mR ∧
          m.pc = uE.reg Reg.ra ∧ Preserved uE m) := by
  rw [hD, he, hi, hr, hB, hcode, hzin]
  intro uE t m mR cE pE xE agE raD raA bL bR
  obtain ⟨sp, a, hp⟩ := callPre uE cE pE
  obtain ⟨ex, tr, ret⟩ :=
    C.call TE a agE ⟨pE, xE, raD, raA, sp⟩ hp hz (by omega) bL bR
  refine ⟨ex, tr, fun hx => ?_⟩
  obtain ⟨ag, pc, pres⟩ := ret hx
  exact ⟨ag.widen (below_widen hzo hz' _), pc, pres⟩

theorem CandZ.boxT (C : CandZ codeR VR σR obs ez) {s' sB : Seg} (hcode : s'.code = codeR)
    {T' : Tab} (hD : T'.D = DB) (he : T'.e = eB) (hi : T'.Ein = E) (hzin : T'.Zin = ez)
    (TE : Typed.TokEnv) {Wc : Code} {Env : Walk.Env} {s0 : State}
    (callPre : ∀ uE, CallIn Env Wc s0 uE → uE.pc = eB → Typed.G TE uE) :
    ∀ uE t m, CallIn Env Wc s0 uE → uE.pc = T'.e → uE.exit = none →
      AgreeZ T'.Ein ⟨uE.reg 2 - BitVec.ofNat 64 T'.Zin, T'.Zin⟩ uE t →
      ¬ T'.D.mem (uE.reg Reg.ra) → aligned (uE.reg Reg.ra) 4 →
      NoCompiler.Rel.Run sB.code T'.D uE m → ∃ mR, NoCompiler.Rel.Run s'.code T'.D t mR := by
  rw [hD, he, hi, hcode, hzin]
  intro uE t m cE pE xE agE raD raA _
  obtain ⟨sp, a, hp⟩ := callPre uE cE pE
  exact C.total TE a agE ⟨pE, xE, raD, raA, sp⟩ hp

end

end RelTests.WalkZoneToy
