import NoCompiler.ISA.RV64.Typed.Checker.Soundness.Frame.Geometry
open NoCompiler.ISA.RV64

open NoCompiler.Logic

/-
Frames (Lemma 7): the epilogue `addi sp, sp, F`.
-/
namespace NoCompiler.ISA.RV64.Typed
open NoCompiler.Typed NoCompiler.ISA.RV64.Typed

variable {f : Fn} {T : TokEnv} {P : Perm} {s0 : State} {ι0 : Val}

set_option maxHeartbeats 2000000 in
/-- Lemma 7 (b): the epilogue's (first) step, to depth `d` (`0`, or the split's `pre`). -/
theorem Fn.framePop_sound (hst : f.StructSpec) {S : STy} {s : State} {ι : Val} {Ft : TokFp}
    (hI : Inv f T P s0 ι0 S s ι Ft) {Fr : Frame} (hfr : f.frame = some Fr) (hd : S.depth = Fr.size)
    {d : Nat} (hdk : d = 0 ∨ (Fr.pre ≠ 0 ∧ d = Fr.pre))
    (hF0 : Fr.size ≠ 0) {e : IExpr} (he : S.reg 2 = some e) {imm : BitVec 12}
    (himm : imm.toInt = ((Fr.size - d : Nat) : Int)) {cs : List HCap}
    (hcs : Fn.framePopCaps S Fr e = some cs) :
    ∃ s', exec (.iop .addi 2 2 imm) s = some s' ∧
      Inv f T P s0 ι0 (Fn.framePop S Fr e cs d) s' ι Ft ∧ s'.pc = s.pc + 4 := by
  have hg := f.frame_geom hst.frameDecl hfr
  have hdlt : d < Fr.size := by have := hg.pre; omega
  have hsp := hI.sp
  rw [hd] at hsp
  have hK := hI.stackLe
  have hle := hg.sizeLe
  have hspl := (s0.reg Reg.sp).isLt
  have hre := STy.reg_hasInt hI.regs he
  rw [show (2 : Reg) = Reg.sp from rfl, hsp] at hre
  have hB := below_sp_toNat (s0.reg Reg.sp) Fr.size 0 (by omega) (by omega)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at hB
  -- the new sp: back at the entry value
  have hse := hasInt_signExtend (by omega) ι imm
  rw [himm] at hse
  have hD : (s0.reg Reg.sp - BitVec.ofNat 64 d).toNat = (s0.reg Reg.sp).toNat - d := by
    have := below_sp_toNat (s0.reg Reg.sp) d 0 (by omega) (by omega)
    simpa using this
  have hnew : s0.reg Reg.sp - BitVec.ofNat 64 Fr.size + imm.signExtend 64 =
      s0.reg Reg.sp - BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq
    unfold HasInt at hse; simp only [IExpr.eval_lit] at hse
    rw [BitVec.toNat_add, hB, hD]
    have := (imm.signExtend 64).isLt
    omega
  simp only [exec, evalI, Option.some.injEq, exists_eq_left']
  refine ⟨?_, by simp⟩
  rw [show (2 : Reg) = Reg.sp from rfl, hsp, hnew]
  -- the popped capabilities cover the frame's ranges exactly
  obtain ⟨hlen, hget⟩ := mapM_some hcs
  have hpop : ∀ x, f.inFrame s0 Fr.size x → ∃ c ∈ cs, c ∈ S.caps ∧ c.cap.exclusive = true ∧
      c.cap.fp ι Ft x := by
    intro x hx
    obtain ⟨hx0, r, hr, h1, h2⟩ := (inFrame_iff hfr hF0 s0 (by omega) hg.addr x).1 hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have hjc : j < cs.length := by omega
    have hf := hget j hj hjc
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨_, hgd⟩, hk⟩ := hp
    split at hk
    · rename_i b hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      obtain ⟨⟨hrw, hbase⟩, hlenl⟩ := hk
      have hbase := hI.ent hbase
      have hlenl := hI.ent hlenl
      simp only [Constr.holds, Constr.eval, decide_eq_true_eq, IExpr.eval_add, IExpr.eval_lit] at hbase hlenl
      have hv := hI.valid _ hm (by simp [Constr.holds, hgd, Constr.eval])
      rw [hb] at hv
      obtain ⟨v0, v1, v2, -⟩ := hv
      unfold HasInt at hre; rw [hB] at hre
      have ho := hg.addr _ hr
      have hl := Fr.addr[j].2
      refine ⟨cs[j], List.getElem_mem hjc, hm, by simp [Cap.exclusive, hb, hrw], ?_⟩
      unfold Cap.fp Cap.regions
      rw [if_pos (by simp [hgd, Constr.eval]), hb]
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      rw [region_mem_iff v0 v1 v2]
      simp only [List.get_eq_getElem] at *
      omega
    · simp at hk
  have hsub : ∀ c ∈ (Fn.framePop S Fr e cs d).caps, c ∈ S.caps ∧ ∀ d ∈ cs, c.id ≠ d.id := by
    intro c hc
    simp only [Fn.framePop, List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hc
    exact ⟨hc.1, fun d hd e' => hc.2 d hd e'.symm⟩
  refine ⟨by simpa [Fn.framePop] using hI.facts, ?_, hI.prot, ?_, ?_, ?_, ?_, ?_, ?_,
    by simpa using hI.live, ?_, ?_, hI.stackW, hI.spAl, hI.stackLe⟩
  · dsimp only [Fn.framePop]
    refine Typed.RegsHold.set hI.regs
      (fun x hx => by rw [NoCompiler.ISA.RV64.State.setPc_reg, NoCompiler.ISA.RV64.State.reg_setReg_other _ _ _ _ hx]) ?_
    simp only [NoCompiler.ISA.RV64.State.setPc_reg]
    · rw [show (2 : Reg) = Reg.sp from rfl, NoCompiler.ISA.RV64.State.reg_setReg_same _ _ _ (by decide)]
      unfold HasInt at hre; unfold Logic.HasIntW
      rw [hB] at hre
      simp only [IExpr.eval_add, IExpr.eval_lit]
      rw [hD]
      omega
  · intro c hc; simpa using hI.valid c (hsub c hc).1
  · exact hI.sep.refine (Typed.Refines.sub (T := T) fun c hc => (hsub c hc).1).fp
  · intro c hc x hx hm
    exfalso
    have := hI.stack c (hsub c hc).1 x hx hm
    rw [hd] at this
    obtain ⟨d, hdc, hdS, hdex, hdfp⟩ := hpop x this
    exact hI.sep d hdS c (hsub c hc).1 ((hsub c hc).2 d hdc).symm hdex x hdfp hx
  · exact hI.perm.refine (Typed.Refines.sub (T := T) fun c hc => (hsub c hc).1).fp
  · simp only [Fn.framePop]
    exact (List.Sublist.map _ List.filter_sublist).nodup hI.ids
  · simp only [NoCompiler.ISA.RV64.State.setPc_reg, Fn.framePop]
    rw [NoCompiler.ISA.RV64.State.reg_setReg_same _ _ _ (by decide)]
  · rcases hdk with h0 | ⟨hp0, hp⟩
    · exact .inl (by simp [Fn.framePop, h0])
    · exact .inr (.inr ⟨Fr, hfr, by simp [Fn.framePop, hp], by omega, hF0⟩)
  · -- the slots `size - d` up or more: the same bytes from the new `sp`
    intro p hp
    simp only [Fn.framePop] at hp ⊢
    split at hp
    · simp at hp
    · rename_i hdz
      obtain ⟨q, hq, hqp⟩ := List.mem_filterMap.1 hp
      split at hqp
      · rename_i hqle
        simp only [Option.some.injEq] at hqp; subst hqp
        obtain ⟨⟨Fr', hFr', hok⟩, -, h2⟩ := hI.slots q hq
        rw [hfr] at hFr'; cases hFr'
        rw [hd] at hok h2
        obtain ⟨-, -, -, hj, hj8⟩ := Frame.slotOk_spec hg hok
        simp only [Nat.sub_self, Nat.add_zero] at hj hj8
        have hk : q.1 - (Fr.size - d) + (Fr.size - d) = q.1 := by omega
        obtain ⟨-, hb⟩ := slot_bytes (f := f) s0 hg hF0 hI.spAl hI.stackLe hfr hj
        have hfa := slot_addr_full (s0.reg Reg.sp) (k := q.1 - (Fr.size - d)) (Nat.le_of_lt hdlt)
          (by have := hg.sizeLe; have := hI.stackLe; omega) (by omega)
        rw [hk] at hfa
        refine ⟨⟨Fr, hfr, ?_⟩, fun i hi => ?_, ?_⟩
        · rcases hdk with h0 | ⟨hp0, hp⟩
          · exact absurd h0 hdz
          · subst hp
            simp [Frame.slotOk, hF0, hp0, hk, hj]
        · rw [hfa]
          refine ⟨(hb i hi).1, fun h' => ?_⟩
          have := (f.inFrame_full hfr h').1
          omega
        · simp only [NoCompiler.ISA.RV64.State.setPc_mem]
          rw [hfa]; exact h2
      · simp at hqp

/-- The split frame's first prologue step or last epilogue step: between depths `a` and `b`
    (`0` and `pre`), with no capability in the frame and no slot kept. -/
theorem Fn.frameMid_core (hst : f.StructSpec) {S : STy} {s : State} {ι : Val} {Ft : TokFp}
    (hI : Inv f T P s0 ι0 S s ι Ft) {Fr : Frame} (hfr : f.frame = some Fr) (hp0 : Fr.pre ≠ 0)
    (hF0 : Fr.size ≠ 0) {a b : Nat} (ha : S.depth = a) (hab : (a = 0 ∧ b = Fr.pre) ∨ (a = Fr.pre ∧ b = 0))
    {e : IExpr} (he : S.reg 2 = some e) {imm : BitVec 12} (himm : imm.toInt = (a : Int) - b) :
    ∃ s', exec (.iop .addi 2 2 imm) s = some s' ∧
      Inv f T P s0 ι0 { S with regs := Typed.setBinding S.regs 2 (e.add (.lit ((a : Int) - b))),
                                depth := b, slots := [] } s' ι Ft ∧ s'.pc = s.pc + 4 := by
  have hg := f.frame_geom hst.frameDecl hfr
  have hplt : Fr.pre < Fr.size := by have := hg.pre; omega
  have hsp := hI.sp
  rw [ha] at hsp
  have hK := hI.stackLe
  have hle := hg.sizeLe
  have hspl := (s0.reg Reg.sp).isLt
  have hre := STy.reg_hasInt hI.regs he
  rw [show (2 : Reg) = Reg.sp from rfl, hsp] at hre
  have hA : (s0.reg Reg.sp - BitVec.ofNat 64 a).toNat = (s0.reg Reg.sp).toNat - a := by
    have := below_sp_toNat (s0.reg Reg.sp) a 0 (by omega) (by omega)
    simpa using this
  have hB : (s0.reg Reg.sp - BitVec.ofNat 64 b).toNat = (s0.reg Reg.sp).toNat - b := by
    have := below_sp_toNat (s0.reg Reg.sp) b 0 (by omega) (by omega)
    simpa using this
  have hse := hasInt_signExtend (by omega) ι imm
  rw [himm] at hse
  have hnew : s0.reg Reg.sp - BitVec.ofNat 64 a + imm.signExtend 64 =
      s0.reg Reg.sp - BitVec.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq
    unfold HasInt at hse; simp only [IExpr.eval_lit] at hse
    rw [BitVec.toNat_add, hA, hB]
    have := (imm.signExtend 64).isLt
    omega
  simp only [exec, evalI, Option.some.injEq, exists_eq_left']
  refine ⟨?_, by simp⟩
  rw [show (2 : Reg) = Reg.sp from rfl, hsp, hnew]
  refine ⟨by simpa using hI.facts, ?_, hI.prot, fun c hc => by simpa using hI.valid c hc, hI.sep,
    ?_, hI.perm, hI.ids, ?_, by simpa using hI.live, ?_, by simp, hI.stackW, hI.spAl, hI.stackLe⟩
  · refine Typed.RegsHold.set hI.regs
      (fun x hx => by rw [NoCompiler.ISA.RV64.State.setPc_reg, NoCompiler.ISA.RV64.State.reg_setReg_other _ _ _ _ hx]) ?_
    simp only [NoCompiler.ISA.RV64.State.setPc_reg]
    · rw [NoCompiler.ISA.RV64.State.reg_setReg_same _ _ _ (by decide)]
      unfold HasInt at hre; unfold Logic.HasIntW
      rw [hA] at hre
      simp only [IExpr.eval_add, IExpr.eval_lit]
      rw [hB]
      omega
  · intro c hc x hx hm
    have := (f.inFrame_full hfr (hI.stack c hc x hx hm)).1
    omega
  · simp only [NoCompiler.ISA.RV64.State.setPc_reg]
    rw [NoCompiler.ISA.RV64.State.reg_setReg_same _ _ _ (by decide)]
  · rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inr (.inr ⟨Fr, hfr, rfl, hp0, hF0⟩)
    · exact .inl rfl

end NoCompiler.ISA.RV64.Typed
