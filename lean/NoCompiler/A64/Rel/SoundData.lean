import NoCompiler.A64.Rel.SoundOps

/-!
Data-processing instructions: the symbolic step's result against upstream's evaluator.
Each class is one lemma: the state after the instruction is represented by the symbolic state
(the register written, the flags, the pc advanced).
-/
namespace NoCompiler.A64.Rel
open NoCompiler.Rel Arm64

/-! ## Add and subtract -/

/-- What upstream's add/subtract does with its operands `x`, `y`. -/
def asState (w : Width) (op : AddSubOp) (rd : Arm64.Reg) (x y : Word) (s : Arm64.State) : Arm64.State :=
  let r := evalAddSub w op x y none
  (match r.2 with
   | some ps => (s.writeReg w rd r.1).setPState ps
   | none => s.writeReg w rd r.1).advancePC

theorem exec_addSubImm (w : Width) (op : AddSubOp) (rd rn : Arm64.Reg) (imm : BitVec 12)
    (sh : Bool) (s : Arm64.State) :
    exec (.addSubImm w op rd rn imm sh) s =
      asState w op rd (s.readReg w rn) (if sh then (imm.zeroExtend 64) <<< 12 else imm.zeroExtend 64) s := by
  simp only [A64.exec, execInstWithSvc, execAddSubImm, asState]; rfl

theorem exec_addSubShift (w : Width) (op : AddSubOp) (rd rn rm : Arm64.Reg) (st : ShiftType)
    (amt : Nat) (s : Arm64.State) :
    exec (.addSubShift w op rd rn rm st amt) s =
      asState w op rd (s.readReg w rn) (shiftVal w (s.readReg w rm) st amt) s := by
  simp only [A64.exec, execInstWithSvc, execAddSubShift, asState]; rfl

theorem exec_addSubExt (w : Width) (op : AddSubOp) (rd rn rm : Arm64.Reg) (ext : ExtendType)
    (amt : Nat) (s : Arm64.State) :
    exec (.addSubExt w op rd rn rm ext amt) s =
      asState w op rd (s.readReg w rn) (extendVal w (s.readReg64 rm) ext amt) s := by
  simp only [A64.exec, execInstWithSvc, execAddSubExt, asState]; rfl

theorem evalAddSub_fst (ρ : Env) (w : Width) (op : AddSubOp) {a b : Tm} {x y : Word}
    (ha : WEq w (a.W ρ) x) (hb : WEq w (b.W ρ) y) :
    WEq w ((addSubT op a b).W ρ) (evalAddSub w op x y none).1 := by
  have hadd : (addSubT .ADD a b).W ρ = a.W ρ + b.W ρ := by simp [addSubT, nf_W, evalR]
  have hsub : (addSubT .SUB a b).W ρ = a.W ρ - b.W ρ := by simp [addSubT, nf_W, evalR]
  have e : (addSubT op a b).W ρ =
      (match op with | .ADD | .ADDS => a.W ρ + b.W ρ | .SUB | .SUBS => a.W ρ - b.W ρ) := by
    cases op
    · exact hadd
    · exact hadd
    · exact hsub
    · exact hsub
  rw [e]
  cases w
  · simp only [WEq] at ha hb ⊢
    cases op <;>
      simp only [evalAddSub, awc32_add, awc32_sub, BitVec.truncate_eq_setWidth, setWidth32_zext,
        setWidth32_add, setWidth32_sub, ha, hb, Bool.false_eq_true, ite_false, ite_true]
  · simp only [WEq] at ha hb ⊢
    subst ha hb
    cases op <;> simp only [evalAddSub, awc64_add, awc64_sub, Bool.false_eq_true, ite_false, ite_true]

theorem rep_asState {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) {p : Word}
    (hp : s.pc = p) (w : Width) (op : AddSubOp) (rd : Arm64.Reg) {a b : Tm} {x y : Word}
    (ha : WEq w (a.W ρ) x) (hb : WEq w (b.W ρ) y) :
    Rep ρ { addSubRes σ w op rd a b with pc := some (p + 4) } (asState w op rd x y s) := by
  have h1 := rep_wrW h w rd (evalAddSub_fst ρ w op ha hb)
  have hp1 : (s.writeReg w rd (evalAddSub w op x y none).1).pc = p := by
    rw [← hp]; cases rd <;> rfl
  unfold asState addSubRes
  cases op
  · have e : (evalAddSub w .ADD x y none).2 = none := by cases w <;> rfl
    simp only [e]
    exact rep_advance h1 hp1
  · obtain ⟨ps, hps, hr⟩ := rep_addFlags h1 w ha hb
    simp only [hps]
    exact rep_advance hr hp1
  · have e : (evalAddSub w .SUB x y none).2 = none := by cases w <;> rfl
    simp only [e]
    exact rep_advance h1 hp1
  · obtain ⟨ps, hps, hr⟩ := rep_subFlags h1 w ha hb
    simp only [hps]
    exact rep_advance hr hp1

/-! ## Logical operations -/

def lgState (w : Width) (op : LogicalOp) (rd : Arm64.Reg) (x y : Word) (s : Arm64.State) : Arm64.State :=
  let r := evalLogical w op x y s.pstate
  (match r.2 with
   | some ps => (s.writeReg w rd r.1).setPState ps
   | none => s.writeReg w rd r.1).advancePC

theorem exec_logicalImm (w : Width) (op : LogicalOp) (rd rn : Arm64.Reg) (mask : Word)
    (s : Arm64.State) :
    exec (.logicalImm w op rd rn mask) s = lgState w op rd (s.readReg w rn) mask s := by
  simp only [A64.exec, execInstWithSvc, execLogicalImm, lgState]; rfl

theorem exec_logicalShift (w : Width) (op : LogicalOp) (rd rn rm : Arm64.Reg) (st : ShiftType)
    (amt : Nat) (s : Arm64.State) :
    exec (.logicalShift w op rd rn rm st amt) s =
      lgState w op rd (s.readReg w rn) (shiftVal w (s.readReg w rm) st amt) s := by
  simp only [A64.exec, execInstWithSvc, execLogicalShift, lgState]; rfl

/-- The 64-bit result of a logical operation, before its width. -/
def lraw (op : LogicalOp) (x y : Word) : Word :=
  match op with
  | .AND | .ANDS => x &&& y
  | .BIC | .BICS => x &&& ~~~y
  | .ORR => x ||| y
  | .ORN => x ||| ~~~y
  | .EOR => x ^^^ y
  | .EON => x ^^^ ~~~y

theorem evalLogical_fst (w : Width) (op : LogicalOp) (x y : Word) (ps : PState) :
    (evalLogical w op x y ps).1 =
      match w with | .W32 => ((lraw op x y).truncate 32).zeroExtend 64 | .W64 => lraw op x y := by
  cases w <;> cases op <;> rfl

/-- The flags of `ands`/`bics` on the result `raw`. -/
def lflags (w : Width) (raw : Word) : PState :=
  match w with
  | .W32 => { n := (raw.truncate 32).msb, z := raw.truncate 32 == 0#32, c := false, v := false }
  | .W64 => { n := raw.msb, z := raw == 0#64, c := false, v := false }

theorem evalLogical_snd (w : Width) (op : LogicalOp) (x y : Word) (ps : PState) :
    (evalLogical w op x y ps).2 =
      match op with
      | .ANDS | .BICS => some (lflags w (lraw op x y))
      | _ => none := by
  cases w <;> cases op <;> rfl

theorem xor_m1 (b : Word) : b ^^^ (-1) = ~~~b := by
  rw [minus_one, BitVec.xor_allOnes]

theorem logicT_weq (ρ : Env) (w : Width) (op : LogicalOp) {a b : Tm} {x y : Word}
    (ha : WEq w (a.W ρ) x) (hb : WEq w (b.W ρ) y) :
    WEq w ((logicT op a b).W ρ) (lraw op x y) := by
  cases op <;> simp only [logicT, lraw, nf_W, Tm.W_rop, evalR, Tm.W_lit, xor_m1]
  · exact weq_and ha hb
  · exact weq_and ha (weq_not hb)
  · exact weq_or ha hb
  · exact weq_or ha (weq_not hb)
  · exact weq_xor ha hb
  · exact weq_xor ha (weq_not hb)
  · exact weq_and ha hb
  · exact weq_and ha (weq_not hb)

theorem msb_setWidth32 (x : Word) : (x.setWidth 32).msb = ((x.setWidth 32).signExtend 64).msb := by
  rw [BitVec.msb_signExtend]; simp

theorem rep_logicFlags {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) (w : Width)
    {r : Tm} {raw : Word} (hr : WEq w (r.W ρ) raw) :
    Rep ρ (logicFlags σ w r) (s.setPState (lflags w raw)) := by
  cases w
  · simp only [WEq] at hr
    have hs : (sx32T r).W ρ = (raw.setWidth 32).signExtend 64 := by rw [sx32T_W, hr]
    have hz : (zx32T r).W ρ = (raw.setWidth 32).setWidth 64 := by rw [zx32T_W, hr]
    simp only [logicFlags]
    apply rep_setFl h <;> intro _ <;>
      simp only [B_nfBr, B_nfNot, B_andB, evalBr, Tm.W_lit, hs, hz, slt_zero32, Tm.B_blit,
        lflags, BitVec.truncate_eq_setWidth]
    · rw [show (0 : Word) = (0#32).setWidth 64 from rfl, zext32_beq]
    · simp
    · simp
    · rw [show (0 : Word) = (0#32).setWidth 64 from rfl, zext32_beq]
      cases (raw.setWidth 32).msb <;> simp
  · simp only [WEq] at hr
    subst hr
    simp only [logicFlags]
    apply rep_setFl h <;> intro _ <;>
      simp only [B_nfBr, B_nfNot, B_andB, evalBr, Tm.W_lit, slt_zero, Tm.B_blit, lflags]
    · rfl
    · simp
    · simp
    · cases (r.W ρ).msb <;> simp

theorem rep_lgState {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) {p : Word}
    (hp : s.pc = p) (w : Width) (op : LogicalOp) (rd : Arm64.Reg) {a b : Tm} {x y : Word}
    (ha : WEq w (a.W ρ) x) (hb : WEq w (b.W ρ) y) :
    Rep ρ { logicRes σ w op rd a b with pc := some (p + 4) } (lgState w op rd x y s) := by
  have hl := logicT_weq ρ w op ha hb
  have hv : WEq w ((logicT op a b).W ρ) (evalLogical w op x y s.pstate).1 := by
    rw [evalLogical_fst]
    cases w
    · exact weq_trans hl weq_zext
    · exact hl
  have h1 := rep_wrW h w rd hv
  have hp1 : (s.writeReg w rd (evalLogical w op x y s.pstate).1).pc = p := by
    rw [← hp]; cases rd <;> rfl
  unfold lgState logicRes
  simp only [evalLogical_snd]
  cases op <;> simp only
  all_goals first
    | exact rep_advance h1 hp1
    | exact rep_advance (rep_logicFlags h1 w hl) hp1

/-! ## Conditions on the flags -/

theorem flagT_sound {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) {j : Nat} (hj : j < 7)
    {t : Tm} (ht : flagT σ (32 + j) = some t) : t.B ρ = flagOf s.pstate j := by
  unfold flagT at ht
  simp only at ht
  split at ht
  · cases ht
    exact h.2.2.2.1 j hj (by assumption)
  · cases ht

theorem condT_sound {ρ : Env} {σ : Side} {s : Arm64.State} (h : Rep ρ σ s) {cond : CondCode}
    {c : Tm} (hc : condT σ cond = some c) : c.B ρ = ConditionHolds cond s.pstate := by
  have f := fun j (hj : j < 7) {t : Tm} (ht : flagT σ (32 + j) = some t) => flagT_sound h hj ht
  cases cond <;> simp only [condT, Option.map_eq_some_iff] at hc
  all_goals first
    | (obtain ⟨t, ht, rfl⟩ := hc
       simp only [B_nfNot, ConditionHolds]
       first
       | rw [f 1 (by decide) ht]; rfl
       | rw [f 2 (by decide) ht]; rfl
       | rw [f 0 (by decide) ht]; rfl
       | rw [f 3 (by decide) ht]; rfl
       | rw [f 5 (by decide) ht]; rfl
       | (rw [f 4 (by decide) ht]; simp only [flagOf]; cases s.pstate.n <;> cases s.pstate.v <;> rfl)
       | rw [f 6 (by decide) ht]; rfl)
    | (cases hc; rfl)
    | (simp only [ConditionHolds]
       first
       | rw [f 1 (by decide) hc]; rfl
       | rw [f 2 (by decide) hc]; rfl
       | rw [f 0 (by decide) hc]; rfl
       | rw [f 3 (by decide) hc]; rfl
       | rw [f 5 (by decide) hc]; rfl
       | rw [f 4 (by decide) hc]; rfl
       | rw [f 6 (by decide) hc]; rfl)

end NoCompiler.A64.Rel
