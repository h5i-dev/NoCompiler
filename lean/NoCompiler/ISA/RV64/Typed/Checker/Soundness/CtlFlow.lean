import NoCompiler.ISA.RV64.Typed.Checker.Soundness.Branch
import NoCompiler.ISA.RV64.Typed.Checker.Soundness.MemLoad
import NoCompiler.ISA.RV64.Typed.Checker.Soundness.Frame.Push
import NoCompiler.ISA.RV64.Typed.Checker.Soundness.Frame.Pop
import NoCompiler.ISA.RV64.Typed.Checker.Soundness.Frame.Slot
import NoCompiler.ISA.RV64.Typed.Checker.Soundness.Edge
import NoCompiler.ISA.RV64.Typed.Checker.Soundness.Runner
open NoCompiler.ISA.RV64

open NoCompiler.Logic

/-!
Soundness of the control transfers checked through the shared lowering
(`NoCompiler/Typed/CtlFlow.lean`): the abstract domain's transfers (`CtlFlow.sound`), then one
step of the checker (`Fn.ctl_step`), whose execution, permissions and successor come from
`NoCompiler.Machine.Transfer.checkInstruction_sound` and the RV64 lowering's correspondence.
-/
namespace NoCompiler.ISA.RV64.Typed.CtlFlow
open NoCompiler.Typed NoCompiler.ISA.RV64.Typed

open NoCompiler.Machine

variable {f : Fn} {T : TokEnv} {P : Perm} {s0 : State} {ι0 : Val} {F : TokFp}

theorem brOf_eval {c : CExp 64 LReg} {op : BrOp} {a b : Reg} (h : brOf c = some (op, a, b))
    (s : State) : c.eval (NoCompiler.ISA.RV64.Lowering.view s) = evalBr op (s.reg a) (s.reg b) := by
  unfold brOf at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;>
    first
    | exact NoCompiler.ISA.RV64.Lowering.brCond_eval .beq s _ _ | exact NoCompiler.ISA.RV64.Lowering.brCond_eval .bne s _ _
    | exact NoCompiler.ISA.RV64.Lowering.brCond_eval .blt s _ _ | exact NoCompiler.ISA.RV64.Lowering.brCond_eval .bge s _ _
    | exact NoCompiler.ISA.RV64.Lowering.brCond_eval .bltu s _ _ | exact NoCompiler.ISA.RV64.Lowering.brCond_eval .bgeu s _ _

/-- The abstract state `q` describes the micro-operation state `m`: `m` is an RV64 state at
    `q.pc` of type `q.S`, under a valuation agreeing with `ι` below `f.fresh`. -/
def Holds0 (f : Fn) (T : TokEnv) (P : Perm) (s0 : State) (ι0 : Val) (F : TokFp) (ι : Val)
    (q : Q) (m : MState 64 LReg NoCompiler.ISA.RV64.Lowering.Aux) : Prop :=
  ∃ s ι', m = NoCompiler.ISA.RV64.Lowering.view s ∧ s.pc = q.pc ∧ Inv f T P s0 ι0 q.S s ι' F ∧
    ∀ y, y < f.fresh → ι' y = ι y

/-- As `Holds0`, with any value in the lowering's temporary (inside a lowered run). -/
def Holds (f : Fn) (T : TokEnv) (P : Perm) (s0 : State) (ι0 : Val) (F : TokFp) (ι : Val)
    (q : Q) (m : MState 64 LReg NoCompiler.ISA.RV64.Lowering.Aux) : Prop :=
  ∃ m0 v, Holds0 f T P s0 ι0 F ι q m0 ∧ m = m0.setReg none v

/-! ### The lowering's temporary -/

/-- What the domain runs without the temporary does not touch it. -/
theorem touches_tmp {op : NoCompiler.ISA.RV64.Lowering.Op} (h : readsTmp op = false) (hw1 : ∀ e, op ≠ .setReg none e)
    (hw2 : ∀ acc a, op ≠ .load none acc a) : op.touches none = false := by
  cases op with
  | setReg d e => cases d with
    | none => exact absurd rfl (hw1 e)
    | some _ => simpa [MOp.touches, readsTmp, vTmp] using h
  | load d acc a => cases d with
    | none => exact absurd rfl (hw2 acc a)
    | some _ => simpa [MOp.touches, readsTmp, vTmp] using h
  | _ => simpa [MOp.touches, readsTmp, vTmp, cTmp] using h

/-- A micro-operation that neither reads nor writes the temporary runs the same whatever it
    holds (`MOp.step_setReg_frame`). -/
theorem step_tmp {op : NoCompiler.ISA.RV64.Lowering.Op} (h : readsTmp op = false) (hw1 : ∀ e, op ≠ .setReg none e)
    (hw2 : ∀ acc a, op ≠ .load none acc a) {m m' : MState 64 LReg NoCompiler.ISA.RV64.Lowering.Aux} {es : List (Ev 64)}
    (hs : MOp.step NoCompiler.ISA.RV64.Lowering.sem m op = (.ok m', es)) (v : Word) :
    MOp.step NoCompiler.ISA.RV64.Lowering.sem (m.setReg none v) op = (.ok (m'.setReg none v), es) :=
  MOp.step_setReg_frame (touches_tmp h hw1 hw2) hs v

theorem brOf_tmp {c : CExp 64 LReg} {t : BrOp × Reg × Reg} (h : brOf c = some t)
    (m : MState 64 LReg NoCompiler.ISA.RV64.Lowering.Aux) (v : Word) : c.eval (m.setReg none v) = c.eval m := by
  unfold brOf at h
  split at h <;> (try cases h) <;> simp [CExp.eval, VExp.eval, MState.setReg]

theorem affine_maxVar {q : Q} {e : VExp 64 LReg} {ie : IExpr} (h : affine q e = some ie) :
    ie.maxVar ≤ q.S.maxVar := by
  unfold affine at h
  induction e generalizing ie with
  | lit x => simp only [Typed.Affine.eval, Option.some.injEq] at h; subst h; simp [IExpr.maxVar, IExpr.lit]
  | reg r =>
    cases r with
    | none => simp [Typed.Affine.eval, regIE] at h
    | some r => exact STy.reg_maxVar h
  | pc => simp only [Typed.Affine.eval, Option.some.injEq] at h; subst h; simp [IExpr.maxVar, IExpr.lit]
  | bin op a b ia ib =>
    cases op
    case add =>
      cases ha : Typed.Affine.eval (fun x => .lit x.toInt) (regIE q.S) (.lit q.pc.toNat) a <;>
      cases hb : Typed.Affine.eval (fun x => .lit x.toInt) (regIE q.S) (.lit q.pc.toNat) b <;>
        simp [Typed.Affine.eval, ha, hb] at h
      subst h; exact (IExpr.maxVar_bin (ia ha) (ib hb)).1
    case sub =>
      cases ha : Typed.Affine.eval (fun x => .lit x.toInt) (regIE q.S) (.lit q.pc.toNat) a <;>
      cases hb : Typed.Affine.eval (fun x => .lit x.toInt) (regIE q.S) (.lit q.pc.toNat) b <;>
        simp [Typed.Affine.eval, ha, hb] at h
      subst h; exact (IExpr.maxVar_bin (ia ha) (ib hb)).2
    case shl =>
      cases b <;> simp [Typed.Affine.eval] at h
      case lit sh =>
        cases ha : Typed.Affine.eval (fun x => .lit x.toInt) (regIE q.S) (.lit q.pc.toNat) a <;>
          simp [ha] at h
        subst h; rw [IExpr.maxVar_smul']; exact ia ha
    all_goals simp [Typed.Affine.eval] at h
  | not a ia =>
    cases ha : Typed.Affine.eval (fun x => .lit x.toInt) (regIE q.S) (.lit q.pc.toNat) a <;>
      simp [Typed.Affine.eval, ha] at h
    subst h
    exact (IExpr.maxVar_bin (by simp [IExpr.maxVar, IExpr.lit]) (ia ha)).2
  | _ => simp [Typed.Affine.eval] at h

theorem affine_sound {q : Q} {s : State} {ι : Val} {S : STy} (hS : q.S = S)
    (hr : ∀ p ∈ S.regs, HasInt ι (s.reg p.1) p.2) (hpc : s.pc = q.pc)
    {e : VExp 64 LReg} {ie : IExpr} (h : affine q e = some ie) :
    HasInt ι (e.eval (NoCompiler.ISA.RV64.Lowering.view s)) ie := by
  subst hS
  exact Typed.Affine.eval_sound (fun x => Typed.Affine.signedLiteral_sound x)
    (fun r x hrx => by
      cases r with
      | none => cases hrx
      | some r => exact STy.reg_hasInt hr hrx)
    (by show ((s.pc.toNat : Int)) % 2 ^ 64 = (IExpr.lit (q.pc.toNat : Int)).eval ι % 2 ^ 64
        simp [IExpr.eval_lit, hpc]) h

theorem setPc_self_setReg (s : State) (rd : Reg) (v : Word) :
    (s.setReg rd v).setPc s.pc = s.setReg rd v := by
  rw [← NoCompiler.ISA.RV64.Lowering.State.setReg_pc s rd v]; rfl

/-- The instruction `instrOf` names performs the opaque write. -/
theorem instrOf_exec {x : NoCompiler.ISA.RV64.Lowering.Opaque} {rd : Reg} {srcs : List LReg} {i : Instr}
    (h : instrOf x rd srcs = some i) (s : State) :
    writesReg i = some rd ∧
      exec i s = some ((s.setReg rd (x.eval (srcs.map (NoCompiler.ISA.RV64.Lowering.view s).reg))).setPc (s.pc + 4)) := by
  match srcs, x, h with
  | [some a, some b], .r op, h => cases h; exact ⟨rfl, by simp [exec, NoCompiler.ISA.RV64.Lowering.Opaque.eval, NoCompiler.ISA.RV64.Lowering.view_reg]⟩
  | [some a, some b], .rw op, h => cases h; exact ⟨rfl, by simp [exec, NoCompiler.ISA.RV64.Lowering.Opaque.eval, NoCompiler.ISA.RV64.Lowering.view_reg]⟩
  | [some a], .u op, h => cases h; exact ⟨rfl, by simp [exec, NoCompiler.ISA.RV64.Lowering.Opaque.eval, NoCompiler.ISA.RV64.Lowering.view_reg]⟩
  | [some a], .i op imm, h =>
    simp only [instrOf] at h
    split at h
    · rename_i hi; cases h; refine ⟨rfl, ?_⟩; simp [exec, hi, NoCompiler.ISA.RV64.Lowering.Opaque.eval, NoCompiler.ISA.RV64.Lowering.view_reg]
    · cases h
  | [some a], .addiw imm, h =>
    simp only [instrOf] at h
    split at h
    · rename_i hi; cases h; refine ⟨rfl, ?_⟩; simp [exec, hi, NoCompiler.ISA.RV64.Lowering.Opaque.eval, NoCompiler.ISA.RV64.Lowering.view_reg]
    · cases h
  | [some a], .sh op n, h =>
    simp only [instrOf] at h
    split at h
    · rename_i hn; cases h; refine ⟨rfl, ?_⟩
      have : (BitVec.ofNat 6 n).toNat = n := by simp [BitVec.toNat_ofNat]; omega
      simp [exec, this, NoCompiler.ISA.RV64.Lowering.Opaque.eval, NoCompiler.ISA.RV64.Lowering.view_reg]
    · cases h
  | [some a], .shw op n, h =>
    simp only [instrOf] at h
    split at h
    · rename_i hn; cases h; refine ⟨rfl, ?_⟩
      have : (BitVec.ofNat 5 n).toNat = n := by simp [BitVec.toNat_ofNat]; omega
      simp [exec, this, NoCompiler.ISA.RV64.Lowering.Opaque.eval, NoCompiler.ISA.RV64.Lowering.view_reg]
    · cases h

theorem vbeq_eq {a b : VExp 64 LReg} (h : vbeq a b = true) : a = b := by
  simpa [vbeq] using h

theorem any_vbeq {o : Option (VExp 64 LReg)} {e : VExp 64 LReg} (h : o.any (vbeq · e) = true) :
    o = some e := by
  cases o with
  | none => simp at h
  | some e' => simp only [Option.any_some] at h; rw [vbeq_eq h]

/-- The instruction `instrOfExp` names writes the expression's value. -/
theorem instrOfExp_exec {rd : Reg} {e : VExp 64 LReg} {i : Instr} (h : instrOfExp rd e = some i)
    (s : State) :
    writesReg i = some rd ∧
      exec i s = some ((s.setReg rd (e.eval (NoCompiler.ISA.RV64.Lowering.view s))).setPc (s.pc + 4)) := by
  unfold instrOfExp at h
  split at h
  · rename_i a b _
    obtain ⟨op, hop, rfl⟩ := Option.map_eq_some_iff.1 h
    have hp := List.find?_some hop; have he := any_vbeq hp
    refine ⟨rfl, ?_⟩
    rw [NoCompiler.ISA.RV64.Lowering.rExp_eval s a b he]; simp [exec]
  · rename_i a _
    split at h
    · rename_i c _
      split at h
      · rename_i op hop
        cases h
        have hp := List.find?_some hop; have he := any_vbeq hp
        refine ⟨rfl, ?_⟩
        rw [NoCompiler.ISA.RV64.Lowering.iExp_eval s a _ he]; simp [exec]
      · obtain ⟨op, hop, rfl⟩ := Option.map_eq_some_iff.1 h
        have hp := List.find?_some hop; have he := any_vbeq hp
        refine ⟨rfl, ?_⟩
        rw [NoCompiler.ISA.RV64.Lowering.shExp_eval s a _ he]; simp [exec]
    · cases h
  · cases h

theorem addrOf_eq {a : VExp 64 LReg} {rs : Reg} {off : BitVec 12} (h : addrOf a = some (rs, off)) :
    a = NoCompiler.ISA.RV64.Lowering.eaExp rs off := by
  match a, h with
  | .bin .add (.reg (some r)) (.lit c), h =>
    simp only [addrOf] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [NoCompiler.ISA.RV64.Lowering.eaExp, NoCompiler.ISA.RV64.Lowering.readReg, NoCompiler.ISA.RV64.Lowering.imm64, hc]
    · cases h

theorem slotOf_some {R : Rules} {S : STy} {a : VExp 64 LReg} {j : Nat} (h : slotOf R S a = some j) :
    ∃ rs off, a = NoCompiler.ISA.RV64.Lowering.eaExp rs off ∧ R.slot S rs off = some j := by
  unfold slotOf at h
  cases hA : addrOf a with
  | none => simp [hA] at h
  | some p => exact ⟨p.1, p.2, addrOf_eq hA, by simpa [hA] using h⟩

theorem frameImm_eq {o : Option Instr} {imm : BitVec 12} (h : frameImm o = some imm) :
    o = some (.iop .addi 2 2 imm) := by
  match o, h with
  | some (.iop .addi rd rs i), h =>
    simp only [frameImm] at h
    split at h
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc; cases h; rfl
    · cases h

theorem exec_load_some {op : LdOp} {rd rs : Reg} {off : BitVec 12} {s s' : State}
    (h : exec (.load op rd rs off) s = some s') :
    aligned (ea s rs off) op.width ∧ s' = (s.setReg rd (loadVal op s.mem (ea s rs off))).setPc (s.pc + 4) := by
  simp only [exec] at h
  split at h
  · cases h; exact ⟨‹_›, rfl⟩
  · cases h

theorem exec_store_some {op : StOp} {rs1 rs2 : Reg} {off : BitVec 12} {s s' : State}
    (h : exec (.store op rs1 rs2 off) s = some s') :
    aligned (ea s rs1 off) op.width ∧
      s' = (s.setMem (writeLE s.mem (ea s rs1 off) (s.reg rs2).toNat op.width)).setPc (s.pc + 4) := by
  simp only [exec] at h
  split at h
  · cases h; exact ⟨‹_›, rfl⟩
  · cases h

theorem frameStep_sound (hst : f.StructSpec) {k : Nat} {S S' : STy} {s : State} {ι : Val} {Ft : TokFp}
    (hI : Inv f T P s0 ι0 S s ι Ft) {imm : BitVec 12} (h : f.frameStep k S imm = some S') :
    ∃ s', exec (.iop .addi 2 2 imm) s = some s' ∧ Inv f T P s0 ι0 S' s' ι Ft := by
  unfold Fn.frameStep at h
  split at h
  · rename_i Fr e hfr he
    have hre0 : S.depth = 0 → HasInt ι (s0.reg Reg.sp) e := fun hd0 => by
      have := STy.reg_hasInt hI.regs he
      rw [show (2 : Reg) = Reg.sp from rfl, hI.sp, hd0] at this
      simpa using this
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      obtain ⟨⟨hd0, hF0⟩, himm⟩ := hc
      split at h
      · rename_i hc2
        obtain ⟨hids, h1, h2⟩ := hc2
        cases h
        obtain ⟨s', hx, hI', -⟩ := f.framePush_sound (k := k) (d := 0) hst hI hfr hd0 (.inl rfl) hF0
          (hre0 hd0) (by simpa using himm) h1 h2 hids
        exact ⟨s', hx, hI'⟩
      · cases h
    · split at h
      · rename_i _ hc
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
        obtain ⟨⟨hd1, hF0⟩, himm⟩ := hc
        split at h
        · rename_i cs hcs
          split at h
          · cases h
            obtain ⟨s', hx, hI', -⟩ := f.framePop_sound hst hI hfr hd1 (d := 0) (.inl rfl) hF0 he
              (by simpa using himm) hcs
            exact ⟨s', hx, hI'⟩
          · cases h
        · cases h
      · split at h
        · rename_i _ _ hc
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
          obtain ⟨hp0, hF0⟩ := hc
          split at h
          · -- the split prologue's first step
            rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨hd0, himm⟩ := hc
            cases h
            obtain ⟨s', hx, hI', -⟩ := f.frameMid_core hst hI hfr hp0 hF0 hd0 (.inl ⟨rfl, rfl⟩) he
              (by rw [himm]; simp)
            exact ⟨s', hx, by simpa [Fn.frameMid] using hI'⟩
          · split at h
            · -- its second step
              rename_i hc
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              obtain ⟨hdp, himm⟩ := hc
              dsimp only at h
              split at h
              · rename_i hc2
                obtain ⟨hids, h1, h2⟩ := hc2
                cases h
                have hre : HasInt ι (s0.reg Reg.sp) (e.add (.lit Fr.pre)) := by
                  have hr := STy.reg_hasInt hI.regs he
                  rw [show (2 : Reg) = Reg.sp from rfl, hI.sp, hdp] at hr
                  have hg := f.frame_geom hst.frameDecl hfr
                  have := hI.stackLe; have := hg.sizeLe; have := hg.pre
                  have hspl := (s0.reg Reg.sp).isLt
                  have hD := below_sp_toNat (s0.reg Reg.sp) Fr.pre 0 (by omega) (by omega)
                  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at hD
                  unfold HasInt at hr ⊢
                  simp only [IExpr.eval_add, IExpr.eval_lit]
                  rw [hD] at hr
                  omega
                obtain ⟨s', hx, hI', -⟩ := f.framePush_sound (k := k) (d := Fr.pre) hst hI hfr hdp
                  (.inr ⟨hp0, rfl⟩) hF0 hre himm h1 h2 hids
                exact ⟨s', hx, hI'⟩
              · cases h
            · split at h
              · -- the split epilogue's first step
                rename_i hc
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                obtain ⟨hd1, himm⟩ := hc
                split at h
                · rename_i cs hcs
                  split at h
                  · cases h
                    obtain ⟨s', hx, hI', -⟩ := f.framePop_sound hst hI hfr hd1 (d := Fr.pre)
                      (.inr ⟨hp0, rfl⟩) hF0 he himm hcs
                    exact ⟨s', hx, hI'⟩
                  · cases h
                · cases h
              · split at h
                · -- its last step
                  rename_i hc
                  simp only [Bool.and_eq_true, beq_iff_eq] at hc
                  obtain ⟨hdp, himm⟩ := hc
                  cases h
                  obtain ⟨s', hx, hI', -⟩ := f.frameMid_core hst hI hfr hp0 hF0 hdp
                    (.inr ⟨rfl, rfl⟩) he (by rw [himm]; simp)
                  exact ⟨s', hx, by simpa [Fn.frameMid] using hI'⟩
                · cases h
        · cases h
  · cases h

theorem step0_sound (hst : f.StructSpec) (k : Nat) (ι : Val) {q q' : Q} {op : NoCompiler.ISA.RV64.Lowering.Op}
    {m : MState 64 LReg NoCompiler.ISA.RV64.Lowering.Aux} (hs : step0 f (f.rules k) q op = some q')
    (hn1 : ∀ e, op ≠ .setReg none e) (hn2 : ∀ acc a, op ≠ .load none acc a)
    (hq : Holds0 f T P s0 ι0 F ι q m) :
    ∃ m' es, MOp.step NoCompiler.ISA.RV64.Lowering.sem m op = (.ok m', es) ∧ Holds0 f T P s0 ι0 F ι q' m' ∧
      ∀ e ∈ es, e.allowedBy P := by
    obtain ⟨s, ι', rfl, hpc, hI, hag⟩ := hq
    cases op <;> simp only [step0, reduceCtorEq] at hs
    case setReg d e =>
      cases d with
      | none => exact absurd rfl (hn1 e)
      | some rd =>
        simp only at hs
        split at hs
        · cases hs
        rename_i h0
        split at hs
        · -- `addi sp, sp, imm`: the frame rules
          rename_i h2; subst h2
          cases hf : frameImm (instrOfExp 2 e) with
          | none => simp [hf] at hs
          | some imm =>
          simp only [hf, Option.map_eq_some_iff] at hs
          obtain ⟨S', hfs, rfl⟩ := hs
          obtain ⟨-, hx⟩ := instrOfExp_exec (frameImm_eq hf) s
          obtain ⟨s', hx', hI'⟩ := frameStep_sound hst hI (hfs : f.frameStep k q.S imm = some S')
          rw [hx] at hx'; cases hx'
          have hI2 := hI'.setPc s.pc
          have e2 : ((s.setReg 2 (e.eval (NoCompiler.ISA.RV64.Lowering.view s))).setPc (s.pc + 4)).setPc s.pc =
              s.setReg 2 (e.eval (NoCompiler.ISA.RV64.Lowering.view s)) := setPc_self_setReg s 2 _
          rw [e2] at hI2
          refine ⟨_, [], ?_, ⟨_, ι', rfl, by simp [hpc], hI2, hag⟩, by simp⟩
          simp only [MOp.step]; rw [NoCompiler.ISA.RV64.Lowering.view_setReg s 2 _ (by decide)]
        rename_i h2
        have hm : MOp.step NoCompiler.ISA.RV64.Lowering.sem (NoCompiler.ISA.RV64.Lowering.view s) (.setReg (some rd) e) =
            (.ok (NoCompiler.ISA.RV64.Lowering.view (s.setReg rd (e.eval (NoCompiler.ISA.RV64.Lowering.view s)))), []) := by
          simp only [MOp.step]; rw [NoCompiler.ISA.RV64.Lowering.view_setReg s rd _ h0]
        have hpc0 : (s.setReg rd (e.eval (NoCompiler.ISA.RV64.Lowering.view s))).setPc s.pc =
            s.setReg rd (e.eval (NoCompiler.ISA.RV64.Lowering.view s)) := by
          rw [← NoCompiler.ISA.RV64.Lowering.State.setReg_pc s rd (e.eval (NoCompiler.ISA.RV64.Lowering.view s))]; rfl
        split at hs
        · rename_i ie hie
          cases hs
          refine ⟨_, [], hm, ?_, by simp⟩
          have hv : HasInt ι' (e.eval (NoCompiler.ISA.RV64.Lowering.view s)) ie := affine_sound rfl hI.regs hpc hie
          have hI' := hI.exact h2 hv s.pc
          rw [hpc0] at hI'
          exact ⟨_, ι', rfl, by simp [hpc], hI', hag⟩
        split at hs
        · rename_i i hi
          simp only [Option.map_eq_some_iff] at hs
          obtain ⟨S', ha, rfl⟩ := hs
          obtain ⟨hw, hx⟩ := instrOfExp_exec hi s
          obtain ⟨ι'', g, hI', -⟩ := f.arith_sound hst.protFresh hI hw h2 (ha : f.arith q.S i = some S') hx
          have hI2 := hI'.setPc s.pc
          have e2 : ((s.setReg rd (e.eval (NoCompiler.ISA.RV64.Lowering.view s))).setPc (s.pc + 4)).setPc s.pc =
              s.setReg rd (e.eval (NoCompiler.ISA.RV64.Lowering.view s)) := hpc0
          rw [e2] at hI2
          exact ⟨_, [], hm, ⟨_, ι'', rfl, by simp [hpc], hI2, fun y hy => (g y hy).trans (hag y hy)⟩, by simp⟩
        · cases hs
          refine ⟨_, [], hm, ?_, by simp⟩
          obtain ⟨ι'', g, hI'⟩ := hI.any hst.protFresh h2 (e.eval (NoCompiler.ISA.RV64.Lowering.view s)) s.pc
          rw [hpc0] at hI'
          exact ⟨_, ι'', rfl, by simp [hpc], hI', fun y hy => (g y hy).trans (hag y hy)⟩
    case «opaque» x ds srcs =>
      obtain ⟨rd, rfl⟩ : ∃ rd, ds = [some rd] := by
        rcases ds with _ | ⟨_ | rd, _ | ⟨_, _⟩⟩ <;> first | exact ⟨rd, rfl⟩ | simp at hs
      simp only at hs
      split at hs
      · cases hs
      rename_i hrd
      have h0 : rd ≠ 0 := fun h => hrd (Or.inl h)
      have h2 : rd ≠ 2 := fun h => hrd (Or.inr h)
      cases hi : instrOf x rd srcs with
      | none => simp [hi] at hs
      | some i =>
      simp only [hi, Option.map_eq_some_iff] at hs
      obtain ⟨S', ha, rfl⟩ := hs
      obtain ⟨hw, hx⟩ := instrOf_exec hi s
      obtain ⟨ι'', g, hI', -⟩ := f.arith_sound hst.protFresh hI hw h2 (ha : f.arith q.S i = some S') hx
      have hI2 := hI'.setPc s.pc
      have e : ((s.setReg rd (x.eval (srcs.map (NoCompiler.ISA.RV64.Lowering.view s).reg))).setPc (s.pc + 4)).setPc s.pc =
          s.setReg rd (x.eval (srcs.map (NoCompiler.ISA.RV64.Lowering.view s).reg)) := setPc_self_setReg s rd _
      rw [e] at hI2
      refine ⟨NoCompiler.ISA.RV64.Lowering.view (s.setReg rd (x.eval (srcs.map (NoCompiler.ISA.RV64.Lowering.view s).reg))), [], ?_,
        ⟨_, ι'', rfl, by simp [hpc], hI2, fun y hy => (g y hy).trans (hag y hy)⟩, by simp⟩
      simp only [MOp.step, NoCompiler.ISA.RV64.Lowering.sem, MState.setRegs]
      rw [NoCompiler.ISA.RV64.Lowering.view_setReg s rd _ h0]
      first | rfl | simp [NoCompiler.ISA.RV64.Lowering.view, NoCompiler.ISA.RV64.State.setReg, NoCompiler.ISA.RV64.State.upd, h0, Ne.symm h0]
    case load d acc a =>
      cases d with
      | none => exact absurd rfl (hn2 acc a)
      | some rd =>
        simp only at hs
        split at hs
        · cases hs
        rename_i hrd
        have h0 : rd ≠ 0 := fun h => hrd (Or.inl h)
        have h2 : rd ≠ 2 := fun h => hrd (Or.inr h)
        cases hop : ldOf acc with
        | none => simp [hop] at hs
        | some op =>
        simp only [hop] at hs
        split at hs
        · -- a doubleword frame slot
          rename_i j hj
          cases hs
          split at hj
          · rename_i hld
            subst hld
            obtain ⟨rs, off, rfl, hslot⟩ := slotOf_some hj
            have hacc : acc = NoCompiler.ISA.RV64.Lowering.acc LdOp.ld.width (NoCompiler.ISA.RV64.Lowering.ldSigned .ld) := by
              have := List.find?_some hop; simpa using this
            subst hacc
            obtain ⟨hok, s', hx, hI', -⟩ := f.slotLoad_sound hst hI h2 (hslot : f.slotAt q.S rs off = some j)
            obtain ⟨hal, rfl⟩ := exec_load_some hx
            have hI2 := hI'.setPc s.pc
            rw [show ((s.setReg rd (loadVal .ld s.mem (ea s rs off))).setPc (s.pc + 4)).setPc s.pc =
              s.setReg rd (loadVal .ld s.mem (ea s rs off)) from setPc_self_setReg s rd _] at hI2
            refine ⟨NoCompiler.ISA.RV64.Lowering.view (s.setReg rd (loadVal .ld s.mem (ea s rs off))),
              [.rd (ea s rs off) LdOp.ld.width], ?_, ⟨_, ι', rfl, by simp [hpc], hI2, hag⟩, ?_⟩
            · simp only [MOp.step, NoCompiler.ISA.RV64.Lowering.sem_accessOk, Bool.true_and, decide_eq_true_eq]
              split
              · rw [NoCompiler.ISA.RV64.Lowering.loadVal_acc, NoCompiler.ISA.RV64.Lowering.view_setReg s rd _ h0]
                rfl
              · rename_i h; exact absurd hal h
            · intro e he
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              subst he
              exact hok
          · cases hj
        cases ha : affine q a with
        | none => simp [hop, ha] at hs
        | some a0 =>
        simp only [hop, ha, Option.map_eq_some_iff] at hs
        obtain ⟨S', hl, rfl⟩ := hs
        have hacc : acc = NoCompiler.ISA.RV64.Lowering.acc op.width (NoCompiler.ISA.RV64.Lowering.ldSigned op) := by
          have := List.find?_some hop
          simpa using this
        subst hacc
        have hA := affine_sound rfl hI.regs hpc ha
        obtain ⟨hal, hok, ι'', g, hI'⟩ :=
          f.loadE_sound hst.protFresh hI hA (affine_maxVar ha) (hl : f.loadE q.S op rd a0 = some S') h2 s.pc
        rw [setPc_self_setReg] at hI'
        refine ⟨NoCompiler.ISA.RV64.Lowering.view (s.setReg rd (loadVal op s.mem (a.eval (NoCompiler.ISA.RV64.Lowering.view s)))),
          [.rd (a.eval (NoCompiler.ISA.RV64.Lowering.view s)) op.width], ?_,
          ⟨_, ι'', rfl, by simp [hpc], hI', fun y hy => (g y hy).trans (hag y hy)⟩, ?_⟩
        · simp only [MOp.step, NoCompiler.ISA.RV64.Lowering.sem_accessOk, Bool.true_and, decide_eq_true_eq]
          split
          · rw [NoCompiler.ISA.RV64.Lowering.loadVal_acc, NoCompiler.ISA.RV64.Lowering.view_setReg s rd _ h0]
            rfl
          · rename_i h; exact absurd hal h
        · intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          subst he
          exact hok
    case store acc a v =>
      obtain ⟨r, rfl⟩ : ∃ r, v = .reg (some r) := by
        cases v with
        | reg rr =>
          cases rr with
          | none => simp [step0] at hs
          | some r => exact ⟨r, rfl⟩
        | _ => simp [step0] at hs
      simp only [step0] at hs
      split at hs
      · -- a doubleword frame slot
        rename_i j hj
        cases hs
        split at hj
        · rename_i hacc
          subst hacc
          obtain ⟨rs, off, rfl, hslot⟩ := slotOf_some hj
          obtain ⟨hok, s', hx, hI', -⟩ := f.slotStore_sound (rs2 := r) hst hI (hslot : f.slotAt q.S rs off = some j)
          obtain ⟨hal, rfl⟩ := exec_store_some hx
          have hI2 := hI'.setPc s.pc
          rw [show ((s.setMem (writeLE s.mem (ea s rs off) (s.reg r).toNat StOp.sd.width)).setPc (s.pc + 4)).setPc s.pc =
            s.setMem (writeLE s.mem (ea s rs off) (s.reg r).toNat StOp.sd.width) from rfl] at hI2
          refine ⟨NoCompiler.ISA.RV64.Lowering.view (s.setMem (writeLE s.mem (ea s rs off) (s.reg r).toNat 8)),
            [.wr (ea s rs off) 8], ?_, ⟨_, ι', rfl, by simp [hpc, NoCompiler.ISA.RV64.State.setMem], hI2, hag⟩, ?_⟩
          · simp only [MOp.step, NoCompiler.ISA.RV64.Lowering.sem_accessOk, Bool.true_and, decide_eq_true_eq]
            split
            · rfl
            · rename_i h; exact absurd hal h
          · intro e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            subst he
            exact hok
        · cases hj
      cases ha : affine q a with
      | none => simp [ha] at hs
      | some a0 =>
      simp only [ha] at hs
      split at hs
      · rename_i hc
        obtain ⟨hacc, hw⟩ := hc
        simp only [Option.map_eq_some_iff] at hs
        obtain ⟨S', hl, rfl⟩ := hs
        obtain ⟨w, rfl, hw'⟩ : ∃ w, acc = NoCompiler.ISA.RV64.Lowering.acc w false ∧ 0 < w := ⟨_, hacc, hw⟩
        have hA := affine_sound rfl hI.regs hpc ha
        obtain ⟨hal, hok, ι'', g, hI'⟩ :=
          f.storeE_sound hst.protFresh hI hA (affine_maxVar ha) hw' (hl : f.storeE q.S w (q.S.reg r) a0 = some S') s.pc
        refine ⟨NoCompiler.ISA.RV64.Lowering.view (s.setMem (writeLE s.mem (a.eval (NoCompiler.ISA.RV64.Lowering.view s)) (s.reg r).toNat w)),
          [.wr (a.eval (NoCompiler.ISA.RV64.Lowering.view s)) w], ?_,
          ⟨_, ι'', rfl, by simp [hpc, NoCompiler.ISA.RV64.State.setMem], hI', fun y hy => (g y hy).trans (hag y hy)⟩, ?_⟩
        · simp only [MOp.step, NoCompiler.ISA.RV64.Lowering.sem_accessOk, Bool.true_and, decide_eq_true_eq]
          split
          · rfl
          · rename_i h; exact absurd hal h
        · intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          subst he
          exact hok
      · cases hs
    case guard c =>
      split at hs
      · rename_i hk
        cases hs
        have hc : c.eval (NoCompiler.ISA.RV64.Lowering.view s) = true :=
          NoCompiler.Machine.Known.cond_sound (fun _ _ h => by cases h) (by simp [hpc])
            (fun _ _ h => by cases h) hk
        exact ⟨NoCompiler.ISA.RV64.Lowering.view s, [], by simp [MOp.step, hc], ⟨s, ι', rfl, hpc, hI, hag⟩, by simp⟩
      · cases hs
    case setPc e =>
      cases he : NoCompiler.Machine.Known.eval (fun _ => none) q.pc (fun _ => none) e with
      | none => rw [he] at hs; cases hs
      | some v =>
        rw [he] at hs
        cases hs
        have hv : e.eval (NoCompiler.ISA.RV64.Lowering.view s) = v :=
          NoCompiler.Machine.Known.eval_sound (fun _ _ h => by cases h) (by simp [hpc])
            (fun _ _ h => by cases h) he
        refine ⟨NoCompiler.ISA.RV64.Lowering.view (s.setPc v), [], by simp [MOp.step, hv]; rfl,
          ⟨s.setPc v, ι', rfl, rfl, hI.setPc v, hag⟩, by simp⟩
theorem assume0_sound (hst : f.StructSpec) (k : Nat) (ι : Val) {q : Q} {c : CExp 64 LReg}
    {m : MState 64 LReg NoCompiler.ISA.RV64.Lowering.Aux} (hq : Holds0 f T P s0 ι0 F ι q m) :
    ∃ q', assume (f.rules k).facts q c (c.eval m) = some q' ∧ Holds0 f T P s0 ι0 F ι q' m := by
    obtain ⟨s, ι', rfl, hpc, hI, hag⟩ := hq
    simp only [transfer, assume, Fn.rules]
    cases hb : brOf c with
    | none => exact ⟨q, rfl, s, ι', rfl, hpc, hI, hag⟩
    | some t =>
      obtain ⟨op, r1, r2⟩ := t
      dsimp only
      cases h1 : q.S.reg r1 with
      | none => exact ⟨q, rfl, s, ι', rfl, hpc, hI, hag⟩
      | some e1 =>
        cases h2 : q.S.reg r2 with
        | none => exact ⟨q, rfl, s, ι', rfl, hpc, hI, hag⟩
        | some e2 =>
          obtain ⟨ι'', g1, g2, gt, gf⟩ := f.branch_sound hst.protFresh hI h1 h2 op
          have hI2 := hI.congr g2 (fun y hy => g1 y (hst.protFresh y hy))
          refine ⟨_, rfl, s, ι'', rfl, hpc, ?_, fun y hy => (g1 y hy).trans (hag y hy)⟩
          rw [brOf_eval hb s]
          cases hev : evalBr op (s.reg r1) (s.reg r2)
          · simpa using hI2.addFacts (gf hev)
          · simpa using hI2.addFacts (gt hev)

/-- A load into `x0`: the lowering loads into the temporary. -/
theorem loadTmp_sound (hst : f.StructSpec) (k : Nat) (ι : Val) {q q' : Q} {acc : Access}
    {a : VExp 64 LReg} (hs : step0 f (f.rules k) q (.load none acc a) = some q')
    (ha : vTmp a = false) {m0 : MState 64 LReg NoCompiler.ISA.RV64.Lowering.Aux} (h0 : Holds0 f T P s0 ι0 F ι q m0)
    (v : Word) :
    ∃ m' es, MOp.step NoCompiler.ISA.RV64.Lowering.sem (m0.setReg none v) (.load none acc a) = (.ok m', es) ∧
      Holds f T P s0 ι0 F ι q' m' ∧ ∀ e ∈ es, e.allowedBy P := by
  obtain ⟨s, ι', rfl, hpc, hI, hag⟩ := h0
  have hev := VExp.eval_setReg ha (NoCompiler.ISA.RV64.Lowering.view s) v
  simp only [step0] at hs
  cases hop : ldOf acc with
  | none => simp [hop] at hs
  | some op =>
  have hacc : acc = NoCompiler.ISA.RV64.Lowering.acc op.width (NoCompiler.ISA.RV64.Lowering.ldSigned op) := by
    have := List.find?_some hop
    simpa using this
  subst hacc
  simp only [hop] at hs
  -- the run: the access at the address, the loaded value in the temporary
  have run : ∀ (A : Word), a.eval (NoCompiler.ISA.RV64.Lowering.view s) = A → aligned A op.width →
      MOp.step NoCompiler.ISA.RV64.Lowering.sem ((NoCompiler.ISA.RV64.Lowering.view s).setReg none v) (.load none (NoCompiler.ISA.RV64.Lowering.acc op.width (NoCompiler.ISA.RV64.Lowering.ldSigned op)) a) =
        (.ok ((NoCompiler.ISA.RV64.Lowering.view s).setReg none (Machine.loadVal s.mem (NoCompiler.ISA.RV64.Lowering.acc op.width (NoCompiler.ISA.RV64.Lowering.ldSigned op)) A)),
          [.rd A op.width]) := by
    intro A hA hal
    simp only [MOp.step, NoCompiler.ISA.RV64.Lowering.sem_accessOk, Bool.true_and, decide_eq_true_eq]
    rw [hev, hA]
    split
    · rw [MState.setReg_setReg_same]; rfl
    · rename_i h; exact absurd hal h
  split at hs
  · -- a doubleword frame slot
    rename_i j hj
    cases hs
    split at hj
    · rename_i hld
      subst hld
      obtain ⟨rs, off, rfl, hslot⟩ := slotOf_some hj
      obtain ⟨hok, s', hx, -, -⟩ := f.slotLoad_sound (rd := 0) hst hI (by decide)
        (hslot : f.slotAt q.S rs off = some j)
      obtain ⟨hal, -⟩ := exec_load_some hx
      refine ⟨_, _, run (ea s rs off) rfl hal, ⟨_, _, ⟨s, ι', rfl, hpc, hI, hag⟩, rfl⟩, ?_⟩
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        exact hok
    · cases hj
  cases haf : affine q a with
  | none => simp [haf] at hs
  | some a0 =>
  simp only [haf, Option.map_eq_some_iff] at hs
  obtain ⟨S', hl, rfl⟩ := hs
  have hA := affine_sound rfl hI.regs hpc haf
  obtain ⟨hal, hok, ι'', g, hI'⟩ :=
    f.loadE_sound (rd := 0) hst.protFresh hI hA (affine_maxVar haf) (hl : f.loadE q.S op 0 a0 = some S') (by decide) s.pc
  rw [NoCompiler.ISA.RV64.Lowering.setReg_zero] at hI'
  refine ⟨_, _, run _ rfl hal,
    ⟨_, _, ⟨s, ι'', rfl, hpc, hI', fun y hy => (g y hy).trans (hag y hy)⟩, rfl⟩, ?_⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact hok

theorem sound (hst : f.StructSpec) (k : Nat) (ι : Val) :
    NoCompiler.Machine.Transfer.Sound (transfer f (f.rules k)) NoCompiler.ISA.RV64.Lowering.sem P (Holds f T P s0 ι0 F ι) where
  step := by
    intro q q' op m hs hq
    obtain ⟨m0, v, h0, rfl⟩ := hq
    simp only [transfer, step] at hs
    split at hs
    · cases hs
    rename_i hr
    have hr' : readsTmp op = false := by simpa using hr
    by_cases h1 : ∃ e, op = .setReg none e
    · obtain ⟨e, rfl⟩ := h1
      simp only [step0, Option.some.injEq] at hs
      subst hs
      exact ⟨_, [], rfl, ⟨m0, _, h0, MState.setReg_setReg_same _ _ _ _⟩, by simp⟩
    by_cases h2 : ∃ acc a, op = .load none acc a
    · obtain ⟨acc, a, rfl⟩ := h2
      exact loadTmp_sound hst k ι hs (by simpa [readsTmp] using hr') h0 v
    have h1' : ∀ e, op ≠ .setReg none e := fun e he => h1 ⟨e, he⟩
    have h2' : ∀ acc a, op ≠ .load none acc a := fun acc a he => h2 ⟨acc, a, he⟩
    obtain ⟨m', es, hs', h0', he⟩ := step0_sound hst k ι hs h1' h2' h0
    exact ⟨_, es, step_tmp hr' h1' h2' hs' v, ⟨m', v, h0', rfl⟩, he⟩
  assume := by
    intro q c m hq
    obtain ⟨m0, v, h0, rfl⟩ := hq
    cases hb : brOf c with
    | none => exact ⟨q, by simp [transfer, assume, hb], m0, v, h0, rfl⟩
    | some t =>
      rw [brOf_tmp hb]
      obtain ⟨q', hq', h0'⟩ := assume0_sound hst k ι (c := c) h0
      exact ⟨q', hq', m0, v, h0', rfl⟩

/-- An instruction the checker accepted through the lowering, as one step of a run. -/
theorem Fn.flow_step (hst : f.StructSpec) {c : Code} {D : Dom} {Qf : State → Prop}
    (rn : Runner c P D Qf) {k : Nat} {S : STy} {s : State} {ι : Val} {i : Instr}
    (cont : ∀ (S1 : STy) (s' : State) (ι1 : Val) (k' : Nat), s'.pc = f.pcOf k' →
      Inv f T P s0 ι0 S1 s' ι1 F → (∀ y : Nat, y < f.fresh → ι1 y = ι y) →
      f.edge (some k) S1 k' = true → rn.later s')
    (hd : D.mem s.pc) (hI : Inv f T P s0 ι0 S s ι F) (hi : c.instr s.pc = some i)
    (hpc : s.pc = f.pcOf k) (hk : Fn.flowOk f (f.rules k) k S i = true) : rn.R s := by
  obtain ⟨s', q', hok, hx, hq', hpost⟩ :=
    NoCompiler.Machine.Transfer.checkInstruction_sound NoCompiler.ISA.RV64.Lowering.isa (transfer f (f.rules k))
      (sound (T := T) (P := P) (s0 := s0) (ι0 := ι0) (F := F) hst k ι)
      (s := s) (q := ⟨S, f.pcOf k⟩)
      ⟨_, 0, ⟨s, ι, rfl, hpc, hI, fun _ _ => rfl⟩, (NoCompiler.ISA.RV64.Lowering.view_tmp_zero s).symm⟩ hk
  obtain ⟨m0, v, ⟨s'', ι', rfl, hpc', hI', hag⟩, hv⟩ := hq'
  have hv0 : v = 0 := by
    have := congrArg (fun m : MState 64 LReg NoCompiler.ISA.RV64.Lowering.Aux => m.reg none) hv
    have e0 : (NoCompiler.ISA.RV64.Lowering.isa.view s').reg none = 0 := rfl
    simp only [MState.setReg, if_true] at this
    rw [← this, e0]
  subst hv0
  rw [NoCompiler.ISA.RV64.Lowering.view_tmp_zero] at hv
  have key : ∀ a b : State, NoCompiler.ISA.RV64.Lowering.view a = NoCompiler.ISA.RV64.Lowering.view b → a = b := fun a b h => by
    rw [← NoCompiler.ISA.RV64.Lowering.unview_view a, h, NoCompiler.ISA.RV64.Lowering.unview_view]
  have hs := key s' s'' hv
  subst hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hpost
  have hx' : exec i s = some s' := hx
  exact rn.exec hd hI.live hi hok hx' <| rn.later_next _ (cont q'.S s' ι' _ (by rw [hpc', hpost.1]) hI' hag hpost.2)

end NoCompiler.ISA.RV64.Typed.CtlFlow
