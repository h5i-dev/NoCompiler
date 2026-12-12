import Person.Conv.FinalImage
import Person.Generated.Mask.Conv
import NoCompiler.ISA.RV64.Rel.Replacement.CongrRegs
import NoCompiler.Deployment.RV64.Liveness.DeadStackScan
import NoCompiler.ISA.RV64.Rel.Replacement.Adapter
import NoCompiler.Machine.Bytes
import Person.Program.Replacement.Hot
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # The fallback lockstep: the original's body and requant from two states

Two runs of the same code (the original ConvPerChannel body `[0x8d3ec, 0x8db84)` and requant
`[0x8dbf4, 0x8dc80)`), one from the original's state after its first instruction, one from the
state the patch hands to `nc_fallback`: they differ in `t0..t6` and in the 104 bytes below the
entry `sp`. The table `Person.Generated.Mask.Conv` (`nocompiler equiv dev fn-mask`, not trusted) gives at
each pc the registers that may differ; `tables_ok` checks it instruction by instruction
(`okAt`: the instruction reads none of them, and its agreeing set covers each successor's), with
the calls (`auipc ra; jalr ra`), requant's `ret` (to a return site, carried in `ra`) and the
prologue (13 stores fill the 104 bytes, so memory agrees everywhere after them).

`lockstep`: every finished run of the original from such a state, whose `ret` at `0x8d4c4`
leaves `Drc`, is matched by one of any code holding the same instructions there, ending equal
but for `t0..t6`.
-/

namespace Person.Conv.Fallback.Lockstep
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Replacement NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.Machine NoCompiler.ISA.RV64.Rel.Replacement.Congr
open NoCompiler.Deployment.RV64 (instrDst exec_reg_other reg_setReg_self reg_setReg_ne)
open Person.Conv.FinalImage (cLc)
open Person.Generated.Mask.Conv (K calls exits)

/-! ## The table and its check -/

/-- The pcs of the body and of requant. -/
def pcs : List Word :=
  (List.range ((0x8db84 - 0x8d3ec) / 4)).map (fun k => 0x8d3ec#64 + BitVec.ofNat 64 (4 * k)) ++
  (List.range ((0x8dc80 - 0x8dbf4) / 4)).map (fun k => 0x8dbf4#64 + BitVec.ofNat 64 (4 * k))

def inRD (p : Word) : Bool := pcs.contains p
def inRQ (p : Word) : Bool := inRD p && decide (0x8dbf4#64 ≤ p)
/-- The prologue: the 13 stores of the callee-saved registers. -/
def inPro (p : Word) : Bool := inRD p && decide (p < 0x8d420#64)
def rets : List Word := calls.map (· + 4)

def exitDead : List Reg := [5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]
def deadAt (p : Word) : List Reg := if inRD p then (K.lookup p).getD [] else exitDead

/-- The registers that agree at `p` (outside the code: all but `t0..t6`). -/
def M (p : Word) : NoCompiler.ISA.RV64.Lowering.Reg → Bool
  | none => true
  | some r => !(deadAt p).contains r

def allR : List NoCompiler.ISA.RV64.Lowering.Reg := none :: (List.finRange 32).map some

def vLeR (V W : NoCompiler.ISA.RV64.Lowering.Reg → Bool) : Bool := allR.all fun r => !V r || W r

theorem vLeR_sound {V W : NoCompiler.ISA.RV64.Lowering.Reg → Bool} (h : vLeR V W = true) (r : NoCompiler.ISA.RV64.Lowering.Reg)
    (hr : V r = true) : W r = true := by
  have hm : r ∈ allR := by
    cases r with
    | none => exact List.mem_cons_self
    | some x => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩)
  have := List.all_eq_true.mp h r hm
  simp only [hr, Bool.not_true, Bool.false_or] at this
  exact this

/-- The successors the table assumes: the static ones; a call's target; requant's `ret` to
    a return site; none after the exit `ret`. -/
def succs (p : Word) : Instr → List Word
  | .jalr rd rs1 off =>
    if rd = 0 ∧ rs1 = 1 ∧ off = 0 then (if exits.contains p then [] else rets)
    else if rd = 1 ∧ rs1 = 1 then [((p - 4) + off.signExtend 64) &&& ~~~1#64]
    else []
  | .jal _ off => [p + off.signExtend 64]
  | .branch _ _ _ off => [p + off.signExtend 64, p + 4]
  | _ => [p + 4]

def succsAt (p : Word) : List Word :=
  match cLc.instr p with
  | some i => succs p i
  | none => []

def isCall : Instr → Bool
  | .jalr rd rs1 _ => rd == 1 && rs1 == 1
  | _ => false

def jalrOk (p : Word) : Instr → Bool
  | .jalr rd rs1 off =>
    (rd == 0 && rs1 == 1 && off == 0 && (exits.contains p || inRQ p)) ||
      (rd == 1 && rs1 == 1 && calls.contains p)
  | _ => true

/-- In the prologue: `sd rs2, off(sp)` filling the top 8 bytes still to fill. -/
def storeOk (p : Word) : Instr → Bool
  | .store op rs1 rs2 off =>
    op == .sd && rs1 == 2 && M p (some 2) && M p (some rs2) &&
      off.signExtend 64 == 240#64 + (0x8d420#64 - p) * 2
  | _ => false

def proOk (p : Word) (i : Instr) : Bool := !inPro p || storeOk p i

def raOk (p : Word) (i : Instr) (q : Word) : Bool :=
  (!calls.contains q || (q == p + 4 && i == .auipc 1 0)) &&
    (!inRQ q || (inRQ p && instrDst i != some 1) || (calls.contains p && isCall i && q == 0x8dbf4#64))

def okAt (p : Word) : Bool :=
  match cLc.instr p with
  | none => false
  | some i =>
    match NoCompiler.ISA.RV64.Lowering.lower i with
    | none => false
    | some ops =>
      match postList (fun _ => 1) true (M p) (fun _ => true) ops with
      | none => false
      | some a =>
        i != .ecall && jalrOk p i && proOk p i && (!calls.contains p || isCall i) &&
          (succs p i).all (fun q => inRD q && vLeR (M q) a.1 && raOk p i q &&
            (!inPro q || (inPro p && q == p + 4))) &&
          (!exits.contains p || vLeR (M 0) a.1)

def pcOk (p : Word) : Bool :=
  okAt p && decide (Person.ConvHot.Drc.mem p) && (!inPro p || inPro (p + 4) || p + 4 == 0x8d420#64)

theorem all_ok : pcs.all pcOk = true := by native_decide
theorem calls_ok : calls.all (fun c => cLc.instr (c - 4) == some (.auipc 1 0)) = true := by
  native_decide
theorem rets_ok : rets.all (fun r => (r + (0 : BitVec 12).signExtend 64) &&& ~~~1#64 == r) = true := by
  native_decide

theorem pc_ok {p : Word} (h : inRD p = true) : pcOk p = true :=
  List.all_eq_true.mp all_ok p (List.contains_iff_mem.mp h)

theorem okAt_of {p : Word} (h : inRD p = true) : okAt p = true := by
  have := pc_ok h
  simp only [pcOk, Bool.and_eq_true] at this
  exact this.1.1

theorem rd_drc {p : Word} (h : inRD p = true) : Person.ConvHot.Drc.mem p := by
  have := pc_ok h
  simp only [pcOk, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.2

theorem pro_next {p : Word} (h : inRD p = true) (hp : inPro p = true) :
    inPro (p + 4) = true ∨ p + 4 = 0x8d420#64 := by
  have := pc_ok h
  simp only [pcOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at this
  rcases this.2 with (h1 | h1) | h1
  · rw [hp] at h1; cases h1
  · exact .inl h1
  · exact .inr h1

theorem call_auipc {c : Word} (h : calls.contains c = true) :
    cLc.instr (c - 4) = some (.auipc 1 0) := by
  have := List.all_eq_true.mp calls_ok c (List.contains_iff_mem.mp h)
  simpa using this

theorem ret_aligned {r : Word} (h : rets.contains r = true) :
    (r + (0 : BitVec 12).signExtend 64) &&& ~~~1#64 = r := by
  have := List.all_eq_true.mp rets_ok r (List.contains_iff_mem.mp h)
  simpa using this

structure AtOk (p : Word) (i : Instr) (ops : List NoCompiler.ISA.RV64.Lowering.Op) (a : Ab NoCompiler.ISA.RV64.Lowering.Reg) : Prop where
  instr : cLc.instr p = some i
  lower : NoCompiler.ISA.RV64.Lowering.lower i = some ops
  post : postList (fun _ => 1) true (M p) (fun _ => true) ops = some a
  ne : i ≠ .ecall
  jalr : jalrOk p i = true
  pro : proOk p i = true
  call : calls.contains p = true → isCall i = true
  succ : ∀ q ∈ succs p i, inRD q = true ∧ vLeR (M q) a.1 = true ∧ raOk p i q = true ∧
    (inPro q = true → inPro p = true ∧ q = p + 4)
  exit : exits.contains p = true → vLeR (M 0) a.1 = true

theorem atOk {p : Word} (h : inRD p = true) : ∃ i ops a, AtOk p i ops a := by
  have h := okAt_of h
  unfold okAt at h
  split at h
  · cases h
  rename_i i hi
  split at h
  · cases h
  rename_i ops hl
  split at h
  · cases h
  rename_i a hp
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hne, hj⟩, hpr⟩, hc⟩, hs⟩, hx⟩ := h
  refine ⟨i, ops, a, hi, hl, hp, hne, hj, hpr, ?_, ?_, ?_⟩
  · intro h1; rcases hc with hc | hc
    · rw [hc] at h1; cases h1
    · exact hc
  · intro q hq
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs q hq
    refine ⟨h1, h2, h3, fun hq' => ?_⟩
    rcases h4 with h4 | h4
    · rw [h4] at hq'; cases hq'
    · exact h4
  · intro h1; rcases hx with hx | hx
    · rw [hx] at h1; cases h1
    · exact hx

/-! ## What a step does -/

theorem exec_succ {i : Instr} {s s1 : State} (h : exec i s = some s1)
    (hj : ∀ rd rs1 off, i ≠ .jalr rd rs1 off) : s1.pc ∈ succs s.pc i := by
  cases i with
  | jalr => exact absurd rfl (hj _ _ _)
  | jal rd off =>
    simp only [exec, jumpTo] at h
    split at h
    · cases h; simp [succs, NoCompiler.ISA.RV64.State.setPc]
    · cases h
  | branch op rs1 rs2 off =>
    simp only [exec, jumpTo] at h
    split at h
    · split at h
      · cases h; simp [succs, NoCompiler.ISA.RV64.State.setPc]
      · cases h
    · cases h; simp [succs, NoCompiler.ISA.RV64.State.setPc]
  | load op rd rs1 off =>
    simp only [exec] at h
    split at h
    · cases h; simp [succs, NoCompiler.ISA.RV64.State.setPc]
    · cases h
  | store op rs1 rs2 off =>
    simp only [exec] at h
    split at h
    · cases h; simp [succs, NoCompiler.ISA.RV64.State.setPc]
    · cases h
  | ecall => simp [exec] at h
  | unimp => simp [exec] at h
  | lui | auipc | iop | addiw | shift | shiftw | rop | rwop | uop =>
    simp only [exec, Option.some.injEq] at h
    subst h; simp [succs, NoCompiler.ISA.RV64.State.setPc]

theorem exec_jalr {rd rs1 : Reg} {off : BitVec 12} {s s1 : State}
    (h : exec (.jalr rd rs1 off) s = some s1) :
    s1.pc = (s.reg rs1 + off.signExtend 64) &&& ~~~1#64 ∧ s1 = (s.setReg rd (s.pc + 4)).setPc s1.pc := by
  simp only [exec, jumpTo] at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

theorem exec_auipc {rd : Reg} {imm : BitVec 20} {s s1 : State}
    (h : exec (.auipc rd imm) s = some s1) :
    s1 = (s.setReg rd (s.pc + (imm.setWidth 32 <<< 12).signExtend 64)).setPc (s.pc + 4) := by
  simp only [exec, Option.some.injEq] at h
  exact h.symm

theorem setReg_exit (s : State) (r : Reg) (v : Word) : (s.setReg r v).exit = s.exit := by
  unfold NoCompiler.ISA.RV64.State.setReg; split <;> rfl

theorem exec_exit {i : Instr} {s s1 : State} (h : exec i s = some s1) : s1.exit = s.exit := by
  cases i with
  | jal rd off =>
    simp only [exec, jumpTo] at h
    split at h
    · cases h; exact setReg_exit _ _ _
    · cases h
  | jalr rd rs1 off =>
    simp only [exec, jumpTo] at h
    split at h
    · cases h; exact setReg_exit _ _ _
    · cases h
  | branch op rs1 rs2 off =>
    simp only [exec, jumpTo] at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h; rfl
  | load op rd rs1 off =>
    simp only [exec] at h
    split at h
    · cases h; exact setReg_exit _ _ _
    · cases h
  | store op rs1 rs2 off =>
    simp only [exec] at h
    split at h
    · cases h; rfl
    · cases h
  | ecall => simp [exec] at h
  | unimp => simp [exec] at h
  | lui | auipc | iop | addiw | shift | shiftw | rop | rwop | uop =>
    simp only [exec, Option.some.injEq] at h
    subst h; exact setReg_exit _ _ _

/-! ## The relation -/

/-- The bytes of the 104 still to be filled by the prologue at `x`. -/
def Zof (x : State) (p : Word) : Prop :=
  inPro x.pc = true ∧ p - (x.reg 2 + 248#64) < (0x8d420#64 - x.pc) * 2

def RaOk (x : State) : Prop :=
  (calls.contains x.pc = true → x.reg 1 = x.pc - 4) ∧
    (inRQ x.pc = true → rets.contains (x.reg 1) = true)

/-- The two runs at `x` (the original) and `y`. -/
def R (x y : State) : Prop :=
  MAgree (M x.pc) (fun _ => true) (Zof x) (NoCompiler.ISA.RV64.Lowering.view x) (NoCompiler.ISA.RV64.Lowering.view y)

theorem events_miss {x : State} {i : Instr} {ops : List NoCompiler.ISA.RV64.Lowering.Op}
    (hl : NoCompiler.ISA.RV64.Lowering.lower i = some ops) (hpro : proOk x.pc i = true) :
    ∀ e ∈ (L.runAt i ops x).2, MissesRd (Zof x) e := by
  intro e he
  have hr : (L.runAt i ops x).2 = NoCompiler.ISA.RV64.Lowering.evs i x := by
    show (MOp.run NoCompiler.ISA.RV64.Lowering.sem ops (NoCompiler.ISA.RV64.Lowering.view x)).2 = _
    rw [NoCompiler.ISA.RV64.Lowering.lower_run i ops x hl]
  rw [hr] at he
  clear hr hl
  revert he hpro
  cases i with
  | load op rd rs1 off =>
    intro hpro he
    unfold NoCompiler.ISA.RV64.Lowering.evs at he; simp only [List.mem_singleton] at he
    subst he
    intro k _ hz
    have : storeOk x.pc (.load op rd rs1 off) = false := rfl
    simp only [proOk, this, hz.1, Bool.not_true, Bool.or_false] at hpro
    cases hpro
  | store op rs1 rs2 off =>
    intro _ he
    unfold NoCompiler.ISA.RV64.Lowering.evs at he; simp only [List.mem_singleton] at he
    subst he; trivial
  | _ => intro _ he; unfold NoCompiler.ISA.RV64.Lowering.evs at he; simp at he

theorem zof_bytes (p sp n : Word) (h4 : 4#64 ≤ n) (hb : n ≤ 0x8d420#64)
    (hz : p - (sp + 248#64) < n * 2) (hz1 : ¬ p - (sp + 248#64) < (n - 4#64) * 2) :
    (p - (sp + (240#64 + n * 2))).toNat < 8 := by
  have : p - (sp + (240#64 + n * 2)) < 8#64 := by bv_decide
  exact (BitVec.lt_def.mp this)

theorem inPro_rd {p : Word} (h : inPro p = true) : inRD p = true := by
  simp only [inPro, Bool.and_eq_true] at h; exact h.1

theorem inPro_lt {p : Word} (h : inPro p = true) : p < 0x8d420#64 := by
  simp only [inPro, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2

theorem inPro_of_not_rd {p : Word} (h : inRD p = false) : inPro p = false := by
  simp [inPro, h]

theorem M_out {p : Word} (h : inRD p = false) : M p = M 0 := by
  have h0 : inRD (0 : Word) = false := by native_decide
  funext r; cases r <;> simp only [M, deadAt, h, h0, Bool.false_eq_true, ite_false]

/-- The candidate code holds the original's instructions on the body and requant. -/
def Same (d : Code) : Prop := ∀ p, inRD p = true → d.instr p = cLc.instr p

structure Inv (x : State) : Prop where
  rd : inRD x.pc = true
  ra : RaOk x
  live : x.exit = none

theorem view_reg (s : State) (r : Reg) : (NoCompiler.ISA.RV64.Lowering.view s).reg (some r) = s.reg r := rfl

theorem exec_store {op : StOp} {rs1 rs2 : Reg} {off : BitVec 12} {s s1 : State}
    (h : exec (.store op rs1 rs2 off) s = some s1) :
    s1 = (s.setMem (writeLE s.mem (ea s rs1 off) (s.reg rs2).toNat op.width)).setPc (s.pc + 4) := by
  simp only [exec] at h
  split at h
  · cases h; rfl
  · cases h

/-- **One step in lockstep.** -/
theorem step_rel {d : Code} {x y x1 : State} (hd : d.instr x.pc = cLc.instr x.pc) (hi : Inv x)
    (hr : R x y) (st : stepOf cLc x x1) (hexit : exits.contains x.pc = true → inRD x1.pc = false) :
    ∃ y1, stepOf d y y1 ∧ R x1 y1 ∧ x1.exit = none ∧
      (exits.contains x.pc = false → Inv x1 ∧ x1.pc ∈ succsAt x.pc ∧ (inRQ x1.pc = true →
        inRQ x.pc = true ∨ (calls.contains x.pc = true ∧ x1.pc = 0x8dbf4#64))) := by
  obtain ⟨i, ops, a, ok⟩ := atOk hi.rd
  have hpcy : y.pc = x.pc := hr.pc.symm
  obtain ⟨y1, sty, ag⟩ := step_congrVZ st ok.instr (hd.trans ok.instr) ok.ne ok.lower
    ok.post hr (events_miss ok.lower ok.pro)
  have hx1 : exec i x = some x1 := by
    cases st with
    | exec _ hi' _ he => rw [ok.instr] at hi'; cases hi'; exact he
    | sys _ hi' _ _ => rw [ok.instr] at hi'; cases hi'; exact absurd rfl ok.ne
  have hy1 : exec i y = some y1 := by
    have hdy : d.instr y.pc = some i := by rw [hpcy]; exact hd.trans ok.instr
    cases sty with
    | exec _ hi' _ he => rw [hdy] at hi'; cases hi'; exact he
    | sys _ hi' _ _ => rw [hdy] at hi'; cases hi'; exact absurd rfl ok.ne
  have hlive : x1.exit = none := (exec_exit hx1).trans hi.live
  -- the successor
  have hq : exits.contains x.pc = false → x1.pc ∈ succs x.pc i := by
    intro hne
    by_cases hj : ∃ rd rs1 off, i = .jalr rd rs1 off
    · obtain ⟨rd, rs1, off, rfl⟩ := hj
      have jo := ok.jalr
      simp only [jalrOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at jo
      obtain ⟨hpc1, -⟩ := exec_jalr hx1
      rcases jo with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hxr⟩ | ⟨⟨rfl, rfl⟩, hc⟩
      · have hrq : inRQ x.pc = true := by
          rcases hxr with h | h
          · rw [hne] at h; cases h
          · exact h
        have hra := hi.ra.2 hrq
        rw [hpc1, ret_aligned hra]
        simp only [succs, hne]
        simpa using List.contains_iff_mem.mp hra
      · have hra := hi.ra.1 hc
        rw [hpc1, hra]; simp [succs]
    · have hj' : ∀ rd rs1 off, i ≠ .jalr rd rs1 off := fun rd rs1 off h => hj ⟨rd, rs1, off, h⟩
      exact exec_succ hx1 hj'
  -- the agreeing registers at the successor
  have hreg : vLeR (M x1.pc) a.1 = true := by
    cases hc : exits.contains x.pc
    · exact (ok.succ _ (hq hc)).2.1
    · rw [M_out (hexit hc)]; exact ok.exit hc
  -- memory
  have hmem : ∀ p, ¬ Zof x1 p → x1.mem p = y1.mem p := by
    intro p hp
    cases hpro : inPro x.pc
    · exact ag.mem p (fun hz => by rw [hz.1] at hpro; cases hpro)
    · have hs : storeOk x.pc i = true := by
        have := ok.pro; simp only [proOk, hpro, Bool.not_true, Bool.false_or] at this; exact this
      cases i with
      | store op rs1 rs2 off =>
        simp only [storeOk, Bool.and_eq_true, beq_iff_eq] at hs
        obtain ⟨⟨⟨⟨hop, hrs1⟩, h2⟩, h3⟩, hoff⟩ := hs
        subst hop hrs1
        have ex := exec_store hx1
        have ey := exec_store hy1
        have e2 : y.reg 2 = x.reg 2 := (hr.reg (some 2) h2).symm
        have e3 : y.reg rs2 = x.reg rs2 := (hr.reg (some rs2) h3).symm
        have hxm : x1.mem p = writeLE x.mem (ea x 2 off) (x.reg rs2).toNat 8 p := by rw [ex]; rfl
        have hym : y1.mem p = writeLE y.mem (ea x 2 off) (x.reg rs2).toNat 8 p := by
          rw [ey]; simp only [ea, e2, e3]; rfl
        rw [hxm, hym, NoCompiler.Machine.Bytes.writeLE_apply _ _ _ (by decide),
          NoCompiler.Machine.Bytes.writeLE_apply _ _ _ (by decide)]
        split
        · rfl
        · rename_i hout
          apply hr.mem p
          intro hz
          apply hout
          have hpc1 : x1.pc = x.pc + 4 := by rw [ex]; rfl
          have hsp1 : x1.reg 2 = x.reg 2 := by rw [ex]; rfl
          have hlt := inPro_lt hpro
          have hn4 : 4#64 ≤ 0x8d420#64 - x.pc := by
            rcases pro_next (inPro_rd hpro) hpro with h | h
            · have := inPro_lt h; bv_omega
            · bv_omega
          have hz1 : ¬ p - (x.reg 2 + 248#64) < (0x8d420#64 - x.pc - 4#64) * 2 := by
            intro hlt'
            apply hp
            have hin : inPro x1.pc = true := by
              rw [hpc1]
              rcases pro_next (inPro_rd hpro) hpro with h | h
              · exact h
              · exfalso
                have : 0x8d420#64 - x.pc - 4#64 = 0#64 := by bv_omega
                rw [this] at hlt'; exact absurd hlt' (by bv_decide)
            refine ⟨hin, ?_⟩
            rw [hsp1, hpc1]
            have : 0x8d420#64 - (x.pc + 4) = 0x8d420#64 - x.pc - 4#64 := by bv_omega
            rw [this]; exact hlt'
          have := zof_bytes p (x.reg 2) (0x8d420#64 - x.pc) hn4 (by bv_omega) hz.2 hz1
          simp only [ea]
          rw [hoff]; exact this
      | _ => simp [storeOk] at hs
  refine ⟨y1, sty, ⟨fun r hr' => ag.reg r (vLeR_sound hreg r hr'), fun f _ => rfl, hmem, ag.pc, ag.aux⟩,
    hlive, fun hne => ?_⟩
  have hq' := hq hne
  have hra := (ok.succ _ hq').2.2.1
  simp only [raOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    bne_iff_ne, ne_eq] at hra
  obtain ⟨hcall, hrq⟩ := hra
  have hsa : x1.pc ∈ succsAt x.pc := by simp only [succsAt, ok.instr]; exact hq'
  refine ⟨⟨(ok.succ _ hq').1, ?_, hlive⟩, hsa, fun hq1 => ?_⟩
  rotate_left
  · rcases hrq with (h | ⟨hrq0, _⟩) | ⟨⟨hc, _⟩, h0⟩
    · rw [hq1] at h; cases h
    · exact .inl hrq0
    · exact .inr ⟨hc, h0⟩
  -- `ra`
  constructor
  · intro hc
    rcases hcall with h | ⟨hp4, rfl⟩
    · rw [hc] at h; cases h
    · rw [hp4, exec_auipc hx1]
      have e : ((x.setReg 1 (x.pc + ((0 : BitVec 20).setWidth 32 <<< 12).signExtend 64)).setPc
          (x.pc + 4)).reg 1 = x.pc + ((0 : BitVec 20).setWidth 32 <<< 12).signExtend 64 :=
        reg_setReg_self (s := x) (by decide)
      rw [e]; simp; bv_omega
  · intro hq1
    rcases hrq with (h | ⟨hrq0, hdst⟩) | ⟨⟨hc, hcall'⟩, _⟩
    · rw [hq1] at h; cases h
    · rw [exec_reg_other hx1 hdst]; exact hi.ra.2 hrq0
    · cases i with
      | jalr rd rs1 off =>
        simp only [isCall, Bool.and_eq_true, beq_iff_eq] at hcall'
        obtain ⟨rfl, rfl⟩ := hcall'
        obtain ⟨-, e⟩ := exec_jalr hx1
        have e1 : ((x.setReg 1 (x.pc + 4)).setPc x1.pc).reg 1 = x.pc + 4 :=
          reg_setReg_self (s := x) (by decide)
        rw [e, e1]
        simp only [rets, List.contains_iff_mem, List.mem_map]
        exact ⟨x.pc, List.contains_iff_mem.mp hc, rfl⟩
      | _ => simp [isCall] at hcall'

/-- **The lockstep**: a finished run of the original from `x` whose exit `ret` leaves `Drc` is
    matched by one of `d` from `y`, ending equal but for `t0..t6`. -/
theorem lockstep {d : Code} (hd : Same d) {x x' : State}
    (run : Core.Run (stepOf cLc) (inDom Person.ConvHot.Drc) x x') :
    ∀ y, Inv x → R x y →
      (∀ u u1, Core.Steps (stepOf cLc) (inDom Person.ConvHot.Drc) x u → exits.contains u.pc = true →
        stepOf cLc u u1 → ¬ Person.ConvHot.Drc.mem u1.pc) →
      ∃ y', Core.Run (stepOf d) (inDom Person.ConvHot.Drc) y y' ∧
        MAgree (M 0) (fun _ => true) (fun _ => False) (NoCompiler.ISA.RV64.Lowering.view x') (NoCompiler.ISA.RV64.Lowering.view y') := by
  induction run with
  | done hn =>
    intro y hi _ _
    exact absurd ⟨rd_drc hi.rd, hi.live⟩ hn
  | @step x x1 x' hin st rest ih =>
    intro y hi hr hx
    have hexit : exits.contains x.pc = true → inRD x1.pc = false := by
      intro hc
      cases h : inRD x1.pc
      · rfl
      · exact absurd (rd_drc h) (hx x x1 (.refl _) hc st)
    obtain ⟨y1, sty, hr1, hlive1, hinv⟩ := step_rel (hd _ hi.rd) hi hr st hexit
    have hiny : inDom Person.ConvHot.Drc y := by
      have hpc : y.pc = x.pc := hr.pc.symm
      have hex : y.exit = x.exit := by
        have := hr.aux; simp only [NoCompiler.ISA.RV64.Lowering.view, Prod.mk.injEq] at this; exact this.2.2.symm
      exact ⟨hpc ▸ hin.1, hex ▸ hin.2⟩
    cases hc : exits.contains x.pc
    · obtain ⟨y', hy', ag⟩ := ih y1 (hinv hc).1 hr1
        (fun u u1 hs hu st' => hx u u1 (.step hin st hs) hu st')
      exact ⟨y', .step hiny sty hy', ag⟩
    · have hout := hexit hc
      have hn1 : ¬ inDom Person.ConvHot.Drc x1 :=
        fun h => hx x x1 (.refl _) hc st h.1
      have hx' : x' = x1 := by
        cases rest with
        | done _ => rfl
        | step h _ _ => exact absurd h hn1
      subst hx'
      have hpc1 : y1.pc = x'.pc := hr1.pc.symm
      have hn1y : ¬ inDom Person.ConvHot.Drc y1 := fun h => hn1 ⟨hpc1 ▸ h.1, hlive1⟩
      refine ⟨y1, .step hiny sty (.done hn1y), ?_⟩
      have hM := M_out hout
      have hz0 : ∀ p, ¬ Zof x' p := by
        intro p hz
        have h1 := hz.1
        rw [inPro_of_not_rd hout] at h1
        cases h1
      exact ⟨fun r h => hr1.reg r (by rw [hM]; exact h), fun f _ => rfl,
        fun p _ => hr1.mem p (hz0 p), hr1.pc, hr1.aux⟩

end Person.Conv.Fallback.Lockstep
