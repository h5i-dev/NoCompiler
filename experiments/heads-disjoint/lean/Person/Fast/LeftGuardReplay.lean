import Person.Fast.LeftSharedSlots
import Person.Conv.Guard.Spec
import Std.Tactic.BVDecide
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

set_option maxHeartbeats 350000
set_option maxRecDepth 10000

/-! Select the original convolution head from its checked prelude replay.
The source guard concerns entry memory. Each alternate branch's read
dependencies are checked before translating its test to entry memory. -/
namespace Person.Fast.LeftGuardReplay
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open Person.Conv.FinalImage (cLc)
open Person.ConvHot (Drc)

private def plus (base : Tm) (off : Word) : Tm := .rop .add base (.lit off)
private def outputShape : Tm := .ld .ld (.mvar 0) (plus (.var 2) 8)

def parameterReads : List (Word × Nat) :=
  [(2, 2), (4, 2), (10, 2), (12, 2), (20, 4), (28, 4), (40, 4), (44, 4)]

private def sources : List (Tm × Nat) :=
  [(plus (.var 2) 8, 8)] ++
  ([4, 8, 12, 16] : List Word).map (fun k => (plus (.var 13) k, 4)) ++
  ([4, 8, 12, 16] : List Word).map (fun k => (plus (.var 15) k, 4)) ++
  ([4, 8, 12, 16] : List Word).map (fun k => (plus outputShape k, 4)) ++
  parameterReads.map (fun q => (plus (.var 10) q.1, q.2))

private def strip : Tm → Tm
  | .ld op _ a => .ld op (.mvar 0) (strip a)
  | .br op a b => .br op (strip a) (strip b)
  | .rop op a b => .rop op (strip a) (strip b)
  | .rwop op a b => .rwop op (strip a) (strip b)
  | .ite c a b => .ite (strip c) (strip a) (strip b)
  | .b2w a => .b2w (strip a)
  | t => t

private def checkedReads : Tm → Bool
  | .ld op m a => checkedReads a && sources.contains (strip a, op.width) &&
      (base m == .mvar 0) && (stores m).all (fun p => inZone 352 p.1 p.2)
  | .br _ a b | .rop _ a b | .rwop _ a b => checkedReads a && checkedReads b
  | .ite c a b => checkedReads c && checkedReads a && checkedReads b
  | .b2w a => checkedReads a
  | .var _ | .lit _ => true
  | _ => false

private def EntryReads (ρ : Env) : Prop :=
  ∀ r ∈ sources, ∀ i < r.2, ¬ (zoneRegion (ρ.w 2) 352).mem
    (r.1.W ρ + BitVec.ofNat 64 i)

private theorem strip_eval (ρ : Env) (reads : EntryReads ρ) {t : Tm}
    (checked : checkedReads t = true) : t.eval ρ = (strip t).eval ρ := by
  induction t with
  | var | lit => rfl
  | br op a b ihA ihB | rop op a b ihA ihB | rwop op a b ihA ihB =>
    simp only [checkedReads, Bool.and_eq_true] at checked
    simp only [strip, Tm.eval]
    rw [ihA checked.1, ihB checked.2]
  | ite c a b ihC ihA ihB =>
    simp only [checkedReads, Bool.and_eq_true] at checked
    simp only [strip, Tm.eval]
    rw [ihC checked.1.1, ihA checked.1.2, ihB checked.2]
  | b2w a ih =>
    simp only [checkedReads] at checked
    simp only [strip, Tm.eval]
    rw [ih checked]
  | ld op m a _ ihA =>
    simp only [checkedReads, Bool.and_eq_true, beq_iff_eq] at checked
    obtain ⟨⟨⟨address, source⟩, memory⟩, storesIn⟩ := checked
    have addr : a.W ρ = (strip a).W ρ := congrArg V.W (ihA address)
    simp only [strip, Tm.eval]
    change V.w (loadVal op (m.M ρ) (a.W ρ)) =
      V.w (loadVal op (ρ.m 0) ((strip a).W ρ))
    rw [addr]
    apply congrArg V.w
    apply NoCompiler.Rel.loadVal_congr
    apply Machine.readLE_congr
    intro i hi
    have outside := reads _ (List.contains_iff_mem.mp source) i hi
    rw [M_of_not_stores, memory]
    · rfl
    · intro p member
      exact Nat.le_of_not_gt (fun hit =>
        outside (inZone_sound ρ (List.all_eq_true.mp storesIn p member) hit))
  | _ => simp [checkedReads] at checked

def parameterSlots : List (Word × Word) := [(184, 28), (208, 44), (216, 40)]

private def savedParameter (o : Rel.Side) (off : Word) : Tm :=
  nf (.ld .ld o.mem (nf (.rop .add (.var 2) (.lit (off - 352)))))

private theorem parameterPins : Heads.leftOutputs.all (fun o =>
    if o.1.pc == some 0x8d69c then
      parameterSlots.all (fun q => checkedReads (savedParameter o.1 q.1) &&
        (strip (savedParameter o.1 q.1) == .ld .lw (.mvar 0) (plus (.var 10) q.2)))
    else true) = true := by decide +kernel

def SavedParameters (s u : State) : Prop :=
  ∀ q ∈ parameterSlots, loadVal .ld u.mem (u.reg 2 + q.1) = loadVal .lw s.mem (s.reg 10 + q.2)

private theorem saved_parameters {s u : State} {o : Rel.Side × Path}
    (member : o ∈ Heads.leftOutputs) (pc : o.1.pc = some 0x8d69c)
    (rep : Rep (mach cLc) 1 (Gen.entryEnv (M := mach cLc) s) o.1 u)
    (sp : u.reg 2 = s.reg 2 - 352#64)
    (reads : EntryReads (Gen.entryEnv (M := mach cLc) s)) : SavedParameters s u := by
  let ρ := Gen.entryEnv (M := mach cLc) s
  intro q hq
  have pins := List.all_eq_true.mp parameterPins o member
  simp only [pc, beq_self_eq_true, ite_true] at pins
  have h := List.all_eq_true.mp pins q hq
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have word := congrArg V.W (strip_eval ρ reads h.1)
  rw [h.2] at word
  change (savedParameter o.1 q.1).W ρ = loadVal .lw s.mem (s.reg 10 + q.2) at word
  rw [savedParameter, nf_W] at word
  change loadVal .ld (o.1.mem.M ρ) ((nf (.rop .add (.var 2) (.lit (q.1 - 352)))).W ρ) = _ at word
  rw [nf_W] at word
  change loadVal .ld (o.1.mem.M ρ) (s.reg 2 + (q.1 - 352#64)) = _ at word
  have mem : u.mem = o.1.mem.M ρ := rep.2.2.2.2.1
  rw [mem, sp, show s.reg 2 - 352#64 + q.1 = s.reg 2 + (q.1 - 352#64) by bv_omega]
  exact word

private theorem inputRegisterPins : Heads.leftOutputs.all (fun o =>
    if o.1.pc == some 0x8d69c then
      ([(24, 13, 8), (25, 13, 12), (22, 15, 16)] : List (Nat × Nat × Word)).all (fun (r, base, off) =>
        checkedReads (Gen.get o.1 r) &&
        (strip (Gen.get o.1 r) == .ld .lw (.mvar 0) (plus (.var base) off)))
    else true) = true := by decide +kernel

def InputShapeRegisters (s u : State) : Prop :=
  u.reg 24 = FirstCellInputs.blockWords s 3 ∧
  u.reg 25 = FirstCellInputs.blockWords s 4 ∧
  u.reg 22 = FirstCellInputs.blockWords s 31

private theorem input_shape_registers {s u : State} {o : Rel.Side × Path}
    (member : o ∈ Heads.leftOutputs) (pc : o.1.pc = some 0x8d69c)
    (rep : Rep (mach cLc) 1 (Gen.entryEnv (M := mach cLc) s) o.1 u)
    (reads : EntryReads (Gen.entryEnv (M := mach cLc) s))
    (guard : Person.ConvGuard.Guard s) : InputShapeRegisters s u := by
  let ρ := Gen.entryEnv (M := mach cLc) s
  have pins := List.all_eq_true.mp inputRegisterPins o member
  simp only [pc, beq_self_eq_true, ite_true] at pins
  have pin (r base : Nat) (off : Word) (hr : r < 32) (hbase : base < 32)
      (member : (r, base, off) ∈ ([(24, 13, 8), (25, 13, 12), (22, 15, 16)] : List (Nat × Nat × Word))) :
      Rel.regN u r = loadVal .lw s.mem (Rel.regN s base + off) := by
    have h := List.all_eq_true.mp pins _ member
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have eq := congrArg V.W (strip_eval ρ reads h.1)
    rw [h.2] at eq
    have baseReg : ρ.w base = Rel.regN s base := by
      change (if base < 32 then (mach cLc).reg s base
        else if 64 ≤ base then (mach cLc).xw s base else 0) = _
      rw [if_pos hbase]
      rfl
    change (Gen.get o.1 r).W ρ = loadVal .lw s.mem (ρ.w base + off) at eq
    rw [baseReg] at eq
    exact (rep.2.2.1 r hr).trans eq
  have hRead : u.reg 24 = loadVal .lw s.mem (s.reg 13 + 8#64) := pin 24 13 8 (by decide) (by decide) (by decide)
  have wRead : u.reg 25 = loadVal .lw s.mem (s.reg 13 + 12#64) := pin 25 13 12 (by decide) (by decide) (by decide)
  have dRead : u.reg 22 = loadVal .lw s.mem (s.reg 15 + 16#64) := pin 22 15 16 (by decide) (by decide) (by decide)
  have g := Person.ConvGuard.spec_of_guard s guard
  obtain ⟨_, hBound, _, wBound, _, dBound, _, _, _, _⟩ := g.bounds
  have depthEq := g.shapes.2.2.2.1
  change Person.ConvGuard.r32 s.mem (s.reg 15 + 16#64) =
    Person.ConvGuard.r32 s.mem (s.reg 13 + 16#64) at depthEq
  have sext (x : BitVec 32) (small : x.toNat ≤ 256) :
      x.signExtend 64 = BitVec.ofNat 64 x.toNat := by
    have msb : x.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
    rw [BitVec.signExtend_eq_setWidth_of_msb_false msb]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [hRead, Person.ConvGuard.lw_eq]
    exact sext _ (by change Person.ConvGuard.H s ≤ 256; omega)
  · rw [wRead, Person.ConvGuard.lw_eq]
    exact sext _ (by change Person.ConvGuard.W s ≤ 256; omega)
  · rw [dRead, Person.ConvGuard.lw_eq, depthEq]
    exact sext _ dBound

private def loadField (r : Tm) (k : Word) : Tm := .ld .lw (.mvar 0) (plus r k)

private def minSigned (a b : Tm) : Tm := .ite (.br .blt a b) a b

private def positive (v : Tm) : Tm := .br .blt (.lit 0) v

private def firstBatch := positive (minSigned (loadField outputShape 4) (loadField (.var 13) 4))
private def positiveOutput := Tm.br .beq
    (.rop .or
      (.rop .or (.b2w (.br .blt (loadField outputShape 8) (.lit 1)))
        (.b2w (.br .blt (loadField outputShape 12) (.lit 1))))
      (.b2w (.br .blt (minSigned (loadField outputShape 16) (loadField (.var 15) 4)) (.lit 1))))
    (.lit 0)
private def positiveFilter (k : Word) :=
  positive (.rwop .addw (.ld .lwu (.mvar 0) (plus (.var 15) k)) (.lit 0))
private def positiveDepth := positive (loadField (.var 15) 16)

private def tests := [firstBatch, positiveOutput, positiveFilter 8, positiveFilter 12, positiveDepth]

private theorem alternatives :
    Heads.leftOutputs.all (fun o => if o.1.pc == some 0x8d69c then true else
      match o.2.head? with
      | some (test, false) => checkedReads test && tests.contains (strip test)
      | _ => false) = true := by decide +kernel

private theorem lw_int {m : Mem} {a : Word}
    (small : (Person.ConvGuard.r32 m a).toNat ≤ 256) :
    (loadVal .lw m a).toInt = ((Person.ConvGuard.r32 m a).toNat : Int) := by
  rw [Person.ConvGuard.lw_eq, BitVec.toInt_signExtend_of_le (by decide)]
  exact BitVec.toInt_eq_toNat_of_lt (by omega)

private theorem positiveWord {m : Mem} {a : Word}
    (lo : 1 ≤ (Person.ConvGuard.r32 m a).toNat)
    (hi : (Person.ConvGuard.r32 m a).toNat ≤ 256) : (0#64).slt (loadVal .lw m a) = true := by
  apply BitVec.slt_iff_toInt_lt.mpr
  rw [lw_int hi]
  change (0 : Int) < _
  omega

private theorem notLessOne {m : Mem} {a : Word}
    (lo : 1 ≤ (Person.ConvGuard.r32 m a).toNat)
    (hi : (Person.ConvGuard.r32 m a).toNat ≤ 256) : (loadVal .lw m a).slt 1 = false := by
  rw [BitVec.slt_eq_decide, lw_int hi]
  apply decide_eq_false
  change ¬ (_ : Int) < 1
  omega

private theorem W_if (ρ : Env) (c a b : Tm) :
    (Tm.ite c a b).W ρ = if c.B ρ then a.W ρ else b.W ρ := by
  unfold Tm.W Tm.B
  simp only [Tm.eval]
  split <;> rfl

private theorem small_signed_word (x : BitVec 32) (small : x.toNat ≤ 256) :
    x.signExtend 64 = BitVec.ofNat 64 x.toNat := by
  have msb : x.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false msb]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem divide_channel (depth channels : Nat)
    (pos : 1 ≤ depth) (depthBound : depth ≤ 256) (channelBound : channels ≤ 256) :
    evalRW .divw (BitVec.ofNat 64 channels)
      (evalRW .divw (BitVec.ofNat 64 depth) (BitVec.ofNat 64 depth)) = BitVec.ofNat 64 channels := by
  have trim (n : Nat) (small : n ≤ 256) : (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
  have nz : BitVec.ofNat 32 depth ≠ 0#32 := by
    intro eq
    have n := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at n
    change depth = 0 at n
    omega
  have inner : evalRW .divw (BitVec.ofNat 64 depth) (BitVec.ofNat 64 depth) = 1 := by
    have dv : (BitVec.ofNat 32 depth).sdiv (BitVec.ofNat 32 depth) = 1#32 := by
      rw [BitVec.sdiv_self, beq_eq_false_iff_ne.mpr nz]
      rfl
    have nz' : BitVec.ofNat 32 depth ≠ 0 := nz
    simp only [evalRW, w32, trim _ depthBound, rvDiv, if_neg nz', dv]
    rfl
  rw [inner]
  have res : (BitVec.ofNat 32 channels).toNat = channels := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change (rvDiv ((BitVec.ofNat 64 channels).setWidth 32) 1#32).signExtend 64 = _
  rw [trim _ channelBound, rvDiv, if_neg (by decide), BitVec.sdiv_one,
    small_signed_word _ (by rwa [res]), res]

/-- A full-width reload of a just-written slot, allowing a conditional
stored value. The standard normalizer leaves this reload in the term
when its word sort is conditional. -/
private def unfoldReload (m a : Tm) : Tm :=
  match m with
  | .st width _ b v => if width = 8 ∧ b = a then v else .ld .ld m a
  | _ => .ld .ld m a

private theorem load_last_store (ρ : Env) (m a v : Tm) :
    (Tm.ld .ld (.st 8 m a v) a).W ρ = v.W ρ := by
  let x := a.W ρ
  let w := v.W ρ
  change BitVec.ofNat 64 (Machine.readLE (Machine.writeLE (m.M ρ) x w.toNat 8) x 8) = w
  rw [Machine.readLE_writeLE_same _ _ _ (by decide)]
  change BitVec.ofNat 64 (w.toNat % 2^64) = w
  rw [Nat.mod_eq_of_lt w.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem unfoldReload_W (ρ : Env) (m a : Tm) : (unfoldReload m a).W ρ = (Tm.ld .ld m a).W ρ := by
  cases m
  case st width base b v =>
    simp only [unfoldReload]
    split
    · rename_i h
      obtain ⟨hw, hb⟩ := h
      subst width
      subst b
      exact (load_last_store ρ base a v).symm
    · rfl
  all_goals rfl

private def unfoldWord : Tm → Tm
  | .ld .ld m a => unfoldReload m a
  | .rwop op a b => .rwop op (unfoldWord a) (unfoldWord b)
  | t => t

private theorem unfoldWord_W (ρ : Env) (t : Tm) : (unfoldWord t).W ρ = t.W ρ := by
  induction t with
  | rwop op a b ha hb => simp only [unfoldWord, Tm.W_rwop, ha, hb]
  | ld op m a _ _ =>
    cases op
    case ld => exact unfoldReload_W ρ m a
    all_goals rfl
  | _ => rfl

private def expectedShapeSlots : List (Word × Tm) :=
  [(8, minSigned (loadField outputShape 4) (loadField (.var 13) 4)),
   (40, loadField outputShape 8),
   (64, loadField outputShape 12),
   (72, .rwop .divw (minSigned (loadField outputShape 16) (loadField (.var 15) 4))
      (.rwop .divw (loadField (.var 13) 16) (loadField (.var 15) 16))),
   (128, minSigned (loadField outputShape 16) (loadField (.var 15) 4)),
   (240, .ld .lwu (.mvar 0) (plus (.var 15) 8))]

private theorem shapeSlotPins : Heads.leftOutputs.all (fun o =>
    if o.1.pc == some 0x8d69c then
      expectedShapeSlots.all (fun q =>
        let term := unfoldWord (savedParameter o.1 q.1)
        checkedReads term && (strip term == q.2))
    else true) = true := by decide +kernel

def SavedShape (s u : State) : Prop :=
  loadVal .ld u.mem (u.reg 2 + 8#64) = 1 ∧
  loadVal .ld u.mem (u.reg 2 + 40#64) = FirstCellInputs.blockWords s 3 ∧
  loadVal .ld u.mem (u.reg 2 + 64#64) = FirstCellInputs.blockWords s 4 ∧
  loadVal .ld u.mem (u.reg 2 + 72#64) = FirstCellInputs.blockWords s 30 ∧
  loadVal .ld u.mem (u.reg 2 + 128#64) = FirstCellInputs.blockWords s 30 ∧
  loadVal .ld u.mem (u.reg 2 + 240#64) = 1

private theorem saved_shape_of_output {s u : State} {o : Rel.Side × Path}
    (member : o ∈ Heads.leftOutputs) (pc : o.1.pc = some 0x8d69c)
    (rep : Rep (mach cLc) 1 (Gen.entryEnv (M := mach cLc) s) o.1 u)
    (sp : u.reg 2 = s.reg 2 - 352#64)
    (reads : EntryReads (Gen.entryEnv (M := mach cLc) s))
    (guard : Person.ConvGuard.Guard s) : SavedShape s u := by
  let ρ := Gen.entryEnv (M := mach cLc) s
  have pins := List.all_eq_true.mp shapeSlotPins o member
  simp only [pc, beq_self_eq_true, ite_true] at pins
  have pin (off : Word) (term : Tm) (member : (off, term) ∈ expectedShapeSlots) :
      loadVal .ld u.mem (u.reg 2 + off) = term.W ρ := by
    have h := List.all_eq_true.mp pins _ member
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have eq := congrArg V.W (strip_eval ρ reads h.1)
    change (unfoldWord (savedParameter o.1 off)).W ρ = _ at eq
    rw [unfoldWord_W, h.2, savedParameter, nf_W] at eq
    change loadVal .ld (o.1.mem.M ρ) ((nf (.rop .add (.var 2) (.lit (off - 352)))).W ρ) = _ at eq
    rw [nf_W] at eq
    change loadVal .ld (o.1.mem.M ρ) (s.reg 2 + (off - 352#64)) = _ at eq
    have mem : u.mem = o.1.mem.M ρ := rep.2.2.2.2.1
    rw [mem, sp, show s.reg 2 - 352#64 + off = s.reg 2 + (off - 352#64) by bv_omega]
    exact eq
  have g := Person.ConvGuard.spec_of_guard s guard
  obtain ⟨in1, hf8, _, filterD, out1, outH, outW, outOD⟩ := g.shapes
  obtain ⟨_, hMax, _, wMax, dMin, dMax, _, _, odMax, _⟩ := g.bounds
  have hw : (loadField outputShape 8).W ρ = FirstCellInputs.blockWords s 3 := by
    change loadVal .lw s.mem (Person.ConvGuard.oshP s + 8#64) = _
    rw [Person.ConvGuard.lw_eq, outH]
    exact small_signed_word _ (by change Person.ConvGuard.H s ≤ 256; omega)
  have ww : (loadField outputShape 12).W ρ = FirstCellInputs.blockWords s 4 := by
    change loadVal .lw s.mem (Person.ConvGuard.oshP s + 12#64) = _
    rw [Person.ConvGuard.lw_eq, outW]
    exact small_signed_word _ (by change Person.ConvGuard.W s ≤ 256; omega)
  have out : (loadField outputShape 16).W ρ = FirstCellInputs.blockWords s 30 := by
    change loadVal .lw s.mem (Person.ConvGuard.oshP s + 16#64) = _
    rw [Person.ConvGuard.lw_eq, outOD]
    exact small_signed_word _ odMax
  have filter : (loadField (.var 15) 4).W ρ = FirstCellInputs.blockWords s 30 := by
    change loadVal .lw s.mem (s.reg 15 + 4#64) = _
    rw [Person.ConvGuard.lw_eq]
    exact small_signed_word _ odMax
  have sameMin (a b : Tm) (same : a.W ρ = b.W ρ) :
      (minSigned a b).W ρ = b.W ρ := by
    unfold minSigned
    rw [W_if, Tm.B_br, evalBr, same]
    simp
  have chan := (sameMin _ _ (out.trans filter.symm)).trans filter
  have batch : (minSigned (loadField outputShape 4) (loadField (.var 13) 4)).W ρ = 1 := by
    have a : (loadField outputShape 4).W ρ = 1 := by
      change loadVal .lw s.mem (Person.ConvGuard.oshP s + 4#64) = _
      rw [Person.ConvGuard.lw_eq, out1]
      rfl
    have b : (loadField (.var 13) 4).W ρ = 1 := by
      change loadVal .lw s.mem (s.reg 13 + 4#64) = _
      change Person.ConvGuard.r32 s.mem (s.reg 13 + 4#64) = 1 at in1
      rw [Person.ConvGuard.lw_eq, in1]
      rfl
    exact (sameMin _ _ (a.trans b.symm)).trans b
  have first : (Tm.ld .lwu (.mvar 0) (plus (.var 15) 8)).W ρ = 1 := by
    change loadVal .lwu s.mem (s.reg 15 + 8#64) = _
    change Person.ConvGuard.r32 s.mem (s.reg 15 + 8#64) = 1 at hf8
    rw [Person.ConvGuard.lwu_eq, hf8]
    rfl
  have subDepth : (loadField (.var 13) 16).W ρ = FirstCellInputs.blockWords s 31 := by
    change loadVal .lw s.mem (s.reg 13 + 16#64) = _
    rw [Person.ConvGuard.lw_eq]
    exact small_signed_word _ dMax
  have filterDepth : (loadField (.var 15) 16).W ρ = FirstCellInputs.blockWords s 31 := by
    change loadVal .lw s.mem (s.reg 15 + 16#64) = _
    change Person.ConvGuard.r32 s.mem (s.reg 15 + 16#64) =
      Person.ConvGuard.r32 s.mem (s.reg 13 + 16#64) at filterD
    rw [Person.ConvGuard.lw_eq, filterD]
    exact small_signed_word _ dMax
  have division :
      (Tm.rwop .divw (minSigned (loadField outputShape 16) (loadField (.var 15) 4))
        (.rwop .divw (loadField (.var 13) 16) (loadField (.var 15) 16))).W ρ =
          FirstCellInputs.blockWords s 30 := by
    simp only [Tm.W_rwop, chan, subDepth, filterDepth]
    change evalRW .divw (BitVec.ofNat 64 (Person.ConvGuard.OD s))
      (evalRW .divw (BitVec.ofNat 64 (Person.ConvGuard.D s))
        (BitVec.ofNat 64 (Person.ConvGuard.D s))) = _
    exact divide_channel _ _ dMin dMax odMax
  exact ⟨(pin 8 _ (by decide)).trans batch, (pin 40 _ (by decide)).trans hw,
    (pin 64 _ (by decide)).trans ww, (pin 72 _ (by decide)).trans division,
    (pin 128 _ (by decide)).trans chan, (pin 240 _ (by decide)).trans first⟩

private def param (off : Word) : Tm := .ld .lh (.mvar 0) (plus (.var 10) off)

private def pad (off : Word) : Tm :=
  .rwop .addw (.rop .mul (.lit (0#64 - 1#64)) (param off)) (.lit 0)

private def remainingSlots : List (Word × Tm) :=
  [(16, .rop .mul (.lit (0#64 - 1#64)) (param 2)), (24, param 4), (32, param 12),
   (48, param 2), (56, param 10), (112, .lit 0), (144, .lit 0), (152, .lit 0),
   (224, .rop .mul (.lit (0#64 - 1#64)) (param 2))]

private def remainingRegs : List (Nat × Tm) :=
  [(7, .lit 0), (8, pad 4), (9, .lit 0), (15, .var 15),
   (19, .ld .lwu (.mvar 0) (plus (.var 15) 12)), (20, pad 2),
   (26, .ld .lw (.mvar 0) (plus (.var 10) 20)), (28, .lit 0), (1, .var 1)]

private theorem remainingPins : Heads.leftOutputs.all (fun o =>
    if o.1.pc == some 0x8d69c then
      remainingSlots.all (fun q =>
        checkedReads (savedParameter o.1 q.1) && (strip (savedParameter o.1 q.1) == q.2)) &&
      remainingRegs.all (fun q => checkedReads (Gen.get o.1 q.1) && (strip (Gen.get o.1 q.1) == q.2))
    else true) = true := by decide +kernel

def RemainingPins (s u : State) : Prop :=
  u.exit = none ∧
  (∀ q ∈ [((16 : Word), (0 : Word)), (24, 0), (32, 1), (48, 0), (56, 1),
    (112, 0), (144, 0), (152, 0), (224, 0)], loadVal .ld u.mem (u.reg 2 + q.1) = q.2) ∧
  (∀ q ∈ [((7 : Nat), (0 : Word)), (8, 0), (9, 0), (15, s.reg 15), (19, 1), (20, 0),
    (26, 128), (28, 0), (1, s.reg 1)], Rel.regN u q.1 = q.2)

private theorem remaining_of_output {s u : State} {o : Rel.Side × Path}
    (member : o ∈ Heads.leftOutputs) (pc : o.1.pc = some 0x8d69c)
    (rep : Rep (mach cLc) 1 (Gen.entryEnv (M := mach cLc) s) o.1 u)
    (sp : u.reg 2 = s.reg 2 - 352#64)
    (reads : EntryReads (Gen.entryEnv (M := mach cLc) s))
    (guard : Person.ConvGuard.Guard s) : RemainingPins s u := by
  let ρ := Gen.entryEnv (M := mach cLc) s
  have pins := List.all_eq_true.mp remainingPins o member
  simp only [pc, beq_self_eq_true, ite_true, Bool.and_eq_true] at pins
  have slot (off : Word) (term : Tm) (member : (off, term) ∈ remainingSlots) :
      loadVal .ld u.mem (u.reg 2 + off) = term.W ρ := by
    have h := List.all_eq_true.mp pins.1 _ member
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have eq := congrArg V.W (strip_eval ρ reads h.1)
    change (savedParameter o.1 off).W ρ = _ at eq
    rw [h.2, savedParameter, nf_W] at eq
    change loadVal .ld (o.1.mem.M ρ) ((nf (.rop .add (.var 2) (.lit (off - 352)))).W ρ) = _ at eq
    rw [nf_W] at eq
    change loadVal .ld (o.1.mem.M ρ) (s.reg 2 + (off - 352#64)) = _ at eq
    have mem : u.mem = o.1.mem.M ρ := rep.2.2.2.2.1
    rw [mem, sp, show s.reg 2 - 352#64 + off = s.reg 2 + (off - 352#64) by bv_omega]
    exact eq
  have reg (i : Nat) (term : Tm) (small : i < 32) (member : (i, term) ∈ remainingRegs) :
      Rel.regN u i = term.W ρ := by
    have h := List.all_eq_true.mp pins.2 _ member
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have eq := congrArg V.W (strip_eval ρ reads h.1)
    rw [h.2] at eq
    exact (rep.2.2.1 i small).trans eq
  have g := Person.ConvGuard.spec_of_guard s guard
  obtain ⟨param10, param12, param2, param4, param20⟩ := g.params
  change Person.ConvGuard.r16 s.mem (Rel.regN s 10 + (10 : Word)) = 1 at param10
  change Person.ConvGuard.r16 s.mem (Rel.regN s 10 + (12 : Word)) = 1 at param12
  change Person.ConvGuard.r16 s.mem (Rel.regN s 10 + (2 : Word)) = 0 at param2
  change Person.ConvGuard.r16 s.mem (Rel.regN s 10 + (4 : Word)) = 0 at param4
  have lh (off : Word) :
      (param off).W ρ =
        (Person.ConvGuard.r16 s.mem (Rel.regN s 10 + off)).signExtend 64 := rfl
  have fil : (Tm.ld .lwu (.mvar 0) (plus (.var 15) 12)).W ρ = 1#64 := by
    change loadVal .lwu s.mem (s.reg 15 + 12#64) = _
    have h := g.shapes.2.2.1
    change Person.ConvGuard.r32 s.mem (s.reg 15 + 12#64) = 1 at h
    rw [Person.ConvGuard.lwu_eq, h]
    rfl
  have scale : (Tm.ld .lw (.mvar 0) (plus (.var 10) 20)).W ρ = 128#64 := by
    change loadVal .lw s.mem (s.reg 10 + 20#64) = _
    change Person.ConvGuard.r32 s.mem (s.reg 10 + 20#64) = 128 at param20
    rw [Person.ConvGuard.lw_eq, param20]
    rfl
  refine ⟨rep.2.1, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (slot 16 (.rop .mul (.lit (0#64 - 1#64)) (param 2)) (by decide)).trans (by
        simp only [Tm.W_rop, Tm.W_lit, evalR, lh, param2]; rfl)
    · exact (slot 24 (param 4) (by decide)).trans (by rw [lh, param4]; rfl)
    · exact (slot 32 (param 12) (by decide)).trans (by rw [lh, param12]; rfl)
    · exact (slot 48 (param 2) (by decide)).trans (by rw [lh, param2]; rfl)
    · exact (slot 56 (param 10) (by decide)).trans (by rw [lh, param10]; rfl)
    · exact slot 112 (.lit 0) (by decide)
    · exact slot 144 (.lit 0) (by decide)
    · exact slot 152 (.lit 0) (by decide)
    · exact (slot 224 (.rop .mul (.lit (0#64 - 1#64)) (param 2)) (by decide)).trans (by
        simp only [Tm.W_rop, Tm.W_lit, evalR, lh, param2]; rfl)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact reg 7 (.lit 0) (by decide) (by decide)
    · exact (reg 8 (pad 4) (by decide) (by decide)).trans (by
        simp only [pad, Tm.W_rwop, Tm.W_rop, Tm.W_lit, evalR, lh, param4]; rfl)
    · exact reg 9 (.lit 0) (by decide) (by decide)
    · exact reg 15 (.var 15) (by decide) (by decide)
    · exact (reg 19 (.ld .lwu (.mvar 0) (plus (.var 15) 12)) (by decide) (by decide)).trans fil
    · exact (reg 20 (pad 2) (by decide) (by decide)).trans (by
        simp only [pad, Tm.W_rwop, Tm.W_rop, Tm.W_lit, evalR, lh, param2]; rfl)
    · exact (reg 26 (.ld .lw (.mvar 0) (plus (.var 10) 20)) (by decide) (by decide)).trans scale
    · exact reg 28 (.lit 0) (by decide) (by decide)
    · exact reg 1 (.var 1) (by decide) (by decide)

private theorem tests_of_shape {s : State} (guard : Person.ConvGuard.Spec s) :
    ∀ f ∈ tests, f.B (Gen.entryEnv (M := mach cLc) s) = true := by
  obtain ⟨inBatch, filterH, filterW, filterD, outBatch, outH, outW, outD⟩ := guard.shapes
  obtain ⟨h0, h1, w0, w1, d0, d1, _, c0, c1, _⟩ := guard.bounds
  dsimp [Person.ConvGuard.H] at h0 h1
  dsimp [Person.ConvGuard.W] at w0 w1
  dsimp [Person.ConvGuard.D] at d0 d1
  dsimp [Person.ConvGuard.OD] at c0 c1
  let shape := Person.ConvGuard.oshP s
  have inOne : loadVal .lw s.mem (Rel.regN s 13 + 4#64) = 1 := by
    rw [Person.ConvGuard.lw_eq, inBatch]
    rfl
  have outOne : loadVal .lw s.mem (shape + 4#64) = 1 := by
    rw [Person.ConvGuard.lw_eq, outBatch]
    rfl
  have hPos : (loadVal .lw s.mem (shape + 8#64)).slt 1 = false := by
    apply notLessOne
    · rw [outH]; exact h0
    · rw [outH]; omega
  have wPos : (loadVal .lw s.mem (shape + 12#64)).slt 1 = false := by
    apply notLessOne
    · rw [outW]; exact w0
    · rw [outW]; omega
  have depthEq : loadVal .lw s.mem (shape + 16#64) =
      loadVal .lw s.mem (Rel.regN s 15 + 4#64) := by
    rw [Person.ConvGuard.lw_eq, Person.ConvGuard.lw_eq, outD]
  have odPos : (loadVal .lw s.mem (Rel.regN s 15 + 4#64)).slt 1 = false :=
    notLessOne c0 c1
  have filterDepth : (0#64).slt (loadVal .lw s.mem (Rel.regN s 15 + 16#64)) = true := by
    apply positiveWord
    · rw [filterD]; exact d0
    · rw [filterD]; exact d1
  have filterH' : loadVal .lwu s.mem (Rel.regN s 15 + 8#64) = 1 := by
    rw [Person.ConvGuard.lwu_eq, filterH]
    rfl
  have filterW' : loadVal .lwu s.mem (Rel.regN s 15 + 12#64) = 1 := by
    rw [Person.ConvGuard.lwu_eq, filterW]
    rfl
  intro f member
  simp only [tests, List.mem_cons, List.not_mem_nil, or_false] at member
  let ρ := Gen.entryEnv (M := mach cLc) s
  have r2 : ρ.w 2 = Rel.regN s 2 := rfl
  have r13 : ρ.w 13 = Rel.regN s 13 := rfl
  have r15 : ρ.w 15 = Rel.regN s 15 := rfl
  have m : ρ.m 0 = s.mem := rfl
  change f.B ρ = true
  rcases member with rfl | rfl | rfl | rfl | rfl <;>
    simp only [firstBatch, positiveOutput, positiveFilter, positiveDepth, positive, minSigned,
      loadField, plus, outputShape, Tm.B_br, Tm.W_b2w, Tm.W_ld, Tm.W_var, Tm.W_lit,
      Tm.W_rop, Tm.W_rwop, Tm.M_mvar, W_if, evalBr, evalR, r2, r13, r15, m]
  · change (0#64).slt (if (loadVal .lw s.mem (shape + 4#64)).slt
      (loadVal .lw s.mem (Rel.regN s 13 + 4#64)) then loadVal .lw s.mem (shape + 4#64)
      else loadVal .lw s.mem (Rel.regN s 13 + 4#64)) = true
    rw [outOne, inOne]
    decide
  · let od := loadVal .lw s.mem (Rel.regN s 15 + 4#64)
    change ((bool64 ((loadVal .lw s.mem (shape + 8#64)).slt 1) |||
      bool64 ((loadVal .lw s.mem (shape + 12#64)).slt 1) |||
      bool64 ((if (loadVal .lw s.mem (shape + 16#64)).slt od then
        loadVal .lw s.mem (shape + 16#64) else od).slt 1)) == 0) = true
    rw [hPos, wPos, depthEq]
    change ((bool64 false ||| bool64 false ||| bool64 ((if od.slt od then od else od).slt 1)) == 0) = true
    simp only [ite_self]
    change ((bool64 false ||| bool64 false ||| bool64 ((loadVal .lw s.mem (Rel.regN s 15 + 4#64)).slt 1)) == 0) = true
    rw [odPos]
    decide
  · change (0#64).slt (evalRW .addw (loadVal .lwu s.mem (Rel.regN s 15 + 8#64)) 0) = true
    rw [filterH']
    decide
  · change (0#64).slt (evalRW .addw (loadVal .lwu s.mem (Rel.regN s 15 + 12#64)) 0) = true
    rw [filterW']
    decide
  · exact filterDepth

private theorem select_head {s : State} {o : Rel.Side × Path}
    (guard : Person.ConvGuard.Spec s) (member : o ∈ Heads.leftOutputs)
    (reads : EntryReads (Gen.entryEnv (M := mach cLc) s))
    (path : o.2.Holds (Gen.entryEnv (M := mach cLc) s)) :
    o.1.pc = some 0x8d69c := by
  by_cases notHead : o.1.pc = some 0x8d69c
  · exact notHead
  · have h := List.all_eq_true.mp alternatives o member
    simp only [beq_iff_eq, if_neg notHead] at h
    split at h
    · rename_i test hHead
      simp only [Bool.and_eq_true] at h
      have conditions := h
      have literal : (test, false) ∈ o.2 := List.mem_of_head? hHead
      have falseTest := path (test, false) literal
      have eq := strip_eval _ reads conditions.1
      have trueTest := tests_of_shape guard (strip test) (List.contains_iff_mem.mp conditions.2)
      exact Bool.noConfusion (falseTest.symm.trans ((congrArg V.B eq).trans trueTest))
    · contradiction

private theorem preludeFrame :
    ((play LPrelude.code Drc LPrelude.cuts LPrelude.fuel LPrelude.entry [] LPrelude.tree).getD []).all
      (fun o => (base o.1.mem == .mvar 0) &&
        (stores o.1.mem).all (fun p => inZone 352 p.1 p.2)) = true := by decide +kernel

theorem guarded_rank_zero {s sf : State} {n : Nat}
    (pc : s.pc = 0x8d3e8) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (guard : Person.ConvGuard.Guard s)
    (outside : ∀ base width, (base = Rel.regN s 2 + 8#64 ∧ width = 8) ∨
      (width = 4 ∧ ((∃ k ∈ [4#64, 8, 12, 16], base = Person.ConvGuard.oshP s + k) ∨
        (∃ k ∈ [4#64, 8, 12, 16], base = Rel.regN s 15 + k) ∨ (∃ k ∈ [4#64, 8, 12, 16], base = Rel.regN s 13 + k))) ∨
      (∃ k, (k, width) ∈ parameterReads ∧ base = Rel.regN s 10 + k) →
      ∀ i < width, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 352).mem (base + BitVec.ofNat 64 i))
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) n s sf) :
    ∃ u m, ((u.pc = 0x8d69c ∧
      ∀ w : Nat → Word, Person.Generated.Replay.Certificate.replayCert.R.left.rank.eval (Rel.regN u) u.mem w = 0) ∧
      (∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 352).mem x → u.mem x = s.mem x) ∧ Person.ConvE2E.KeptL s u ∧ LeftSharedSlots.Holds s u ∧
      SavedParameters s u ∧ InputShapeRegisters s u ∧ SavedShape s u ∧ RemainingPins s u) ∧
      Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) s u ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) m u sf ∧ m < n := by
  have reads : EntryReads (Gen.entryEnv (M := mach cLc) s) := by
    intro x member i hi
    apply outside _ _ ?_ i hi
    simp only [sources, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at member
    rcases member with (((h | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨⟨k, size⟩, hk, rfl⟩
    · subst x
      exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, .inr (.inr ⟨k, by simpa using hk, rfl⟩)⟩)
    · exact .inr (.inl ⟨rfl, .inr (.inl ⟨k, by simpa using hk, rfl⟩)⟩)
    · exact .inr (.inl ⟨rfl, .inl ⟨k, by simpa using hk, rfl⟩⟩)
    · exact .inr (.inr ⟨k, hk, rfl⟩)
  have rep := Gen.entrySide_rep (M := mach cLc) 1 s LPrelude.entry pc live trivial
  refine applyPlan
    (Post := fun u => (u.pc = 0x8d69c ∧ ∀ w : Nat → Word,
      Person.Generated.Replay.Certificate.replayCert.R.left.rank.eval (Rel.regN u) u.mem w = 0) ∧
      (∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 352).mem x → u.mem x = s.mem x) ∧
      Person.ConvE2E.KeptL s u ∧ LeftSharedSlots.Holds s u ∧
      SavedParameters s u ∧ InputShapeRegisters s u ∧ SavedShape s u ∧ RemainingPins s u)
    PersonFinalMatches.left leftPlan rep link ?_ run ?_
  · intro f hf
    cases hf
  · intro o member path u hu
    have success := select_head (Person.ConvGuard.spec_of_guard s guard) member reads path
    have shares := LeftSharedSlots.of_output member success hu
    refine ⟨⟨pc_of_output hu success, LeftRankZero.rank_of_output member success hu⟩, ?_, Heads.left_kept_of_output member hu,
      shares, saved_parameters member success hu shares.sp reads,
      input_shape_registers member success hu reads guard,
      saved_shape_of_output member success hu shares.sp reads guard,
      remaining_of_output member success hu shares.sp reads guard⟩
    intro x outsideFrame
    have check := List.all_eq_true.mp preludeFrame o member
    simp only [Bool.and_eq_true, beq_iff_eq] at check
    let ρ := Gen.entryEnv (M := mach cLc) s
    have mem : u.mem = o.1.mem.M ρ := hu.2.2.2.2.1
    rw [mem, M_of_not_stores, check.1]
    · rfl
    · intro p hm
      apply Nat.le_of_not_gt
      intro hit
      exact outsideFrame (inZone_sound ρ (List.all_eq_true.mp check.2 p hm) hit)

#print axioms guarded_rank_zero
end Person.Fast.LeftGuardReplay
