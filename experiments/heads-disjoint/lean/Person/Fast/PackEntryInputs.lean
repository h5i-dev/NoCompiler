import Person.Conv.FastPath.Prelude.Heads
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! Relate the packing endpoint to the input shape at the candidate
body entry. The symbolic loads precede some stack stores, so we check
each load's actual memory term before transporting it to entry memory. -/
namespace Person.Fast.PackEntryInputs
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder
open Person.Fast.PersonFullUse
open Person.Conv.FastPath.Prelude.InitialMap

private def field (offset : Word) : Tm :=
  nf (.rop .add (.var 13) (.lit offset))

private def savedHeightTerm (o : Rel.Side × Path) : Tm :=
  nf (.ld .ld o.1.mem (nf (.rop .add (.var 2) (.lit 64))))

private def savedChunksTerm (o : Rel.Side × Path) : Tm :=
  nf (.ld .ld o.1.mem (nf (.rop .add (.var 2) (.lit 112))))

def chunkTerm (depth : Tm) : Tm :=
  .shw .sraiw (.rwop .addw (.rop .add (.shw .srliw (.shw .sraiw depth 31) 29) depth)
    (.lit 0)) 3

private def readsFields (o : Rel.Side × Path) : Bool :=
  match get o.1 11, savedHeightTerm o with
  | .ld .lwu d a, .rwop .mulw (.ld .lw h b) (.ld .lw w c) =>
    (stackSt 136 d == some 0) && (a == field 16) &&
    (stackSt 136 h == some 0) && (b == field 12) &&
    (stackSt 136 w == some 0) && (c == field 8)
  | _, _ => false

private theorem sources : bodyOuts.all (fun o =>
    if o.1.pc == some 0x10e3f0 then
      readsFields o && (get o.1 16 == .var 16) &&
        (get o.1 2 == .var 2) && (savedChunksTerm o == chunkTerm (get o.1 11)) &&
        (get o.1 26 == nf (.rwop .addw (get o.1 11) (.lit 0)))
    else true) = true := by
  decide +kernel

private theorem load_preserved {s : State} {m : Tm}
    (stores : stackSt 136 m = some 0)
    (nowrap : (s.reg 2).toNat + 136 < 2 ^ 64)
    (off : Word) (op : LdOp) (width : op.width = 4)
    (outside : ∀ i < 4, let x := s.reg 13 + off + BitVec.ofNat 64 i
      x.toNat < (s.reg 2).toNat ∨ (s.reg 2).toNat + 136 ≤ x.toNat) :
    (Tm.ld op m (field off)).W (Gen.entryEnv (M := IM) s) =
      NoCompiler.loadVal op s.mem (s.reg 13 + off) := by
  let ρ := Gen.entryEnv (M := IM) s
  have address : (field off).W ρ = s.reg 13 + off := by
    rw [field, nf_W]
    rfl
  change NoCompiler.loadVal op (m.M ρ) ((field off).W ρ) = _
  rw [address]
  apply NoCompiler.Rel.loadVal_congr
  apply Machine.readLE_congr
  intro i hi
  have h : i < 4 := width ▸ hi
  exact stackSt_M_outside (ρ := ρ) (outside i h) nowrap stores

set_option maxHeartbeats 500000 in
/-- Exact scalar values after the checked prefix on the packing path. -/
theorem body_scalar_values {s t : State} {o : Rel.Side × Path}
    (sp : s.reg 2 < 0x1000000000000000)
    (inputFields : ∀ off ∈ [8#64, 12#64, 16#64], ∀ i < 4,
      let x := s.reg 13 + off + BitVec.ofNat 64 i
      x.toNat < (s.reg 2).toNat ∨ (s.reg 2).toNat + 136 ≤ x.toNat)
    (member : o ∈ bodyOuts) (pc : o.1.pc = some 0x10e3f0)
    (rep : Rep IM 1 (Gen.entryEnv (M := IM) s) o.1 t) :
    t.reg 2 = s.reg 2 ∧ t.reg 16 = s.reg 16 ∧
      t.reg 26 = NoCompiler.loadVal .lw s.mem (s.reg 13 + 16) ∧
      NoCompiler.loadVal .ld t.mem (t.reg 2 + 112) =
        (chunkTerm (.lit (NoCompiler.loadVal .lwu s.mem (s.reg 13 + 16)))).W (entryEnv s) ∧
      NoCompiler.loadVal .ld t.mem (t.reg 2 + 64) =
        evalRW .mulw (NoCompiler.loadVal .lw s.mem (s.reg 13 + 12))
          (NoCompiler.loadVal .lw s.mem (s.reg 13 + 8)) := by
  have checked := List.all_eq_true.mp sources o member
  simp only [pc, beq_self_eq_true, ite_true, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨fields, filterTerm⟩, stackTerm⟩, chunksTerm⟩, depthTerm⟩ := checked
  let ρ := Gen.entryEnv (M := IM) s
  have regs (r : Nat) (hr : r < 32) : Rel.regN t r = (get o.1 r).W ρ := rep.2.2.1 r hr
  have actualSP := regs 2 (by decide)
  have actualFilter := regs 16 (by decide)
  rw [stackTerm] at actualSP
  rw [filterTerm] at actualFilter
  change t.reg 2 = s.reg 2 at actualSP
  change t.reg 16 = s.reg 16 at actualFilter
  have stackBound : (s.reg 2).toNat < 2^60 := BitVec.lt_def.mp sp
  have nowrap : (s.reg 2).toNat + 136 < 2^64 := by omega
  have loaded : ∃ d h w, get o.1 11 = .ld .lwu d (field 16) ∧
      savedHeightTerm o = .rwop .mulw (.ld .lw h (field 12)) (.ld .lw w (field 8)) ∧
      stackSt 136 d = some 0 ∧ stackSt 136 h = some 0 ∧ stackSt 136 w = some 0 := by
    unfold readsFields at fields
    split at fields
    · rename_i d a h b w c readD readH
      simp only [Bool.and_eq_true, beq_iff_eq] at fields
      obtain ⟨⟨⟨⟨⟨dFrame, dAddr⟩, hFrame⟩, hAddr⟩, wFrame⟩, wAddr⟩ := fields
      refine ⟨d, h, w, ?_, ?_, dFrame, hFrame, wFrame⟩
      · simpa only [dAddr] using readD
      · simpa only [hAddr, wAddr] using readH
    · contradiction
  obtain ⟨d, h, w, readD, readH, dFrame, hFrame, wFrame⟩ := loaded
  have dw := load_preserved (s := s) dFrame nowrap 16 .lwu rfl (inputFields 16 (by decide))
  have hw := load_preserved (s := s) hFrame nowrap 12 .lw rfl (inputFields 12 (by decide))
  have ww := load_preserved (s := s) wFrame nowrap 8 .lw rfl (inputFields 8 (by decide))
  have actualDepth := regs 26 (by decide)
  rw [depthTerm, nf_W] at actualDepth
  change t.reg 26 = evalRW .addw ((get o.1 11).W ρ) 0 at actualDepth
  rw [readD, dw, Person.ConvGuard.lwu_eq] at actualDepth
  have depthEq : t.reg 26 = NoCompiler.loadVal .lw s.mem (s.reg 13 + 16) := by
    rw [Person.ConvGuard.lw_eq]
    simpa [evalRW, w32] using actualDepth
  have memory : t.mem = o.1.mem.M ρ := rep.2.2.2.2.1
  have heightEq := congrArg (Tm.W ρ) readH
  unfold savedHeightTerm at heightEq
  rw [nf_W] at heightEq
  change NoCompiler.loadVal .ld (o.1.mem.M ρ) ((nf (.rop .add (.var 2) (.lit 64))).W ρ) = _ at heightEq
  have productEq :
      (Tm.rwop .mulw (.ld .lw h (field 12)) (.ld .lw w (field 8))).W ρ =
        evalRW .mulw (NoCompiler.loadVal .lw s.mem (s.reg 13 + 12))
          (NoCompiler.loadVal .lw s.mem (s.reg 13 + 8)) := by
    change evalRW .mulw ((Tm.ld .lw h (field 12)).W ρ) ((Tm.ld .lw w (field 8)).W ρ) = _
    rw [hw, ww]
  rw [nf_W, productEq] at heightEq
  change NoCompiler.loadVal .ld (o.1.mem.M ρ) (s.reg 2 + 64) = _ at heightEq
  have chunks := congrArg (Tm.W ρ) chunksTerm
  unfold savedChunksTerm at chunks
  rw [nf_W] at chunks
  change NoCompiler.loadVal .ld (o.1.mem.M ρ)
    ((nf (.rop .add (.var 2) (.lit 112))).W ρ) = _ at chunks
  rw [nf_W, readD] at chunks
  have evalChunk (x : Word) (E : Env) :
      (chunkTerm (.lit x)).W E =
        evalShW .sraiw (evalRW .addw (evalShW .srliw (evalShW .sraiw x 31) 29 + x) 0) 3 := rfl
  have evalLoaded :
      (chunkTerm (.ld .lwu d (field 16))).W ρ =
        (chunkTerm (.lit (NoCompiler.loadVal .lwu s.mem (s.reg 13 + 16)))).W (entryEnv s) := by
    rw [evalChunk]
    change evalShW .sraiw (evalRW .addw
      (evalShW .srliw (evalShW .sraiw ((Tm.ld .lwu d (field 16)).W ρ) 31) 29 +
        (Tm.ld .lwu d (field 16)).W ρ) 0) 3 = _
    rw [dw]
  rw [evalLoaded] at chunks
  refine ⟨actualSP, actualFilter, depthEq, ?_, by rw [actualSP, memory, heightEq]⟩
  rw [actualSP, memory]
  exact chunks

/-- Body-entry field reads needed to initialize packing. The window here
is the actual 136-byte scratch prefix of the allocated body frame. -/
theorem bounds_of_body_input {s : State}
    (sp : s.reg 2 < 0x1000000000000000)
    (inputFields : ∀ off ∈ [8#64, 12#64, 16#64], ∀ i < 4,
      let x := s.reg 13 + off + BitVec.ofNat 64 i
      x.toNat < (s.reg 2).toNat ∨ (s.reg 2).toNat + 136 ≤ x.toNat)
    (depth : NoCompiler.loadVal .lw s.mem (s.reg 13 + 16) ≤ 256)
    (pixels : evalRW .mulw (NoCompiler.loadVal .lw s.mem (s.reg 13 + 12))
      (NoCompiler.loadVal .lw s.mem (s.reg 13 + 8)) ≠ 0)
    (filterSide : s.reg 16 + 2 * NoCompiler.loadVal .lw s.mem (s.reg 13 + 16) ≤ s.reg 2 ∨
      s.reg 2 + 2384 ≤ s.reg 16)
    (filterNoWrap : s.reg 16 ≤ s.reg 16 + 2 * NoCompiler.loadVal .lw s.mem (s.reg 13 + 16) - 1) :
    Heads.PackBounds s := by
  intro o member pc _ t rep
  obtain ⟨actualSP, actualFilter, depthEq, _, heightEq⟩ :=
    body_scalar_values sp inputFields member pc rep
  refine ⟨depthEq ▸ depth, ?_, ?_, ?_⟩
  · rw [actualFilter, actualSP, depthEq]
    exact filterSide
  · rw [actualFilter, depthEq]
    exact filterNoWrap
  · unfold HasHeight
    rwa [heightEq]

private def channelPositive : Tm :=
  .br .blt (.lit 0) (.ld .lw (.mvar 0) (.rop .add (.var 15) (.lit 4)))

private def depthBranch : Tm → Bool
  | .br .blt (.lit 0) (.rwop .addw (.ld .lwu m a) (.lit 0)) =>
    (stackSt 136 m == some 0) && (a == field 16)
  | _ => false

private theorem bodySelection :
    bodyOuts.all (fun o => (o.1.pc == some 0x10e3f0) ||
      o.2.any (fun q => !q.2 && ((q.1 == channelPositive) || depthBranch q.1))) = true := by
  decide +kernel

private theorem positive_lw {m : Mem} {a : Word}
    (lo : 0 < (Person.ConvGuard.r32 m a).toNat) (hi : (Person.ConvGuard.r32 m a).toNat ≤ 256) :
    BitVec.slt 0 (loadVal .lw m a) = true := by
  rw [Person.ConvGuard.lw_eq, BitVec.slt_eq_decide]
  apply decide_eq_true
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  change (0 : Int) < (Person.ConvGuard.r32 m a).toInt
  rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
  exact_mod_cast lo

/-- Every feasible checked RBody stop at a positive input depth and
channel count is the first packing entry. The two alternate stops carry
the false branch for one of those exact loads. -/
theorem successful_body_stop {s : State} {o : Rel.Side × Path}
    (member : o ∈ bodyOuts) (path : o.2.Holds (Gen.entryEnv (M := IM) s))
    (nowrap : (s.reg 2).toNat + 136 < 2 ^ 64)
    (outside : ∀ i < 4, let x := s.reg 13 + 16#64 + BitVec.ofNat 64 i
      x.toNat < (s.reg 2).toNat ∨ (s.reg 2).toNat + 136 ≤ x.toNat)
    (depthLo : 0 < (Person.ConvGuard.r32 s.mem (s.reg 13 + 16#64)).toNat)
    (depthHi : (Person.ConvGuard.r32 s.mem (s.reg 13 + 16#64)).toNat ≤ 256)
    (channelsLo : 0 < (Person.ConvGuard.r32 s.mem (s.reg 15 + 4#64)).toNat)
    (channelsHi : (Person.ConvGuard.r32 s.mem (s.reg 15 + 4#64)).toNat ≤ 256) :
    o.1.pc = some 0x10e3f0 := by
  let ρ := Gen.entryEnv (M := IM) s
  have alternatives := List.all_eq_true.mp bodySelection o member
  rw [Bool.or_eq_true] at alternatives
  rcases alternatives with head | alt
  · exact beq_iff_eq.mp head
  · obtain ⟨q, hq, dead⟩ := List.any_eq_true.mp alt
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at dead
    obtain ⟨falseBranch, condition⟩ := dead
    have rejected := path q hq
    rw [falseBranch] at rejected
    rcases condition with channels | depth
    · rw [channels] at rejected
      change BitVec.slt 0 (loadVal .lw s.mem (s.reg 15 + 4#64)) = false at rejected
      rw [positive_lw channelsLo channelsHi] at rejected
      contradiction
    · unfold depthBranch at depth
      split at depth
      · rename_i m a pin
        simp only [Bool.and_eq_true, beq_iff_eq] at depth
        have load := load_preserved (s := s) depth.1 nowrap 16 .lwu rfl outside
        rw [pin, depth.2] at rejected
        change BitVec.slt 0 (evalRW .addw ((Tm.ld .lwu m (field 16)).W ρ) 0) = false at rejected
        rw [load] at rejected
        have word : evalRW .addw (NoCompiler.loadVal .lwu s.mem (s.reg 13 + 16#64)) 0 =
            NoCompiler.loadVal .lw s.mem (s.reg 13 + 16#64) := by
          rw [Person.ConvGuard.lwu_eq, Person.ConvGuard.lw_eq]
          simp [evalRW, w32]
        change BitVec.slt 0 (evalRW .addw (NoCompiler.loadVal .lwu s.mem (s.reg 13 + 16#64)) 0) = false at rejected
        rw [word, positive_lw depthLo depthHi] at rejected
        contradiction
      · cases depth


#print axioms successful_body_stop
#print axioms body_scalar_values
#print axioms bounds_of_body_input
end Person.Fast.PackEntryInputs
