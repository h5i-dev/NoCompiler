import Person.Fast.Heads

/-! Relate the packing endpoint to the input shape at the candidate
body entry. The symbolic loads precede some stack stores, so we check
each load's actual memory term before transporting it to entry memory. -/
namespace Person.Fast.PackEntryInputs
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder
open Person.Fast.PersonFullUse
open PersonInitialMap

private def field (offset : Word) : Tm :=
  nf (.rop .add (.var 13) (.lit offset))

private def savedHeightTerm (o : Rel.Side × Path) : Tm :=
  nf (.ld .ld o.1.mem (nf (.rop .add (.var 2) (.lit 64))))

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
        (get o.1 2 == .var 2) &&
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
  apply Shared.readLE_congr
  intro i hi
  have h : i < 4 := width ▸ hi
  exact stackSt_M_outside (ρ := ρ) (outside i h) nowrap stores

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
    (filterBelow : s.reg 16 + 2 * NoCompiler.loadVal .lw s.mem (s.reg 13 + 16) ≤ s.reg 2)
    (filterNoWrap : s.reg 16 ≤ s.reg 16 + 2 * NoCompiler.loadVal .lw s.mem (s.reg 13 + 16)) :
    Heads.PackBounds s := by
  intro o member pc _ t rep
  have checked := List.all_eq_true.mp sources o member
  simp only [pc, beq_self_eq_true, ite_true, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨fields, filterTerm⟩, stackTerm⟩, depthTerm⟩ := checked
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
  refine ⟨depthEq ▸ depth, ?_, ?_, ?_⟩
  · rw [actualFilter, actualSP, depthEq]
    exact filterBelow
  · rw [actualFilter, depthEq]
    exact filterNoWrap
  · unfold HasHeight
    rw [actualSP, memory, heightEq]
    exact pixels

#print axioms bounds_of_body_input
end Person.Fast.PackEntryInputs
