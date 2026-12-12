import Person.Program.Linux.SharedRoute
import NoCompiler.Deployment.RV64.Miss

/-! The actual TLS field loads agree across the original and candidate
images. The changed PHDR slot is later than all four reads. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.Replacement
open NoCompiler.Deployment.Linux NoCompiler.Deployment.RV64
open Person.Program.Replacement.OneShot.Elf (Zp Zall)

def tlsFields : List (Word × NoCompiler.ISA.RV64.Mixed.Width × BitVec 32 × Reg × BitVec 12) :=
  [(0xa0fe6, .compressed, 0x6b90, 12, 16), (0xa0fe8, .ordinary, 0x0307bc03, 24, 48),
   (0xa0ff0, .ordinary, 0x0287ba83, 21, 40), (0xa0ff4, .ordinary, 0x0207bb03, 22, 32)]

private theorem tlsOffset {pc width raw dest off} (member : (pc, width, raw, dest, off) ∈ tlsFields) :
    ∀ j < 8, visible (0x10158#64 + off.signExtend 64 + BitVec.ofNat 64 j) := by
  have bounds : 16 ≤ off.toNat ∧ off.toNat ≤ 48 := by
    simp only [tlsFields, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
    all_goals decide
  have offNat : (off.signExtend 64).toNat = off.toNat := by
    have sign : off.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
    rw [BitVec.signExtend_eq_setWidth_of_msb_false sign, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  intro j hj
  have addr : (0x10158#64 + off.signExtend 64 + BitVec.ofNat 64 j).toNat =
      0x10158 + off.toNat + j := by
    simp only [BitVec.toNat_add, offNat, BitVec.toNat_ofNat]
    change ((0x10158 + off.toNat) % 2 ^ 64 + j % 2 ^ 64) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega : 0x10158 + off.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  simp only [visible, Zp, Zall, inRegion, decide_eq_true_eq, addr]
  omega

private theorem tlsFetch {pc width raw dest off} (member : (pc, width, raw, dest, off) ∈ tlsFields) :
    Person.Program.Original.imgL.fetch pc = some (width, raw) ∧
    NoCompiler.ISA.RV64.Mixed.decodeFetched (width, raw) = some (.integer (.load .ld dest 15 off)) ∧
    ¬ Person.ConvHot.Dc.mem pc ∧ ¬ Person.ConvHot.Dq.mem pc := by
  simp only [tlsFields, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  rcases member with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    rw [Person.Program.Original.fetchL]
    decide +kernel

/-- The header route checks the exact load footprint once the scan
invariant has identified the actual TLS entry. -/
theorem tls_field_route {OS : Type} {model : Model OS}
    {chooseL chooseR : Selector OS} {osRel : OS → OS → Prop} {l r : Config OS}
    {width raw dest off}
    (member : (l.cpu.integer.pc, width, raw, dest, off) ∈ tlsFields)
    (related : SharedPhase osRel (.current l) (.current r))
    (live : l.cpu.integer.exit = none)
    (header : l.cpu.integer.reg 15 = 0x10158)
    (executableL : model.executable l.os l.cpu.integer.pc width)
    (executableR : model.executable r.os r.cpu.integer.pc width)
    (alignedLoad : aligned (ea l.cpu.integer 15 off) 8)
    {P : Perm} (left : P.le (model.permissions l.os)) (right : P.le (model.permissions r.os))
    (canRead : P.canRead (ea l.cpu.integer 15 off) 8) :
    BoundaryRule (machine model Person.Program.Original.imgL chooseL)
      (machine model Person.ConvHot.imgR chooseR) (SharedPhase osRel) (.current l) (.current r) := by
  obtain ⟨fetch, decode, conv, rq⟩ := tlsFetch member
  let loaded := l.cpu.integer.setReg dest (loadVal .ld l.cpu.integer.mem (ea l.cpu.integer 15 off))
  let u := {l.cpu with integer := loaded.setPc (l.cpu.integer.pc + width.bytes)}
  have step : NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL P l.cpu u := by
    apply NoCompiler.ISA.RV64.Mixed.Step.exec fetch decode live canRead
    change (NoCompiler.ISA.RV64.Mixed.execInteger width (.load .ld dest 15 off) l.cpu.integer).map
      (fun s => {l.cpu with integer := s}) = some u
    have align : aligned (ea l.cpu.integer 15 off) LdOp.ld.width := alignedLoad
    simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.exec, if_pos align, Option.map_some, u, loaded]
    rfl
  refine shared_hardware_rule related live (shared_fetch _ conv rq) ?_ ?_ ?_ left right step ?_
  · intro word op fetched decoded event ev
    rw [fetch] at fetched
    cases fetched
    rw [decode] at decoded
    cases decoded
    cases event with
    | wr => trivial
    | rd =>
      obtain ⟨_, _, shape, rfl⟩ := evs_rd ev
      simp only [loadBase, LdOp.width, Option.some.injEq, Prod.mk.injEq] at shape
      obtain ⟨rfl, rfl, rfl⟩ := shape
      intro j hj diff
      rw [ea, header] at diff
      exact diff.elim (tlsOffset member j hj).1 (tlsOffset member j hj).2
  · intro word fetched
    rw [fetch] at fetched
    cases fetched
    exact ⟨executableL, executableR⟩
  · intro word op fetched decoded unknown
    rw [fetch] at fetched
    cases fetched
    rw [decode] at decoded
    cases decoded
    intro h
    cases h
  · change l.cpu.integer.pc + width.bytes ≠ l.cpu.integer.pc
    cases width
    · change l.cpu.integer.pc + 2#64 ≠ l.cpu.integer.pc
      bv_omega
    · change l.cpu.integer.pc + 4#64 ≠ l.cpu.integer.pc
      bv_omega

end Person.Program.Linux
