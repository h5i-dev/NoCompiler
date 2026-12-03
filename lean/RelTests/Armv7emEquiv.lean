import RelTests.Armv7emCall
import NoCompiler.Core.Equiv

/-! Functional equivalence of the two compilations of `init_pair` in the linked Cortex-M4 and
Cortex-M7 ELFs (`fixtures/armv7em`, SHA256SUMS), through the shared `Core.Equiv` interface.

clang schedules the copy differently per CPU (both at 0x8000016, 26 bytes):

* Cortex-M4: `movw r0,#0; movt r0,#0x2000; movw r1,#8; ldrd r2,r0,[r0]; movt r1,#0x2000;
  strd r2,r0,[r1]; bx lr` — both words loaded before either is stored;
* Cortex-M7: `movw r0,#0; movw r1,#8; movt r0,#0x2000; movt r1,#0x2000; ldr r2,[r0];
  str r2,[r1]; ldr r0,[r0,#4]; str r0,[r1,#4]; bx lr` — the second load follows the first store
  (correct because `buf_src` and `buf_dst` do not overlap; this is proved, not assumed).

Proved: from the same entry state (pc 0x8000016, running, outside an IT block, `lr` a valid
Thumb return outside the function) each run, under only the permissions to read the 8 source
bytes and write the 8 destination bytes, terminates in exactly the same final state — registers
`r0`–`r2`, flags, memory and pc all equal — and `Core.equiv_of_exec` gives total equivalence
under any parent permission that covers those two regions. -/
namespace RelTests.Armv7emEquiv
open NoCompiler NoCompiler.Armv7em RelTests.Armv7emCall

set_option maxRecDepth 8192

def dom : Dom32 := [(0x8000016#32, 0x1a)]

/-- First and second source word. -/
def W1 (s : State) : Word32 := read32 s.mem src
def W2 (s : State) : Word32 := read32 s.mem (src + 4#32)

/-- The common final state. -/
def finalRegs (s : State) (x : Reg4) : Word32 :=
  if x = 0 then W2 s else if x = 1 then dst else if x = 2 then W1 s else s.regs x

def final (s : State) (r : Addr32) : State :=
  { s with regs := finalRegs s, mem := copied s.mem, pc := r }

theorem readCopy (k n : Nat) (h : k + n ≤ 8) : loans.canRead (src + BitVec.ofNat 32 k) n :=
  fun i hi => ⟨⟨src, 8⟩, by simp [loans], by
    show ((src + BitVec.ofNat 32 k + BitVec.ofNat 32 i) - src).toNat < 8
    rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel, ← BitVec.ofNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩
theorem writeCopy (k n : Nat) (h : k + n ≤ 8) : loans.canWrite (dst + BitVec.ofNat 32 k) n :=
  fun i hi => ⟨⟨dst, 8⟩, by simp [loans], by
    show ((dst + BitVec.ofNat 32 k + BitVec.ofNat 32 i) - dst).toNat < 8
    rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel, ← BitVec.ofNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩

/-- `buf_dst` does not overlap `buf_src + 4`: the M7's second load sees the original word. -/
theorem read_after_store (m : Addr32 → Byte) (v : Nat) :
    read32 (writeLE m dst v 4) (src + 4#32) = read32 m (src + 4#32) := by
  simp [read32, readLE, writeLE, src, dst]

/-! ### Cortex-M4 -/

def m1 (s : State) : State := (s.setReg 0 0#32).setPc 0x800001a#32
def m2 (s : State) : State := ((m1 s).setReg 0 src).setPc 0x800001e#32
def m3 (s : State) : State := ((m2 s).setReg 1 8#32).setPc 0x8000022#32
def m4 (s : State) : State := (((m3 s).setReg 2 (W1 s)).setReg 0 (W2 s)).setPc 0x8000026#32
def m5 (s : State) : State := ((m4 s).setReg 1 dst).setPc 0x800002a#32
def m6 (s : State) : State := ((m5 s).setMem (copied s.mem)).setPc 0x800002e#32

section
variable {prof : Profile} (s : State) (it0 : s.itState = 0#8)
include it0

theorem a1 (pc : s.pc = 0x8000016#32) :
    exec prof (.movImm 0 0#32 false false none 4) s = some (m1 s) := by
  simp +decide [exec, itIllegal, State.inITBlock, it0, Instr.feature, Profile.allowsFeature,
    Instr.width, m1, pc]
theorem a2 : exec prof (.movt 0 0x2000#16) (m1 s) = some (m2 s) := by
  simp +decide [exec, itIllegal, State.inITBlock, it0, Instr.feature, Profile.allowsFeature,
    Instr.width, m2, m1, src]
theorem a3 : exec prof (.movImm 1 8#32 false false none 4) (m2 s) = some (m3 s) := by
  simp +decide [exec, itIllegal, State.inITBlock, it0, Instr.feature, Profile.allowsFeature,
    Instr.width, m3, m2, m1]
theorem a4 : exec prof (.ldrd 2 0 0 (.off 0)) (m3 s) = some (m4 s) := by
  have z : (m3 s).itState = 0#8 := by simp [m3, m2, m1, it0]
  have ea : (m3 s).reg 0 + BitVec.ofInt 32 0 = src := by simp +decide [m3, m2, m1]
  have al : aligned32 src 4 := by unfold aligned32; rfl
  have mem : (m3 s).mem = s.mem := by simp [m3, m2, m1]
  simp only [exec, itIllegal, State.inITBlock, z, Instr.feature, Profile.allowsFeature,
    evalDualMode, ea]
  simp +decide [al, State.advanceIT, State.inITBlock, z, m4, Instr.width, mem, W1, W2]
  rfl
theorem a5 : exec prof (.movt 1 0x2000#16) (m4 s) = some (m5 s) := by
  simp +decide [exec, itIllegal, State.inITBlock, it0, Instr.feature, Profile.allowsFeature,
    Instr.width, m5, m4, m3, m2, m1, dst]
theorem a6 : exec prof (.strd 2 0 1 (.off 0)) (m5 s) = some (m6 s) := by
  have z : (m5 s).itState = 0#8 := by simp [m5, m4, m3, m2, m1, it0]
  have ea : (m5 s).reg 1 + BitVec.ofInt 32 0 = dst := by simp +decide [m5]
  have al : aligned32 dst 4 := by unfold aligned32; rfl
  have r2 : (m5 s).reg 2 = W1 s := by simp +decide [m5, m4]
  have r0 : (m5 s).reg 0 = W2 s := by simp +decide [m5, m4]
  have mem : (m5 s).mem = s.mem := by simp [m5, m4, m3, m2, m1]
  simp only [exec, itIllegal, State.inITBlock, z, Instr.feature, Profile.allowsFeature,
    evalDualMode, ea]
  simp +decide [al, State.advanceIT, State.inITBlock, z, m6, Instr.width, r2, r0, mem, copied,
    W1, W2]
  rfl
end

/-! ### Cortex-M7 -/

def n1 (s : State) : State := (s.setReg 0 0#32).setPc 0x800001a#32
def n2 (s : State) : State := ((n1 s).setReg 1 8#32).setPc 0x800001e#32
def n3 (s : State) : State := ((n2 s).setReg 0 src).setPc 0x8000022#32
def n4 (s : State) : State := ((n3 s).setReg 1 dst).setPc 0x8000026#32
def n5 (s : State) : State := ((n4 s).setReg 2 (W1 s)).setPc 0x8000028#32
def n6 (s : State) : State := ((n5 s).setMem (writeLE s.mem dst (W1 s).toNat 4)).setPc 0x800002a#32
def n7 (s : State) : State := ((n6 s).setReg 0 (W2 s)).setPc 0x800002c#32
def n8 (s : State) : State := ((n7 s).setMem (copied s.mem)).setPc 0x800002e#32

section
variable {prof : Profile} (s : State) (it0 : s.itState = 0#8)
include it0

theorem b1 (pc : s.pc = 0x8000016#32) :
    exec prof (.movImm 0 0#32 false false none 4) s = some (n1 s) := by
  simp +decide [exec, itIllegal, State.inITBlock, it0, Instr.feature, Profile.allowsFeature,
    Instr.width, n1, pc]
theorem b2 : exec prof (.movImm 1 8#32 false false none 4) (n1 s) = some (n2 s) := by
  simp +decide [exec, itIllegal, State.inITBlock, it0, Instr.feature, Profile.allowsFeature,
    Instr.width, n2, n1]
theorem b3 : exec prof (.movt 0 0x2000#16) (n2 s) = some (n3 s) := by
  simp +decide [exec, itIllegal, State.inITBlock, it0, Instr.feature, Profile.allowsFeature,
    Instr.width, n3, n2, n1, src]
theorem b4 : exec prof (.movt 1 0x2000#16) (n3 s) = some (n4 s) := by
  simp +decide [exec, itIllegal, State.inITBlock, it0, Instr.feature, Profile.allowsFeature,
    Instr.width, n4, n3, n2, n1, dst]
theorem b5 : exec prof (.ldr .w false 2 0 (.off 0) 2) (n4 s) = some (n5 s) := by
  have z : (n4 s).itState = 0#8 := by simp [n4, n3, n2, n1, it0]
  have ea : (n4 s).reg 0 + BitVec.ofInt 32 0 = src := by simp +decide [n4, n3]
  have al : aligned32 src 4 := by unfold aligned32; rfl
  have mem : (n4 s).mem = s.mem := by simp [n4, n3, n2, n1]
  simp only [exec, itIllegal, State.inITBlock, z, Instr.feature, Profile.allowsFeature,
    evalAddrMode, ea]
  simp +decide [al, State.advanceIT, State.inITBlock, z, n5, Instr.width, mem, W1, loadMemVal,
    MemWidth.bytes]
  rfl
theorem b6 : exec prof (.str .w 2 1 (.off 0) 2) (n5 s) = some (n6 s) := by
  have z : (n5 s).itState = 0#8 := by simp [n5, n4, n3, n2, n1, it0]
  have ea : (n5 s).reg 1 + BitVec.ofInt 32 0 = dst := by simp +decide [n5, n4]
  have al : aligned32 dst 4 := by unfold aligned32; rfl
  have r2 : (n5 s).reg 2 = W1 s := by simp +decide [n5]
  have mem : (n5 s).mem = s.mem := by simp [n5, n4, n3, n2, n1]
  simp only [exec, itIllegal, State.inITBlock, z, Instr.feature, Profile.allowsFeature,
    evalAddrMode, ea]
  simp +decide [al, State.advanceIT, State.inITBlock, z, n6, Instr.width, r2, mem, MemWidth.bytes]
  rfl
theorem b7 : exec prof (.ldr .w false 0 0 (.off 4) 2) (n6 s) = some (n7 s) := by
  have z : (n6 s).itState = 0#8 := by simp [n6, n5, n4, n3, n2, n1, it0]
  have ea : (n6 s).reg 0 + BitVec.ofInt 32 4 = src + 4#32 := by simp +decide [n6, n5, n4, n3]
  have al : aligned32 (src + 4#32) 4 := by unfold aligned32; rfl
  have mem : (n6 s).mem = writeLE s.mem dst (W1 s).toNat 4 := by simp [n6]
  simp only [exec, itIllegal, State.inITBlock, z, Instr.feature, Profile.allowsFeature,
    evalAddrMode, ea]
  simp +decide [al, State.advanceIT, State.inITBlock, z, n7, Instr.width, mem, W2, loadMemVal,
    MemWidth.bytes, read_after_store]
  rfl
theorem b8 : exec prof (.str .w 0 1 (.off 4) 2) (n7 s) = some (n8 s) := by
  have z : (n7 s).itState = 0#8 := by simp [n7, n6, n5, n4, n3, n2, n1, it0]
  have ea : (n7 s).reg 1 + BitVec.ofInt 32 4 = dst + 4#32 := by simp +decide [n7, n6, n5, n4]
  have al : aligned32 (dst + 4#32) 4 := by unfold aligned32; rfl
  have r0 : (n7 s).reg 0 = W2 s := by simp +decide [n7]
  have mem : (n7 s).mem = writeLE s.mem dst (W1 s).toNat 4 := by simp [n7, n6]
  simp only [exec, itIllegal, State.inITBlock, z, Instr.feature, Profile.allowsFeature,
    evalAddrMode, ea]
  simp +decide [al, State.advanceIT, State.inITBlock, z, n8, Instr.width, r0, mem, copied,
    MemWidth.bytes, W1, W2]
  rfl
end

/-! ### Both runs end in `final` -/

theorem okRd {prof : Profile} {i : Instr} {t : State} {a : Addr32} {n : Nat}
    (h : access prof i t = .rd a n) (hc : loans.canRead a n) : InstrOk prof loans i t := by
  unfold InstrOk; rw [h]; exact hc
theorem okWr {prof : Profile} {i : Instr} {t : State} {a : Addr32} {n : Nat}
    (h : access prof i t = .wr a n) (hc : loans.canWrite a n) : InstrOk prof loans i t := by
  unfold InstrOk; rw [h]; exact hc

theorem bxEnd {prof : Profile} (t : State) (r : Addr32) (z : t.itState = 0#8)
    (ret : bxWritePC (t.reg 14) = some r) : exec prof (.bx 14) t = some (t.setPc r) := by
  simp only [exec, itIllegal, State.inITBlock, z, Instr.feature, Profile.allowsFeature, ret]
  simp [State.advanceIT, State.inITBlock, z, Instr.isBranch]

theorem outside {r : Addr32} (out : ¬ dom.mem r) (t : State) : ¬ InD dom (t.setPc r) :=
  fun h => out h.1

theorem m6_end (s : State) (r : Addr32) : (m6 s).setPc r = final s r := by
  simp only [m6, m5, m4, m3, m2, m1, final, State.setPc, State.setMem, State.setReg, RelTests.Armv7emCall.n0, RelTests.Armv7emCall.n1, RelTests.Armv7emCall.n2,
    if_false]
  congr 1
  funext x
  simp only [finalRegs]
  by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> by_cases h2 : x = 2 <;> simp_all

theorem n8_end (s : State) (r : Addr32) : (n8 s).setPc r = final s r := by
  simp only [n8, n7, n6, n5, n4, n3, n2, n1, final, State.setPc, State.setMem, State.setReg,
    RelTests.Armv7emCall.n0, RelTests.Armv7emCall.n1, RelTests.Armv7emCall.n2, if_false]
  congr 1
  funext x
  simp only [finalRegs]
  by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> by_cases h2 : x = 2 <;> simp_all

theorem m3_ea (s : State) : (m3 s).reg 0 + BitVec.ofInt 32 0 = src := by
  simp +decide [m3, m2, m1]
theorem m5_ea (s : State) : (m5 s).reg 1 + BitVec.ofInt 32 0 = dst := by simp +decide [m5]

/-- The entry assumptions shared by both sides. -/
structure Pre (s : State) (r : Addr32) : Prop where
  pc : s.pc = 0x8000016#32
  live : s.halted = false
  it0 : s.itState = 0#8
  ret : bxWritePC (s.reg Reg4.lr) = some r
  out : ¬ dom.mem r

section
open CortexM4Kernels in
theorem m4Run {prof : Profile} {s : State} {r : Addr32} (h : Pre s r) :
    Exec prof image loans dom (· = final s r) s := by
  obtain ⟨pc, live, it0, ret, out⟩ := h
  have d7 : decodeRaw raw_7 = some (.movImm 0 0#32 false false none 4) := by decide +kernel
  have d8 : decodeRaw raw_8 = some (.movt 0 0x2000#16) := by decide +kernel
  have d9 : decodeRaw raw_9 = some (.movImm 1 8#32 false false none 4) := by decide +kernel
  have d10 : decodeRaw raw_10 = some (.ldrd 2 0 0 (.off 0)) := by decide +kernel
  have d11 : decodeRaw raw_11 = some (.movt 1 0x2000#16) := by decide +kernel
  have d12 : decodeRaw raw_12 = some (.strd 2 0 1 (.off 0)) := by decide +kernel
  have d13 : decodeRaw raw_13 = some (.bx 14) := by decide +kernel
  have z1 : (m1 s).itState = 0#8 := by simp [m1, it0]
  have z2 : (m2 s).itState = 0#8 := by simp [m2, m1, it0]
  have z3 : (m3 s).itState = 0#8 := by simp [m3, m2, m1, it0]
  have z4 : (m4 s).itState = 0#8 := by simp [m4, m3, m2, m1, it0]
  have z5 : (m5 s).itState = 0#8 := by simp [m5, m4, m3, m2, m1, it0]
  have z6 : (m6 s).itState = 0#8 := by simp [m6, m5, m4, m3, m2, m1, it0]
  have l (t : State) (ht : t.halted = s.halted) : t.halted = false := ht.trans live
  have acc10 : access prof (.ldrd 2 0 0 (.off 0)) (m3 s) = .rd src 8 := by
    have ea : (m3 s).reg 0 + BitVec.ofInt 32 0 = src := m3_ea s
    have ea0 : (m3 s).reg 0 = src := by simpa using m3_ea s
    simp [access, Instr.feature, Profile.allowsFeature, State.inITBlock, z3, evalDualMode, ea0]
  have acc12 : access prof (.strd 2 0 1 (.off 0)) (m5 s) = .wr dst 8 := by
    have ea : (m5 s).reg 1 + BitVec.ofInt 32 0 = dst := m5_ea s
    have ea0 : (m5 s).reg 1 = dst := by simpa using m5_ea s
    simp [access, Instr.feature, Profile.allowsFeature, State.inITBlock, z5, evalDualMode, ea0]
  have r14 : (m6 s).reg 14 = s.reg Reg4.lr := by simp +decide [m6, m5, m4, m3, m2, m1]; rfl
  have hb := imageBinds
  refine run (bound_7 hb) d7 pc (by decide) live (pureOk it0 rfl rfl) (a1 s it0 pc) <|
    run (bound_8 hb) d8 rfl (by decide) (l _ (by simp [m1])) (pureOk z1 rfl rfl) (a2 s it0) <|
    run (bound_9 hb) d9 rfl (by decide) (l _ (by simp [m2, m1])) (pureOk z2 rfl rfl) (a3 s it0) <|
    run (bound_10 hb) d10 rfl (by decide) (l _ (by simp [m3, m2, m1]))
      (okRd acc10 loans_read) (a4 s it0) <|
    run (bound_11 hb) d11 rfl (by decide) (l _ (by simp [m4, m3, m2, m1])) (pureOk z4 rfl rfl)
      (a5 s it0) <|
    run (bound_12 hb) d12 rfl (by decide) (l _ (by simp [m5, m4, m3, m2, m1]))
      (okWr acc12 loans_write) (a6 s it0) <|
    run (bound_13 hb) d13 rfl (by decide) (l _ (by simp [m6, m5, m4, m3, m2, m1]))
      (pureOk z6 rfl rfl) (bxEnd _ r z6 (r14 ▸ ret)) <|
    .done ⟨outside out _, m6_end s r⟩
end

theorem n4_r0 (s : State) : (n4 s).reg 0 = src := by simp +decide [n4, n3]
theorem n5_r1 (s : State) : (n5 s).reg 1 = dst := by simp +decide [n5, n4]
theorem n6_r0 (s : State) : (n6 s).reg 0 = src := by simp +decide [n6, n5, n4, n3]
theorem n7_r1 (s : State) : (n7 s).reg 1 = dst := by simp +decide [n7, n6, n5, n4]

section
open CortexM7Kernels in
theorem m7Run {prof : Profile} {s : State} {r : Addr32} (h : Pre s r) :
    Exec prof image loans dom (· = final s r) s := by
  obtain ⟨pc, live, it0, ret, out⟩ := h
  have d7 : decodeRaw raw_7 = some (.movImm 0 0#32 false false none 4) := by decide +kernel
  have d8 : decodeRaw raw_8 = some (.movImm 1 8#32 false false none 4) := by decide +kernel
  have d9 : decodeRaw raw_9 = some (.movt 0 0x2000#16) := by decide +kernel
  have d10 : decodeRaw raw_10 = some (.movt 1 0x2000#16) := by decide +kernel
  have d11 : decodeRaw raw_11 = some (.ldr .w false 2 0 (.off 0) 2) := by decide +kernel
  have d12 : decodeRaw raw_12 = some (.str .w 2 1 (.off 0) 2) := by decide +kernel
  have d13 : decodeRaw raw_13 = some (.ldr .w false 0 0 (.off 4) 2) := by decide +kernel
  have d14 : decodeRaw raw_14 = some (.str .w 0 1 (.off 4) 2) := by decide +kernel
  have d15 : decodeRaw raw_15 = some (.bx 14) := by decide +kernel
  have z1 : (n1 s).itState = 0#8 := by simp [n1, it0]
  have z2 : (n2 s).itState = 0#8 := by simp [n2, n1, it0]
  have z3 : (n3 s).itState = 0#8 := by simp [n3, n2, n1, it0]
  have z4 : (n4 s).itState = 0#8 := by simp [n4, n3, n2, n1, it0]
  have z5 : (n5 s).itState = 0#8 := by simp [n5, n4, n3, n2, n1, it0]
  have z6 : (n6 s).itState = 0#8 := by simp [n6, n5, n4, n3, n2, n1, it0]
  have z7 : (n7 s).itState = 0#8 := by simp [n7, n6, n5, n4, n3, n2, n1, it0]
  have z8 : (n8 s).itState = 0#8 := by simp [n8, n7, n6, n5, n4, n3, n2, n1, it0]
  have l (t : State) (ht : t.halted = s.halted) : t.halted = false := ht.trans live
  have acc11 : access prof (.ldr .w false 2 0 (.off 0) 2) (n4 s) = .rd src 4 := by
    simp [access, Instr.feature, Profile.allowsFeature, State.inITBlock, z4, evalAddrMode,
      n4_r0, MemWidth.bytes]
  have acc12 : access prof (.str .w 2 1 (.off 0) 2) (n5 s) = .wr dst 4 := by
    simp [access, Instr.feature, Profile.allowsFeature, State.inITBlock, z5, evalAddrMode,
      n5_r1, MemWidth.bytes]
  have acc13 : access prof (.ldr .w false 0 0 (.off 4) 2) (n6 s) = .rd (src + 4#32) 4 := by
    simp [access, Instr.feature, Profile.allowsFeature, State.inITBlock, z6, evalAddrMode,
      n6_r0, MemWidth.bytes]
  have acc14 : access prof (.str .w 0 1 (.off 4) 2) (n7 s) = .wr (dst + 4#32) 4 := by
    simp [access, Instr.feature, Profile.allowsFeature, State.inITBlock, z7, evalAddrMode,
      n7_r1, MemWidth.bytes]
  have r14 : (n8 s).reg 14 = s.reg Reg4.lr := by simp +decide [n8, n7, n6, n5, n4, n3, n2, n1]; rfl
  have hb := imageBinds
  refine run (bound_7 hb) d7 pc (by decide) live (pureOk it0 rfl rfl) (b1 s it0 pc) <|
    run (bound_8 hb) d8 rfl (by decide) (l _ (by simp [n1])) (pureOk z1 rfl rfl) (b2 s it0) <|
    run (bound_9 hb) d9 rfl (by decide) (l _ (by simp [n2, n1])) (pureOk z2 rfl rfl) (b3 s it0) <|
    run (bound_10 hb) d10 rfl (by decide) (l _ (by simp [n3, n2, n1])) (pureOk z3 rfl rfl)
      (b4 s it0) <|
    run (bound_11 hb) d11 rfl (by decide) (l _ (by simp [n4, n3, n2, n1]))
      (okRd acc11 (by simpa using readCopy 0 4 (by omega))) (b5 s it0) <|
    run (bound_12 hb) d12 rfl (by decide) (l _ (by simp [n5, n4, n3, n2, n1]))
      (okWr acc12 (by simpa using writeCopy 0 4 (by omega))) (b6 s it0) <|
    run (bound_13 hb) d13 rfl (by decide) (l _ (by simp [n6, n5, n4, n3, n2, n1]))
      (okRd acc13 (readCopy 4 4 (by omega))) (b7 s it0) <|
    run (bound_14 hb) d14 rfl (by decide) (l _ (by simp [n7, n6, n5, n4, n3, n2, n1]))
      (okWr acc14 (writeCopy 4 4 (by omega))) (b8 s it0) <|
    run (bound_15 hb) d15 rfl (by decide) (l _ (by simp [n8, n7, n6, n5, n4, n3, n2, n1]))
      (pureOk z8 rfl rfl) (bxEnd _ r z8 (r14 ▸ ret)) <|
    .done ⟨outside out _, n8_end s r⟩
end

/-! ### Equivalence through `Core.Equiv` -/

/-- Any parent permission covering the two buffers: both compilations end in the same state. -/
theorem initPair_partialEquiv {prof : Profile} {P : Perm32} (r : Addr32) :
    Core.PartialEquiv (Step prof CortexM4Kernels.image P) (InD dom)
      (Step prof CortexM7Kernels.image P) (InD dom) id id (Pre · r) (fun _ sL sR => sL = sR) :=
  fun s sL sR pre hL hR => by
    have eL := Core.Exec.run_all (step := Step prof CortexM4Kernels.image P)
      (step' := Step prof CortexM4Kernels.image loans) (inD := InD dom)
      (fun _ _ _ h1 h2 => Step.restrict h1 h2) (m4Run (prof := prof) pre) sL hL
    have eR := Core.Exec.run_all (step := Step prof CortexM7Kernels.image P)
      (step' := Step prof CortexM7Kernels.image loans) (inD := InD dom)
      (fun _ _ _ h1 h2 => Step.restrict h1 h2) (m7Run (prof := prof) pre) sR hR
    exact eL.trans eR.symm

/-- Total equivalence (`Core.equiv_of_exec`): under a parent permission covering the two
    buffers, both runs exist, every run of either compilation ends in `final s r`, and every
    pair of runs ends in the same state. -/
theorem initPair_equiv {prof : Profile} {P : Perm32} (le : loans.le P) (s : State) (r : Addr32)
    (pre : Pre s r) :
    (∃ sL sR, Core.Run (Step prof CortexM4Kernels.image P) (InD dom) s sL ∧
      Core.Run (Step prof CortexM7Kernels.image P) (InD dom) s sR) ∧
    (∀ sL, Core.Run (Step prof CortexM4Kernels.image P) (InD dom) s sL → sL = final s r) ∧
    (∀ sR, Core.Run (Step prof CortexM7Kernels.image P) (InD dom) s sR → sR = final s r) ∧
    (∀ sL sR, Core.Run (Step prof CortexM4Kernels.image P) (InD dom) s sL →
      Core.Run (Step prof CortexM7Kernels.image P) (InD dom) s sR → sL = sR) :=
  Core.equiv_of_exec (stepL := Step prof CortexM4Kernels.image P)
    (stepL' := Step prof CortexM4Kernels.image loans) (stepR := Step prof CortexM7Kernels.image P)
    (stepR' := Step prof CortexM7Kernels.image loans) (inL := InD dom) (inR := InD dom)
    (obs := fun _ sL sR => sL = sR) (pre := (Pre · r)) (enterL := id) (enterR := id) (QL := fun s v => v = final s r)
    (QR := fun s v => v = final s r)
    (fun _ _ h => Step.mono le h) (fun _ _ _ h1 h2 => Step.restrict h1 h2)
    (fun _ _ h => Step.mono le h) (fun _ _ _ h1 h2 => Step.restrict h1 h2)
    (initPair_partialEquiv (prof := prof) (P := P) r) s (m4Run pre) (m7Run pre) pre

/-! ### Negative: the observation is not trivial -/

/-- If the M7 order had loaded the second word *after* storing into an overlapping location,
    the values would differ: a store to `src + 4` is visible to the second load. -/
example : ∃ m : Addr32 → Byte, read32 (writeLE m (src + 4#32) 1 4) (src + 4#32) ≠
    read32 m (src + 4#32) :=
  ⟨fun _ => 0, by decide⟩

#print axioms initPair_equiv

end RelTests.Armv7emEquiv
