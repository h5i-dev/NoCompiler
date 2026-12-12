import NoCompiler.ISA.RV64.Model.Step
import Std.Tactic.BVDecide
open NoCompiler.ISA.RV64

/-!
# Linking an RV64 relocatable object's `R_RISCV_CALL` pairs

A relocatable object assembled without the C extension and without linker relaxation
(`.option norvc`, `.option norelax`, e.g. benchmarks/optimization/person/conv/scripts/build-obj.sh) is a
word array whose only link-time fields are its `R_RISCV_CALL` (`call`/`tail`) `auipc`+`jalr`
pairs: the linker writes `hi20` of the displacement `target - pc` into the `auipc`'s bits 31:12 and
`lo12` into the `jalr`'s bits 31:20 (`fixAuipc`, `fixJalr`). `link o base addr` is the code the
linker produces with the section at `base` and symbol `j` at `addr j` (pc-relative calls inside
the section are resolved by the assembler and are part of `o.words`).

- `link_words_congr`: the linked words depend only on the displacements `addr j - base` of the
  referenced symbols. A proof about the code linked at one layout is about every layout with the
  same displacements, word for word.
- `callPair_exec`: the linked pair, executed at `pc` with displacement `d` (`|d|` below
  `2^31 - 2^11`), writes `pc + 8` to the `jalr`'s `rd` and jumps to `pc + d`; the `auipc`'s
  scratch register holds `pc + hi20 d * 2^12`.
-/
namespace NoCompiler.Deployment.Link.RV64Object
open NoCompiler

/-- `hi20` of an `R_RISCV_CALL` displacement (rounded for the signed `lo12`). -/
def hi20 (d : BitVec 32) : BitVec 20 := (d + 0x800#32).extractLsb' 12 20

/-- `lo12` of an `R_RISCV_CALL` displacement. -/
def lo12 (d : BitVec 32) : BitVec 12 := d.extractLsb' 0 12

/-- The `auipc` of the pair with its immediate field set to `hi20 d`. -/
def fixAuipc (w d : BitVec 32) : BitVec 32 := (w &&& 0xfff#32) ||| ((hi20 d).setWidth 32 <<< 12)

/-- The `jalr` of the pair with its immediate field set to `lo12 d`. -/
def fixJalr (w d : BitVec 32) : BitVec 32 := (w &&& 0xfffff#32) ||| ((lo12 d).setWidth 32 <<< 20)

/-- A relocatable `.text` section: its words (relocated fields as assembled, zero) and its
    `R_RISCV_CALL` relocations, `(k, j)`: the pair at words `k`, `k + 1` (byte offset `4 k`)
    references symbol `j`. -/
structure Obj where
  words : Array (BitVec 32)
  calls : List (Nat × Nat)

/-- The displacement of call `(k, j)` with the section at `base`. -/
def callDelta (base : Word) (addr : Nat → Word) (k j : Nat) : BitVec 32 :=
  (addr j - (base + BitVec.ofNat 64 (4 * k))).setWidth 32

/-- Fix the pair at words `k`, `k + 1` for displacement `d`. -/
def fixCall (ws : Array (BitVec 32)) (d : BitVec 32) (k : Nat) : Array (BitVec 32) :=
  (ws.modify k (fixAuipc · d)).modify (k + 1) (fixJalr · d)

/-- The linked words, the section at `base` and symbol `j` at `addr j`. -/
def linkWords (o : Obj) (base : Word) (addr : Nat → Word) : Array (BitVec 32) :=
  o.calls.foldl (fun ws p => fixCall ws (callDelta base addr p.1 p.2) p.1) o.words

/-- The linked code. -/
def link (o : Obj) (base : Word) (addr : Nat → Word) : Code := ⟨base, linkWords o base addr⟩

theorem callDelta_congr {base base' : Word} {addr addr' : Nat → Word} {k j : Nat}
    (h : addr j - base = addr' j - base') : callDelta base addr k j = callDelta base' addr' k j := by
  unfold callDelta
  congr 1
  have e1 : addr j - (base + BitVec.ofNat 64 (4 * k)) = addr j - base - BitVec.ofNat 64 (4 * k) := by
    bv_omega
  have e2 : addr' j - (base' + BitVec.ofNat 64 (4 * k)) =
      addr' j - base' - BitVec.ofNat 64 (4 * k) := by bv_omega
  rw [e1, e2, h]

theorem foldl_congr {base base' : Word} {addr addr' : Nat → Word} (calls : List (Nat × Nat)) :
    ∀ (ws : Array (BitVec 32)), (∀ p ∈ calls, addr p.2 - base = addr' p.2 - base') →
      calls.foldl (fun ws p => fixCall ws (callDelta base addr p.1 p.2) p.1) ws =
        calls.foldl (fun ws p => fixCall ws (callDelta base' addr' p.1 p.2) p.1) ws := by
  induction calls with
  | nil => intro _ _; simp only [List.foldl_nil]
  | cons p ps ih =>
    intro ws h
    simp only [List.foldl_cons]
    rw [callDelta_congr (h p (List.mem_cons_self ..))]
    exact ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- **The linked words depend only on the displacements of the referenced symbols.** -/
theorem link_words_congr (o : Obj) {base base' : Word} {addr addr' : Nat → Word}
    (h : ∀ p ∈ o.calls, addr p.2 - base = addr' p.2 - base') :
    linkWords o base addr = linkWords o base' addr' :=
  foldl_congr o.calls o.words h

/-- The pair's two immediates add up to the displacement. -/
theorem hi_lo (d : BitVec 32) (h : d.slt 0x7ffff800#32) :
    ((hi20 d).setWidth 32 <<< 12).signExtend 64 + (lo12 d).signExtend 64 = d.signExtend 64 := by
  unfold hi20 lo12
  bv_decide

/-- **The linked pair**: `auipc rt, hi20 d` at `pc`, then `jalr rd, lo12 d(rt)`: `rt` holds
    `pc + hi20 d · 2^12`, `rd` gets `pc + 8`, and the pc becomes `pc + d` (when 4-aligned). -/
theorem callPair_exec (s : State) {rt rd : Reg} (hrt : rt ≠ 0) (d : BitVec 32)
    (h : d.slt 0x7ffff800#32) :
    let s1 := (s.setReg rt (s.pc + ((hi20 d).setWidth 32 <<< 12).signExtend 64)).setPc (s.pc + 4)
    exec (.auipc rt (hi20 d)) s = some s1 ∧
      exec (.jalr rd rt (lo12 d)) s1 =
        jumpTo (s1.setReg rd (s.pc + 4 + 4)) ((s.pc + d.signExtend 64) &&& ~~~1) := by
  refine ⟨by simp only [NoCompiler.ISA.RV64.exec], ?_⟩
  have hreg : ((s.setReg rt (s.pc + ((hi20 d).setWidth 32 <<< 12).signExtend 64)).setPc
      (s.pc + 4)).reg rt = s.pc + ((hi20 d).setWidth 32 <<< 12).signExtend 64 := by
    simp [NoCompiler.ISA.RV64.State.reg, NoCompiler.ISA.RV64.State.setReg, NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.upd, hrt]
  simp only [exec, NoCompiler.ISA.RV64.State.setPc] at hreg ⊢
  rw [hreg, ← hi_lo d h, ← BitVec.add_assoc]

end NoCompiler.Deployment.Link.RV64Object
