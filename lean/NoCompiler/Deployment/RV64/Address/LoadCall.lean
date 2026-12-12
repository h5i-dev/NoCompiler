import NoCompiler.Deployment.RV64.Entry
import NoCompiler.ISA.RV64.Model.Mem
open NoCompiler.ISA.RV64

namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Rel
open NoCompiler.ISA.RV64.Mixed (Image Width decodeFetched)

private def instrAt (fetch : Word → Option (Width × BitVec 32)) (pc : Word) : Option Instr := do
  let raw ← fetch pc
  match decodeFetched raw with
  | some (.integer i) => some i
  | _ => none

private theorem exec_at {img : Image} {Q : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State} {i : Instr}
    (bound : instrAt img.fetch s.integer.pc = some i) (step : NoCompiler.ISA.RV64.Mixed.Step img Q s t) :
    ∃ w, NoCompiler.ISA.RV64.Mixed.execInteger w i s.integer = some t.integer := by
  obtain ⟨raw, op, hf, hd, _allowed, run⟩ := step_inv step
  simp only [instrAt, hf] at bound
  cases op <;> simp [hd] at bound
  subst i
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp run
  exact ⟨raw.1, hu⟩

/-- The data dependency of a register call on an earlier 64-bit load. The intermediate
instructions are allowed to branch, but each executed one must preserve the call register. -/
structure LoadCallFlow where
  loadPc : Word
  between : List Word
  callPc : Word
  base : Reg
  off : BitVec 12
  reg : Reg

private def preserves (r : Reg) (fetch : Word → Option (Width × BitVec 32)) (pc : Word) : Bool :=
  match instrAt fetch pc with
  | some i => rdOf i != some r
  | none => false

def LoadCallFlow.check (flow : LoadCallFlow) (fetch : Word → Option (Width × BitVec 32)) : Bool :=
  (flow.reg != 0 && instrAt fetch flow.loadPc == some (.load .ld flow.reg flow.base flow.off)) &&
  flow.between.all (preserves flow.reg fetch) &&
  instrAt fetch flow.callPc == some (.jalr Reg.ra flow.reg 0)

private theorem preserves_sound {img : Image} {Q : Perm} {r : Reg} {b c : NoCompiler.ISA.RV64.Mixed.State}
    (h : preserves r img.fetch b.integer.pc = true)
    (step : NoCompiler.ISA.RV64.Mixed.Step img Q b c) : c.integer.reg r = b.integer.reg r := by
  cases hdec : instrAt img.fetch b.integer.pc with
  | none => simp [preserves, hdec] at h
  | some i =>
    obtain ⟨_, hi⟩ := exec_at hdec step
    exact execInteger_reg hi (by simpa [preserves, hdec] using h)

/-- Reduce the actual target to the bytes read at the earlier load. This says nothing about which
object the original run supplies at the load base, or what that object's field contains. -/
theorem LoadCallFlow.target {img : Image} {Q : Perm} {flow : LoadCallFlow}
    (checked : flow.check img.fetch = true) {a b c d : NoCompiler.ISA.RV64.Mixed.State}
    (ha : a.integer.pc = flow.loadPc) (hc : c.integer.pc = flow.callPc)
    (load : NoCompiler.ISA.RV64.Mixed.Step img Q a b)
    (middle : Core.Steps (NoCompiler.ISA.RV64.Mixed.Step img Q) (fun t => t.integer.pc ∈ flow.between) b c)
    (call : NoCompiler.ISA.RV64.Mixed.Step img Q c d) :
    d.integer.pc = read64 a.integer.mem (ea a.integer flow.base flow.off) &&& ~~~1 := by
  simp only [LoadCallFlow.check, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at checked
  obtain ⟨⟨⟨hn, hl⟩, hm⟩, hj⟩ := checked
  obtain ⟨w, run⟩ := exec_at (ha.symm ▸ hl) load
  have hb : b.integer.reg flow.reg = read64 a.integer.mem (ea a.integer flow.base flow.off) := by
    have hreg : flow.reg ≠ 0 := hn
    by_cases ha' : aligned (ea a.integer flow.base flow.off) LdOp.ld.width
    · simp only [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.ISA.RV64.exec, ite_eq_left ha', Option.map_some,
        Option.some.injEq] at run
      rw [← run]
      simp only [setPc_reg, NoCompiler.ISA.RV64.State.reg_setReg_same _ _ _ hreg, loadVal]
    · simp [NoCompiler.ISA.RV64.Mixed.execInteger, NoCompiler.ISA.RV64.exec, ha'] at run
  have hc' : c.integer.reg flow.reg = read64 a.integer.mem (ea a.integer flow.base flow.off) :=
    steps_inv (Q := fun t => t.integer.reg flow.reg = read64 a.integer.mem (ea a.integer flow.base flow.off))
      middle hb fun u v _ hu step agree => (preserves_sound (List.all_eq_true.mp hm _ hu) step).trans agree
  obtain ⟨_, jump⟩ := exec_at (hc.symm ▸ hj) call
  rw [(execInteger_jalr jump).1, hc']
  change (read64 _ _ + 0#64) &&& ~~~1 = _
  rw [BitVec.add_zero]

end NoCompiler.Deployment.RV64
