import NoCompiler.Deployment.RV64.Address.Basic

namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Rel
open NoCompiler.ISA.RV64.Mixed (Image Width Operation decodeFetched)

/-- The certificate for an upper immediate consumed and overwritten by an adjacent indirect jump. -/
structure UpperJumpFlow where
  upperPc : Word
  jumpPc : Word
  reg : Reg
  upperValue : Word
  target : Word
  link : Word

def UpperJumpFlow.check (fetch : Word → Option (Width × BitVec 32)) (flow : UpperJumpFlow) : Bool :=
  (pairJump fetch flow.upperPc == some (flow.jumpPc, flow.target)) &&
  (match (fetch flow.upperPc).bind decodeFetched with
    | some (.integer i) => upperOf flow.upperPc i == some (flow.reg, flow.upperValue)
    | _ => false) &&
  (match fetch flow.jumpPc with
    | some raw =>
      match decodeFetched raw with
      | some (.integer (.jalr rd rs _)) =>
        rd == flow.reg && rs == flow.reg && rd != 0 && flow.jumpPc + raw.1.bytes == flow.link
      | _ => false
    | none => false)

/-- The two checked instructions transfer to the recorded target and overwrite the register
that held the upper immediate with the link address. -/
theorem UpperJumpFlow.sound {img : Image} {P : Perm} {flow : UpperJumpFlow}
    (checked : flow.check img.fetch = true) {a b c : NoCompiler.ISA.RV64.Mixed.State}
    (ha : a.integer.pc = flow.upperPc) (first : NoCompiler.ISA.RV64.Mixed.Step img P a b)
    (second : NoCompiler.ISA.RV64.Mixed.Step img P b c) :
    b.integer.pc = flow.jumpPc ∧ c.integer.pc = flow.target ∧ c.integer.reg flow.reg = flow.link := by
  simp only [UpperJumpFlow.check, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨hpair, _⟩, hlink⟩ := checked
  rw [← ha] at hpair
  obtain ⟨hb, hc⟩ := pairJump_sound hpair first second
  refine ⟨hb, hc, ?_⟩
  obtain ⟨raw, op, hf, hd, _allowed, hrun⟩ := step_inv second
  simp only [← hb, hf, hd] at hlink
  cases op <;> try simp at hlink
  rename_i i
  cases i <;> try simp at hlink
  obtain ⟨⟨⟨rfl, _⟩, hn⟩, hwidth⟩ := hlink
  obtain ⟨u, run, he⟩ := Option.map_eq_some_iff.mp hrun
  rw [← he]
  exact ((execInteger_jalr run).2 hn).trans hwidth

end NoCompiler.Deployment.RV64
