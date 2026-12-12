import NoCompiler.Deployment.RV64.Liveness.DeadStackScan
open NoCompiler.ISA.RV64.Rel

namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Rel
open NoCompiler.ISA.RV64.Mixed (Image Width decodeFetched)

def spAlignOk (fetch : Word → Option (Width × BitVec 32)) (pc : Word) : Bool :=
  match ((fetch pc).bind decodeFetched).bind spStep with
  | some d => decide (aligned d 16)
  | none => false

theorem spAlignOk_sound {img : Image} {P : Perm} {b c : NoCompiler.ISA.RV64.Mixed.State}
    (ok : spAlignOk img.fetch b.integer.pc = true) (step : NoCompiler.ISA.RV64.Mixed.Step img P b c)
    (hb : aligned (b.integer.reg Reg.sp) 16) : aligned (c.integer.reg Reg.sp) 16 := by
  obtain ⟨raw, op, hf, hd, _, run⟩ := step_inv step
  simp only [spAlignOk, hf, Option.bind_some, hd] at ok
  cases hsp : spStep op with
  | none => simp [hsp] at ok
  | some d =>
    have ha : aligned d 16 := by simpa [hsp] using ok
    rw [spStep_sound run hsp]
    simp only [aligned, BitVec.toNat_add] at *
    omega

/-- Aligned SP is preserved by a run whose intermediate instructions pass the stack-delta check. -/
theorem spAlign_of_steps {img : Image} {P : Perm} {inside : NoCompiler.ISA.RV64.Mixed.State → Prop}
    {start finish : NoCompiler.ISA.RV64.Mixed.State}
    (safe : ∀ s, inside s → spAlignOk img.fetch s.integer.pc = true)
    (startAligned : aligned (start.integer.reg Reg.sp) 16)
    (steps : Core.Steps (NoCompiler.ISA.RV64.Mixed.Step img P) inside start finish) :
    aligned (finish.integer.reg Reg.sp) 16 :=
  steps_inv (Q := fun s => aligned (s.integer.reg Reg.sp) 16) steps startAligned fun s _ _ hi st ha => spAlignOk_sound (safe s hi) st ha

end NoCompiler.Deployment.RV64
