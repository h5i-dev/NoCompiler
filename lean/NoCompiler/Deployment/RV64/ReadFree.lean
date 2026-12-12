import NoCompiler.Deployment.RV64.Miss

namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.ISA.RV64.Mixed (Image Width decodeFetched)

/-- The fetched instruction emits no modeled hardware data read. -/
def noDataRead (fetch : Word → Option (Width × BitVec 32)) (pc : Word) : Bool :=
  match (fetch pc).bind decodeFetched with
  | some op => (loadBase op).isNone
  | none => true

/-- A region with read-free instructions on its reached program counters can be omitted from the
whole-program read-separation premise. -/
theorem missHypM_of_readFree {E : SysEnv} {img : Image} {P D : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State}
    {Z : Word → Prop} (outside : MissHypM E img P s0 D Z)
    (inside : ∀ l, ReachedM E img P s0 l → inP P l → D.mem l.integer.pc →
      noDataRead img.fetch l.integer.pc = true) : MissHypM E img P s0 [] Z := by
  intro l hr hp _ raw op hf hd e he
  by_cases hm : D.mem l.integer.pc
  · cases e with
    | wr => trivial
    | rd a n =>
      obtain ⟨r, o, hbase, _⟩ := evs_rd he
      have hn := inside l hr hp hm
      simp [noDataRead, hf, hd, hbase] at hn
  · exact outside l hr hp hm raw op hf hd e he

end NoCompiler.Deployment.RV64
