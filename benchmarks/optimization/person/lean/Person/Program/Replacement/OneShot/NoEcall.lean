import Person.Generated.Scan.Hyps
import Person.Program.Replacement.HotMain
import Person.Program.Replacement.HotFalseGenerated
import NoCompiler.Rel.Replacement.Mixed.Patch.OutOfPlace

/-!
# No `ecall` in the original's bytes at the patched domains (`hno`)

`Dch = Dc ++ Dq`: conv's first word, the new segment's addresses (in the original image) and
requant. Each is a kernel scan of the original image; odd pcs fetch nothing.
-/
namespace Person.Program.Replacement.OneShot.NoEcall
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixedElf
open Person.Program.Original (imgL getL)
open Person.ConvHot (Dc Dq)
open Person.ConvHot (Dch)

theorem jump_scan : scan2 (noEcall (fetchG getL 0x8341c)) 0x8d3e8 2 = true := by decide +kernel

theorem seg_scan : scan2 (noEcall (fetchG getL 0x8341c)) 0x10e000 0x312 = true := by
  decide +kernel

theorem hno : ∀ pc, Dch.mem pc → noEcall imgL.fetch pc = true := by
  intro pc hD
  rw [Person.Program.Original.fetchL]
  simp only [Dch, Dc, NoCompiler.Rel.ReplaceMixedOutOfPlace.dom_mem_append] at hD
  have hodd := fun (q : Word) (ha : ¬ aligned q 2) => noEcall_fetchG_odd (g := getL)
    (base := 0x8341c) ha
  rcases hD with hD | hD
  · have : Shared.Dom.mem ([(0x8d3e8, 4)] ++ [(0x10e000, 0x624)] : Shared.Dom 64) pc := hD
    rcases NoCompiler.Rel.ReplaceMixedOutOfPlace.dom_mem_append.mp this with h | h
    · exact scan2_region jump_scan (by decide) (by decide) hodd pc h
    · exact scan2_region seg_scan (by decide) (by decide) hodd pc h
  · rw [Person.Program.Replacement.HotFalseGenerated.dq_eq] at hD
    exact scan2_region Person.Generated.Scan.Hyps.noEcall_scan (by decide) (by decide) hodd pc hD

end Person.Program.Replacement.OneShot.NoEcall
