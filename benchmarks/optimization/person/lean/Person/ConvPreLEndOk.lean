import Person.ConvPreLEnd

/-! L's prelude, its one explored end's `endOk` (one exploration, all obligations). -/
namespace Person.ConvReorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder

theorem preL_end0 : (preLB.runs Lowered.isa decP Person.ConvCodes.cLc Person.ConvHotGen.Elf.Drc).bind
    (fun l => l[0]?.map (preLB.endOk Lowered.isa decP)) = some true := by native_decide

end Person.ConvReorder
