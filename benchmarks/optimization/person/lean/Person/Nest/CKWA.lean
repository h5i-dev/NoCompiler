import Person.Nest.CKWE
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.LevelDec
theorem ckw_A : (SL.C.wf && !SL.C.retL && SL.C.pcR == SL.C.pcL && SL.C.regsR == SL.C.regsL && SL.C.slotsR == SL.C.slotsL && SL.C.memRight == none && !SL.C.baseC && !SL.C.baseR && SL.rank.regsOk true && SL.N.regsOk true && SL.cells.all (AExp.regsOk false) && SL.exit != SL.h && (stores SL.start.mem).all (fun p => inZoneH Lowered.isa SL.wz SL.wzh p.1 p.2) && runsL.isSome && endsL.all (fun o => o.1.pc == some SL.h || o.1.pc == some SL.exit)) = true := by native_decide
end Person.ConvNest
