import Person.Nest.CKRE
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.LevelDec
theorem ckr_A : (SR.C.wf && !SR.C.retL && SR.C.pcR == SR.C.pcL && SR.C.regsR == SR.C.regsL && SR.C.slotsR == SR.C.slotsL && SR.C.memRight == none && !SR.C.baseC && !SR.C.baseR && SR.rank.regsOk true && SR.N.regsOk true && SR.cells.all (AExp.regsOk false) && SR.exit != SR.h && (stores SR.start.mem).all (fun p => inZoneH Lowered.isa SR.wz SR.wzh p.1 p.2) && runsR.isSome && endsR.all (fun o => o.1.pc == some SR.h || o.1.pc == some SR.exit)) = true := by native_decide
end Person.ConvNest
