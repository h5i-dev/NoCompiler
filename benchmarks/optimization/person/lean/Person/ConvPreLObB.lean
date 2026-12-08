import Person.ConvPreLEnd
namespace Person.ConvReorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder
theorem preL_regs : headCE.regsL.all (fun q => eqUnder decP 4 preLE.2.1
    (substUsing thE muE q.2) (get preLE.1 q.1)) = true := by native_decide
theorem preL_mem : memEq Lowered.isa (eqUnder decP 4 preLE.2.1) none
    (substUsing thE muE headCE.memL) preLE.1.mem = true := by native_decide
end Person.ConvReorder
