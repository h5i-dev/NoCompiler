import Person.Nest.BaseL
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.ConvNest
-- the fixed cost without exploration: the static part only (compilation of the image and spec)
theorem costStatic : SL.static = true := by native_decide
