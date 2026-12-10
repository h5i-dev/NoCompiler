import Person.Fast.DataL
set_option maxRecDepth 200000
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.Fast.L
def smtRows : TabN := replayFacts.filter fun e => !(decOk Path.lookup [e]) && !(rewriteCheck e) && !(polyRewriteCheck e)
#eval [274, 275, 276, 277, 278, 279, 280, 281, 282, 718, 719, 721, 722, 726].map fun i => (i, (smtRows[i]?.map fun e => (e.1.map fun p => Tm.short p.1, Tm.short e.2.1)))
