import Person.Fast.DataLD
set_option maxRecDepth 200000
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.Fast.LD
def pool : TabN := replayFacts ++ replayMapChecks.flatMap Prod.snd ++ replayMapUpdates.flatMap Prod.snd ++ replaySumTransitions.flatMap Prod.snd
def smtRows : TabN := pool.filter fun e => !(decOk Path.lookup [e]) && !(rewriteCheck e) && !(polyRewriteCheck e)
#eval IO.FS.writeFile "/tmp/claude-1000/s/880916829216/scratchpad/rowsLD.q" (rowQueries smtRows)
