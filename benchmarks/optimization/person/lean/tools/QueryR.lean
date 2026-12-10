import Person.Fast.DataR
set_option maxRecDepth 200000
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.Fast.R
def pool : TabN := replayFacts ++ replayMapChecks.flatMap Prod.snd ++ replayMapUpdates.flatMap Prod.snd ++ replaySumTransitions.flatMap Prod.snd
def rewriteFacts := pool.filter rewriteCheck
def smtRows : TabN := pool.filter fun e => !(decOk Path.lookup [e]) && !(rewriteCheck e) && !(polyRewriteCheck e)
#eval IO.FS.writeFile "/tmp/claude-1000/-home-ec2-user-Dev-NoCompiler/60caa493-7f35-44ca-b575-4316ac386ab7/scratchpad/rowsR.q" (rowQueries smtRows)
