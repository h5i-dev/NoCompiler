import Person.Fast.DataL
set_option maxRecDepth 200000
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.Fast.L
def rewriteFacts := replayFacts.filter rewriteCheck
def smtRows : TabN := replayFacts.filter fun e => !(decOk Path.lookup [e]) && !(rewriteCheck e) && !(polyRewriteCheck e)
#eval IO.FS.writeFile "/tmp/claude-1000/-home-ec2-user-Dev-NoCompiler/60caa493-7f35-44ca-b575-4316ac386ab7/scratchpad/rowsL3.q" (rowQueries smtRows)
