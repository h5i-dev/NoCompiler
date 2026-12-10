import Person.Fast.DataR
set_option maxRecDepth 200000
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.Fast.R
def smtRows : TabN := replayFacts.filter fun e => !(decOk Path.lookup [e]) && !(rewriteCheck e) && !(polyRewriteCheck e)
def bad : List Nat := [27, 29, 30, 160, 161, 171, 172, 173, 174, 177, 178, 179, 180, 181, 182, 183, 185, 186, 190, 205, 206, 207, 210, 211, 215]
#eval IO.println (String.intercalate "\n" (bad.map fun i => s!"{i}: " ++ (match smtRows[i]? with
  | some e => reprStr (e.2.1, e.2.2) ++ "\n   path: " ++ reprStr (e.1.length)
  | none => "none")))
