import Person.ConvGuard
open NoCompiler NoCompiler.Rel Person.ConvGuard
def shape : Nat → Tm → String
  | 0, _ => "…"
  | n+1, .rop op a b => s!"({repr op} {shape n a} {shape n b})"
  | n+1, .b2w c => s!"(b2w {shape n c})"
  | n+1, .br op a b => s!"({repr op} {shape n a} {shape n b})"
  | n+1, .bnot c => s!"(not {shape n c})"
  | _, t => (Tm.short t).take 60
#eval shape 6 okZeroT
