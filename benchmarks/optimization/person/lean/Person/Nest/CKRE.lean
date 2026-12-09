import Person.Nest.TabR
import Person.Nest.DecS
import NoCompiler.Rel.Symbolic.WExact
/-! R's loop check (`hckL_w`) by part: the exploration once, then each obligation. -/
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.LevelDec
abbrev dR := Person.NestDec.decS (decAug tabR (decWx decFast)) (decAug tabR (decWx decV))
def runsR := SR.runs Lowered.isa dR Person.ConvCodes.cRc Person.ConvHotGen.Elf.Drc
def endsR : List (Rel.Side × Path × List JRec) := runsR.getD []
def headsR := endsR.filter (fun o => o.1.pc == some SR.h)
def exitsR := endsR.filter (fun o => o.1.pc == some SR.exit)
def thR (o : Rel.Side × Path × List JRec) := pin SR.C [] o.1 o.1
def muR (o : Rel.Side × Path × List JRec) := SR.C.memories o.1 o.1
end Person.ConvNest
