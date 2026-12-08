import NoCompiler.Rel.Checker.SoundExplore

/-!
# Deciding with the relevant path literals only

`decRel dec` hands `dec` only the path literals connected to the query: a literal is kept when it
shares a word variable (`var`, `hv`) with the query or with a literal already kept. A long path
of head facts (a reorder unit's ~50) then costs only the facts the query can use. Sound for any
choice of literals: fewer hypotheses (`decRel_sound`).
-/
namespace NoCompiler.Rel

/-- The word variables of a term (`var` and `hv` leaves). -/
def Tm.wkeys : Tm → List Tm
  | .var i => [.var i]
  | .hv s r => [.hv s r]
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => a.wkeys ++ b.wkeys
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => a.wkeys
  | .uf _ a b c | .ite a b c | .st _ a b c => a.wkeys ++ b.wkeys ++ c.wkeys
  | _ => []

/-- The literals of `P` connected to the keys `ks`: `n` rounds of adding the keys of each literal
    that shares one. -/
def relKeys (P : Path) : Nat → List Tm → List Tm
  | 0, ks => ks
  | n + 1, ks =>
    let ks' := P.foldl (fun acc q =>
      let k := q.1.wkeys
      if k.any acc.contains then k.foldl (fun a x => if a.contains x then a else x :: a) acc
      else acc) ks
    if ks'.length == ks.length then ks else relKeys P n ks'

/-- The path literals relevant to `c`. -/
def relPathOf (P : Path) (c : Tm) : Path :=
  let ks := relKeys P 0 c.wkeys
  P.filter fun q => q.1.wkeys.any ks.contains

/-- `dec` on the relevant literals only. -/
def decRel (dec : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option Bool :=
  dec (relPathOf P c) c

theorem decRel_sound {dec : Path → Tm → Option Bool} (hd : DecSound dec) : DecSound (decRel dec) :=
  fun ρ P c b h hP => hd ρ _ c b h fun q hq => hP q (List.mem_filter.1 hq).1

end NoCompiler.Rel
