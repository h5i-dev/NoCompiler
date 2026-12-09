import Person.Nest.TabL
import Person.Nest.TabRL
/-! L's spec with the Rust exploration's decision table, no search. -/
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder

abbrev tabRLAll : TabN := tabRLLin ++ tabRLHand
theorem tabRL_ok : TabNOk tabRLAll := sorry
abbrev SLt : Spec := { SL with tab := tabRLAll, tabOk := tabRL_ok }
end Person.ConvNest
