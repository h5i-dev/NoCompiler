import Person.Conv.Function
import Person.Conv.Object
import Person.Requant.InPlace
import Person.Requant.Full
import Person.Requant.Region
import Person.Generated.HotPatch.Elf
import Person.NativeGuard

/-! # Target `Function`: the function-level proofs (`lake build Person.Targets.Function`)

The conv function (`Person.ConvFn.conv_fn`, `conv_fn_obj`; the object link `convObj_link`), requant
replaced in place by the fast candidate (`person_l4_fast`, `person_l4_fast_full`, `person_l4_fast_target`,
the region `region_equiv`), the hot patch (`hot_patch`) and the `native_decide` guard. The image scans
are hypotheses checked by the tool here; `Person.Targets.Scans` checks them in the kernel. -/
