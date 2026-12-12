import Person.Conv.Code
import Person.Program.Replacement.HotImage
import Person.Requant.Shared
import Person.Conv.Arithmetic.Finish
import Person.Conv.FastPath.Left.SpecFacts
import Person.Generated.Typed.ConvOriginal
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # The conv fast path's concrete objects, for the one-shot image

Every proof of `hfast` (`Person.Program.Replacement.FastPath`) refers to these:
- `cLc`: the original ConvPerChannel with the original requant at `0x8dbf4`, in person-orig
  (`bindL`), requant through its contract `callL`;
- `cRcF`: the hot patch's code in the final image (`Person.ConvHot.imgR`): the entry jump, the
  new segment, and the fast requant at `0x8dbf4` (`bindR`), requant through `callR`;
- `σL`: the original's typed signature (`conv/typed/conv_orig.typed.s`, checked against person-orig by
  `nocompiler-typed check --image`, exported as `Person.ConvOrigTyped`);
- `fin`, `D8`: the closed form's requant step and pair count (`Person.Conv.FastPath.Compare.FL`/`FR`).
The candidate's typed signature is not here yet: its annotated source types `nc_conv_body`
only, not the entry path (the jump at `ec` and the guard at `0x10e000`). -/

set_option maxRecDepth 100000

namespace Person.Conv.FinalImage
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context NoCompiler.Deployment.RV64
open NoCompiler.Deployment.RV64.Elf NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen
open Person.Conv.Code (bindB_append bindB_zeros jumpW)
open Person.RqContract (DL)

abbrev cLc : Code := Person.ConvReorder.cL

theorem bindL : bindB Person.Program.Original.imgL cLc = true := by
  rw [bindB_eq, Person.Program.Original.fetchL]; decide +kernel

def cRcF : Code :=
  ⟨0x8d3e8#64, #[jumpW] ++ Array.replicate 514 0#32 ++
    Person.RqFastL4.codeR.words ++ Array.replicate 131296 0#32 ++ Person.ConvGuard.codeI.words⟩

theorem bindR : bindB Person.ConvHot.imgR cRcF = true := by
  let image := Person.ConvHot.imgR
  have jump : bindB image ⟨0x8d3e8#64, #[jumpW]⟩ = true := by
    rw [bindB_eq, show image.fetch = _ from Person.ConvHot.fetchR]
    decide +kernel
  have entry : bindB image ⟨0x8d3e8#64, #[jumpW] ++ Array.replicate 514 0#32⟩ = true :=
    bindB_append (b' := 0x8d3ec#64) (by decide) jump (bindB_zeros _ _ _)
  have rq : bindB image ⟨0x8dbf4#64, Person.RqFastL4.codeR.words⟩ = true :=
    Person.ConvHot.bindRqR
  have rqHoles : bindB image
      ⟨0x8dbf4#64, Person.RqFastL4.codeR.words ++ Array.replicate 131296 0#32⟩ = true :=
    bindB_append (b' := 0x8dc80#64) (by decide) rq (bindB_zeros _ _ _)
  have tail : bindB image ⟨0x8dbf4#64,
      (Person.RqFastL4.codeR.words ++ Array.replicate 131296 0#32) ++ Person.ConvGuard.codeI.words⟩ = true :=
    bindB_append (b' := 0x10e000#64) (by rw [Array.size_append, Array.size_replicate]; decide) rqHoles Person.ConvHot.bindI
  have all := bindB_append (b' := 0x8dbf4#64) (by rw [Array.size_append, Array.size_replicate]; decide) entry tail
  simpa only [cRcF, Array.append_assoc] using all

theorem callR :
    CallC.Sem (NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra
      cRcF Person.ConvHot.Drc Person.RqContract.callR := by
  have included := domSubAll_sub (D' := DL) (D := Person.ConvHot.Drc) (by native_decide)
  have bound := Person.Conv.Code.instrEqDom_sound
    (c := Person.RqFastL4.codeR) (c' := cRcF) (D := DL) (by native_decide)
  apply CallC.sem_extend Person.RqContract.rqR_sem
  · intro s h
    exact ⟨included s.pc h.1, h.2⟩
  · intro s t h
    change Step Person.RqFastL4.codeR Perm.top s t ↔ Step cRcF Perm.top s t
    constructor
    · intro step
      cases step with
      | exec live fetch perm effect =>
        exact .exec live ((bound s h).symm.trans fetch) perm effect
      | sys live fetch perm effect =>
        exact .sys live ((bound s h).symm.trans fetch) perm effect
    · intro step
      cases step with
      | exec live fetch perm effect =>
        exact .exec live ((bound s h).trans fetch) perm effect
      | sys live fetch perm effect =>
        exact .sys live ((bound s h).trans fetch) perm effect

theorem callL :
    CallC.Sem (NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra
      cLc Person.ConvHot.Drc Person.RqContract.callL := by
  have included := domSubAll_sub (D' := DL) (D := Person.ConvHot.Drc) (by native_decide)
  have bound := Person.Conv.Code.instrEqDom_sound
    (c := Person.RqFastL4.codeL) (c' := cLc) (D := DL) (by native_decide)
  apply CallC.sem_extend (Person.RqContract.rqL_sem Person.RqContract.u
    (fun k hk => by funext a b x; simp [Person.RqContract.u, hk]))
  · intro s h
    exact ⟨included s.pc h.1, h.2⟩
  · intro s t h
    change Step Person.RqFastL4.codeL Perm.top s t ↔ Step cLc Perm.top s t
    constructor
    · intro step
      cases step with
      | exec live fetch perm effect =>
        exact .exec live ((bound s h).symm.trans fetch) perm effect
      | sys live fetch perm effect =>
        exact .sys live ((bound s h).symm.trans fetch) perm effect
    · intro step
      cases step with
      | exec live fetch perm effect =>
        exact .exec live ((bound s h).trans fetch) perm effect
      | sys live fetch perm effect =>
        exact .sys live ((bound s h).trans fetch) perm effect

abbrev σL : Typed.Sig := NoCompiler.Typed.Export.conv_orig_rq_typed.sig_conv_orig

abbrev D8 := Person.ConvNest.D8L

end Person.Conv.FinalImage
