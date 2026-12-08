import Person.ConvCodes
import Person.ConvCompose
import Person.ConvFast

/-!
# ConvPerChannel: the end-to-end assembly (hand route)

`hot_patch`'s fast path `hfast` from the chain
`ReorderCert.sound` → `same_of_reorder` → `regionEqVZ_of_same` → `fastEquiv_of_regionEqVZ`,
over the codes of `Person.ConvCodes`. Every part not proved yet is a named hypothesis, so that
each finished part plugs in:

* tool-checked (route ①, listed with the image scans): the bodies' typing `hmL`/`hmR`
  (`Typed.Meets` over `Drc` at the entry);
* open: `hck` (the reorder certificate's check), `hpreL`/`hpreR` (the typing's preconditions at
  the entry), `hheads` (both preludes to the loop heads), `hepi` (exits to the returns), `hret`,
  `hexit`/`hexs` (the region's exits), and `hot_patch`'s and `rq_on_conv`'s own hypotheses.
-/
set_option maxRecDepth 100000

namespace Person.ConvE2E
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Replace NoCompiler.Rel.ReplaceMixed
open NoCompiler.Rel.ReplaceCtxRV64 (stepOf SysEnv)
open NoCompiler.Rel.ReplaceCongrRV64 (AgZ)
open NoCompiler.Rel.Reorder
open Person.ConvCodes (cLc cRc)
open Person.ConvHotGen.Elf (imgL imgR Drc Dc)
open Person.ConvCompose

abbrev ec : Word := 0x8d3e8#64

/-- The starts the same-start equivalence covers: those agreeing outside `Z` with an entry state
    satisfying `Pr`. -/
def Qc (Pr : (Word → Prop) → State → Prop) (s : State) : Prop :=
  ∃ Z l, Entry Drc ec l ∧ Pr Z l ∧ AgZ Z l s

/-- What the ends must satisfy: the region statement's agreement, for every such entry state. -/
def ObsC (Pr : (Word → Prop) → State → Prop) (V : RV64.Lower.Reg → Bool) (N : Nat)
    (s s' r' : State) : Prop :=
  ∀ Z l, Entry Drc ec l → Pr Z l → AgZ Z l s →
    MAgree V (fun _ => true) (fun x => (Spec.stackRegion l N).mem x)
      (RV64.Lower.view s') (RV64.Lower.view r')

/-- **The region statement from the chain.** -/
theorem regionEq_chain {Pr : (Word → Prop) → State → Prop} {V : RV64.Lower.Reg → Bool} {N : Nat}
    {T : Typed.TokEnv} {σL σR : Typed.Sig} {dec : Path → Tm → Option Bool}
    (W : State → (Nat → Word) → Prop)
    -- tool-checked: the bodies' typing
    (hmL : Typed.Meets cLc Drc ec T σL) (hmR : Typed.Meets cRc Drc ec T σR)
    -- open
    (hpreL : ∀ Z l, Entry Drc ec l → Pr Z l →
      ∃ a, (σL.spec T).pre a l ∧ ∀ y, ((σL.spec T).perm a l).readable y → ¬ Z y)
    (hpreR : ∀ s, Qc Pr s → Entry Drc ec s ∧ ∃ a, (σR.spec T).pre a s)
    (hdec : DecSound dec)
    (hck : Person.ConvReorder.RCI.check Lowered.isa dec Person.ConvReorder.cL
      Person.ConvReorder.DL Person.ConvReorder.cRI Person.ConvReorder.DRI = true)
    (hheads : ∀ s, Qc Pr s → ∃ w0 NL NR u0 v0, W s w0 ∧ 0 < NL ∧ 0 < NR ∧
      Core.Steps (stepOf cLc) (inDom Drc) s u0 ∧ Core.Steps (stepOf cRc) (inDom Drc) s v0 ∧
      Person.ConvReorder.RCI.left.Inv Lowered.mach Lowered.isa w0 NL 0 u0 ∧
      Person.ConvReorder.RCI.right.Inv Lowered.mach Lowered.isa w0 NR 0 v0 ∧
      ∀ x, ¬ Person.ConvReorder.RCI.left.Z Lowered.isa w0 x → u0.mem x = v0.mem x)
    (hepi : ∀ s w0 uE vE, Qc Pr s → W s w0 →
      Person.ConvReorder.RCI.left.Exit Lowered.mach Lowered.isa w0 uE →
      Person.ConvReorder.RCI.right.Exit Lowered.mach Lowered.isa w0 vE →
      (∀ x, ¬ Person.ConvReorder.RCI.left.Z Lowered.isa w0 x → uE.mem x = vE.mem x) →
      ∀ l' r', Core.Run (stepOf cLc) (inDom Drc) uE l' → Core.Run (stepOf cRc) (inDom Drc) vE r' →
        ObsC Pr V N s l' r') :
    RegionEqVZ cLc cRc Drc ec Pr V N := by
  refine regionEqVZ_of_same Person.ConvCodes.hneL
    (fun Z l he hp => hexL_of_meets hmL he (hpreL Z l he hp)) ?_
  intro Z l s he hp ag s' run
  have hexR : ∀ s, Qc Pr s → Core.Exec (stepOf cRc) (inDom Drc) (fun _ => True) s := fun s hq =>
    hexR_of_meets hmR (hpreR s hq).1 (hpreR s hq).2
  obtain ⟨r', hr, ho⟩ := same_of_reorder hdec hck Person.ConvReorder.links_okI
    Person.ConvCodes.hagL Person.ConvCodes.hagR Person.ConvCodes.hneL Person.ConvCodes.hneR
    (Qc Pr) W (ObsC Pr V N) hexR hheads hepi s ⟨Z, l, he, hp, ag⟩ s' run
  exact ⟨r', hr, ho Z l he hp ag⟩

/-! ## `hot_patch`'s fast path -/

section
open NoCompiler.Rel.RV64Mixed (Image)
open NoCompiler.Rel.ReplaceMixedElf
open Person.ConvHotGen.Elf (elfL Z)
open Person.ConvHotGen.HotScans (K S)

/-- **`hfast` from the chain**, in `hot_patch`'s form (guard `G` on the integer state). -/
theorem hfast_chain (E : SysEnv) {inL : Deployment.Linux.Input} {chL : Deployment.LinuxRV64.Choice}
    {fp : NoCompiler.Reg → Word} {Prc : (Word → Prop) → State → Prop} {G : State → Prop}
    {V : RV64.Lower.Reg → Bool} {N : Nat}
    (h : RegionEqVZ cLc cRc Drc ec (fun Z s => Prc Z s ∧ G s) V N)
    (hret : ∀ s, Entry Dc ec s → Prc Z s → ¬ Drc.mem (s.reg Reg.ra))
    (hexit : ExitHyp E imgL fullDom (initM elfL inL chL fp) Drc K V)
    (hexs : ExitStackHyp E imgL fullDom (initM elfL inL chL fp) Drc ec N S) :
    ∀ l r, ReachedM E imgL fullDom (initM elfL inL chL fp) l → Entry Dc ec l.integer →
      Prc Z l.integer → G l.integer → AgV (vAt K l.integer.pc) (zW Z S l) l r →
      ∀ l', Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' →
        ∃ r', Core.Run (stepM E imgR) (fun u => inDom Drc u.integer) r r' ∧
          AgV (vSt K l') (zW Z S l') l' r' :=
  Person.ConvFast.fastEquiv_of_regionEqVZ h Person.ConvCodes.bindL Person.ConvCodes.bindR
    (fun _ _ => fullDom_mem _) hret (by decide) (by native_decide) (by native_decide) hexit hexs

end

#check @hfast_chain

end Person.ConvE2E
