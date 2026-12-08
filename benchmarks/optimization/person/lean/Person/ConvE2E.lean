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

/-! ## End to end: person-orig refined by the file with both patches -/

section
open NoCompiler.Rel.RV64Mixed (Image)
open NoCompiler.Rel.ReplaceMixedElf
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS)
open Person.ConvHotGen.Elf (elfO elfL imgO Z Zp)
open Person.ConvHotGen.HotScans (K S Xd Xr Xj)
open Person.ConvHotTrans (elfB imgB elfC imgC Zq)
open Person.RqFastL4 (fnL obsV)

/-- **ConvPerChannel and requant replaced, end to end**: every run of person-orig is matched by
    the file with both patches (`hot_patch`, then `rq_on_conv`, composed by `conv_rq_trans`), with
    `hot_patch`'s fast path from the chain (`regionEq_chain`, `hfast_chain`). Hypotheses: the
    bodies' typing (`hmL`, `hmR`) and the scans are tool-checked; the others are named, each to be
    discharged by its own proof. -/
theorem conv_e2e (E : SysEnv) {inL inR inC : Deployment.Linux.Input}
    {chL chR chC : Deployment.LinuxRV64.Choice}
    (h1 : Deployment.Linux.Coupled inL inR chL chR) (aux1 : chL.auxiliary = chR.auxiliary)
    (h2 : Deployment.Linux.Coupled inR inC chR chC) (aux2 : chR.auxiliary = chC.auxiliary)
    (fp : NoCompiler.Reg → Word) (Prc : (Word → Prop) → State → Prop) (G : State → Prop)
    (foot : State → Word → Prop) (regs : State → List NoCompiler.Reg)
    (V : RV64.Lower.Reg → Bool) (N : Nat)
    (T : Typed.TokEnv) (σL σR : Typed.Sig) (dec : Path → Tm → Option Bool)
    (W : State → (Nat → Word) → Prop)
    (Tq : Typed.TokEnv) (Kq : DeadMap) (Jq : List Word)
    -- tool-checked: the bodies' typing and the scans
    (hmL : Typed.Meets cLc Drc ec T σL) (hmR : Typed.Meets cRc Drc ec T σR)
    (hdead : deadOkX imgL.fetch Dc K Xd = true)
    (hstack : stackOk imgL.fetch Dc K S Xr Xj = true)
    (hno : ∀ pc, Dc.mem pc → noEcall imgL.fetch pc = true)
    (hdeadq : deadOkXE imgB.fetch (ReplaceCtxRV64.regionDL fnL []) Kq Jq = true)
    (hinq : regionInOk imgC.fetch (ReplaceCtxRV64.regionDL fnL []) Kq obsV = true)
    -- the reorder certificate (item 1) and its decision procedure (item 9)
    (hdec : DecSound dec)
    (hck : Person.ConvReorder.RCI.check Lowered.isa dec Person.ConvReorder.cL
      Person.ConvReorder.DL Person.ConvReorder.cRI Person.ConvReorder.DRI = true)
    -- the typing's preconditions at the entry (items 2, 3)
    (hpreL : ∀ Z l, Entry Drc ec l → (Prc Z l ∧ G l) →
      ∃ a, (σL.spec T).pre a l ∧ ∀ y, ((σL.spec T).perm a l).readable y → ¬ Z y)
    (hpreR : ∀ s, Qc (fun Z s => Prc Z s ∧ G s) s → Entry Drc ec s ∧ ∃ a, (σR.spec T).pre a s)
    -- the preludes to the loop heads (item 4) and the exits to the returns (item 5)
    (hheads : ∀ s, Qc (fun Z s => Prc Z s ∧ G s) s → ∃ w0 NL NR u0 v0, W s w0 ∧ 0 < NL ∧ 0 < NR ∧
      Core.Steps (stepOf cLc) (inDom Drc) s u0 ∧ Core.Steps (stepOf cRc) (inDom Drc) s v0 ∧
      Person.ConvReorder.RCI.left.Inv Lowered.mach Lowered.isa w0 NL 0 u0 ∧
      Person.ConvReorder.RCI.right.Inv Lowered.mach Lowered.isa w0 NR 0 v0 ∧
      ∀ x, ¬ Person.ConvReorder.RCI.left.Z Lowered.isa w0 x → u0.mem x = v0.mem x)
    (hepi : ∀ s w0 uE vE, Qc (fun Z s => Prc Z s ∧ G s) s → W s w0 →
      Person.ConvReorder.RCI.left.Exit Lowered.mach Lowered.isa w0 uE →
      Person.ConvReorder.RCI.right.Exit Lowered.mach Lowered.isa w0 vE →
      (∀ x, ¬ Person.ConvReorder.RCI.left.Z Lowered.isa w0 x → uE.mem x = vE.mem x) →
      ∀ l' r', Core.Run (stepOf cLc) (inDom Drc) uE l' → Core.Run (stepOf cRc) (inDom Drc) vE r' →
        ObsC (fun Z s => Prc Z s ∧ G s) V N s l' r')
    -- the region's exits (item 7)
    (hret : ∀ s, Entry Dc ec s → Prc Z s → ¬ Drc.mem (s.reg Reg.ra))
    (hexit : ExitHyp E imgL fullDom (initM elfL inL chL fp) Drc K V)
    (hexs : ExitStackHyp E imgL fullDom (initM elfL inL chL fp) Drc ec N S)
    -- the guard false (R)
    (hfalse : ∀ l r, ReachedM E imgL fullDom (initM elfL inL chL fp) l → Entry Dc ec l.integer →
      Prc Z l.integer → ¬ G l.integer → AgV (vAt K l.integer.pc) (zW Z S l) l r →
      ∀ l', Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' →
        ∃ lk rk, Core.Run (stepM E imgL) (inP Drc) lk l' ∧
          Core.Steps (stepM E imgR) (fun u => inDom Drc u.integer) r rk ∧
          AgV (vSt K lk) (zW Z S lk) lk rk ∧ ReachedM E imgL fullDom (initM elfL inL chL fp) lk ∧
          ∀ u, ReachedM E imgL Drc lk u → inP Drc u → imgL.fetch u.integer.pc = imgR.fetch u.integer.pc)
    -- the original program's (hot_patch)
    (hphdr : PhdrHyp E imgO imgL Zp (initM elfO inL chL fp) (initM elfL inL chL fp))
    (hsafe : FaultFreeS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hterm : TermS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hcfi : CfiHyp E imgL fullDom (initM elfL inL chL fp) Dc ec)
    (hentry : EntryHypE E imgL fullDom (initM elfL inL chL fp) Dc ec Prc Z)
    (hmiss : MissHypM E imgL fullDom (initM elfL inL chL fp) [] Z)
    (hjump : DeadJumpHyp E imgL fullDom (initM elfL inL chL fp) K Xd)
    (hrd : DeadStackReadHyp E imgL fullDom (initM elfL inL chL fp) S Xr)
    (hjs : DeadStackJumpHyp E imgL fullDom (initM elfL inL chL fp) S Xj)
    (hloc : EnvRegs E foot regs) (hsm : SysMissHyp E imgL fullDom (initM elfL inL chL fp) foot Z)
    (hsd : SysDeadHyp E imgL fullDom (initM elfL inL chL fp) regs K)
    (hss : SysStackHyp E imgL fullDom (initM elfL inL chL fp) foot S)
    -- the conv-patched program's (rq_on_conv)
    (qsafe : FaultFreeS (stepM E imgB) (inP fullDom) (initM elfB inR chR fp))
    (qterm : TermS (stepM E imgB) (inP fullDom) (initM elfB inR chR fp))
    (qcfi : CfiHyp E imgB fullDom (initM elfB inR chR fp) (ReplaceCtxRV64.regionDL fnL []) fnL.entry)
    (qentry : EntryHypM E imgB fullDom (initM elfB inR chR fp) fnL Tq)
    (qmiss : MissHypM E imgB fullDom (initM elfB inR chR fp) (ReplaceCtxRV64.regionDL fnL []) Zq)
    (qjump : DeadJumpHyp E imgB fullDom (initM elfB inR chR fp) Kq Jq)
    (qexit : ExitHyp E imgB fullDom (initM elfB inR chR fp) (ReplaceCtxRV64.regionDL fnL []) Kq obsV)
    (qsys : SysHypV E imgB imgC fullDom (initM elfB inR chR fp) Zq Kq) :
    ∃ gs : List (SegW E imgL imgR fullDom (initM elfL inL chL fp) Z K S),
      Core.TotalRefine (stepM E imgO) (stepM E imgC) (inP fullDom) (inP fullDom)
        (fun a c => ∃ b, (∃ l, AgM Zp a l ∧ InvMW E imgL fullDom (initM elfL inL chL fp) Z K S gs l b) ∧
          InvV E imgB fullDom (initM elfB inR chR fp) (ReplaceCtxRV64.regionDL fnL []) fnL.entry Zq Kq b c)
        (initM elfO inL chL fp) (initM elfC inC chC fp) := by
  have hreg := regionEq_chain (V := V) (N := N) W hmL hmR hpreL hpreR hdec hck hheads hepi
  have hfast := hfast_chain E hreg hret hexit hexs
  obtain ⟨-, -, -, gs, hr⟩ := Person.ConvHotGen.Elf.hot_patch E h1 aux1 fp Prc (fun l => G l.integer)
    foot regs hdead hstack hno hfast hfalse hphdr hsafe hterm hcfi hentry hmiss hjump hrd hjs hloc
    hsm hsd hss
  exact ⟨gs, Person.ConvHotTrans.conv_rq_trans E hr
    (Person.ConvHotTrans.rq_on_conv E h2 aux2 fp Tq Kq Jq hdeadq hinq qsafe qterm qcfi qentry qmiss
      qjump qexit qsys)⟩

end

#print axioms conv_e2e

end Person.ConvE2E
