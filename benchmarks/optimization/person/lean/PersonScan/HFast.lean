import PersonScan.OneShotElf
import Person.ConvFast
import Person.ConvFinal
import Person.ConvCert
import Person.ConvSummaryU
import Person.ConvPlug
import Person.ConvHotExit
import Person.ConvCertSame
import Person.ConvOrigExit
import Person.ConvHotGen.HotScansZ
import Person.ConvCandExit

/-! # `hfast` for the one-shot image, top down (contract route)

`FastEquiv` (the conv fast path, `conv_rq_final`'s `hfast`) for the final image, whose requant at
`0x8dbf4` is the fast one. Every piece refers to `Person.ConvFinal`'s objects (`cLc`, `cRcF`,
`σL`, `fin`, `D8`) and the reorder block's certificate `Person.ConvCert.replayCert`; requant is a
call contract (`callL`, `callR`) over `Lowered.machU RqContract.u`.

`FastEquiv` ← `fastEquiv_of_regionEqVZ` (bindings, the scans' exit facts) ← `regionEqVZ_of_same`
(the original's termination from its typing) ← `ConvSummaryU.same_of_nestSem` (the candidate's
termination, the heads, the nest from the two side summaries and the closed forms, the
epilogue). Each `sorry` is one open obligation. -/

set_option maxRecDepth 100000

namespace PersonScan.HFast
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf NoCompiler.Rel.Reorder
open PersonScan.OneShotElf
open NoCompiler.Shared NoCompiler.Rel.Replace
open NoCompiler.Rel.ReplaceCongrRV64 (AgZ)
open Person.ConvHot (elfP Dc Drc Prc FastEquiv)
open Person.Orig (imgL)
open Person.ConvHotGen.HotScansQ (K)
open Person.ConvHotGen.HotScansZ (S)
open Person.ConvFinal (cLc cRcF σL)

/-- The certificate of the reorder block. -/
abbrev R : ReorderCert := Person.ConvCert.replayCert.R

/-- requant's value in the contracts. -/
abbrev uq := Person.RqContract.u

/-- The entry facts at the one zone `FastEquiv` uses (the image's rewritten bytes, `Zall`). -/
abbrev Pz (Pt : (Word → Prop) → NoCompiler.State → Prop) : (Word → Prop) → NoCompiler.State → Prop :=
  fun Z s => Prc Pt Z s ∧ Z = Zall

/-- The entry facts with the guard. -/
abbrev Pr (Pt : (Word → Prop) → NoCompiler.State → Prop) : (Word → Prop) → NoCompiler.State → Prop :=
  fun Z s => Pz Pt Z s ∧ Person.ConvGuard.Guard s

theorem zall_low : ∀ y : Word, Zall y → y.toNat < 0x10f000 := by
  intro y h
  simp only [Zall, inRegion, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- The starts the same-start statement covers. -/
def Q (Pt : (Word → Prop) → NoCompiler.State → Prop) (s : NoCompiler.State) : Prop :=
  ∃ Z l, Entry Drc Person.ConvHot.ec l ∧ Pr Pt Z l ∧ AgZ Z l s

/-- The registers observed at the return site (live there by the dead map). -/
abbrev Vret : RV64MixedLower.Reg → Bool := vAt K 0x8be18

/-- What the ends satisfy. -/
def Obs (l : NoCompiler.State) (s' r' : NoCompiler.State) : Prop :=
  MAgree Vret (fun _ => true) (fun x => (Spec.stackRegion l 2400).mem x)
    (RV64.Lower.view s') (RV64.Lower.view r')

/-- The closed forms at output byte `i`. -/
def FL (w0 : Nat → Word) (m : Word → NoCompiler.Byte) (i : Nat) : NoCompiler.Byte :=
  Person.ConvCmp.FL (Person.ConvFinal.fin w0 m) m (w0 14) (w0 16) (Person.ConvFinal.D8 w0)
    (w0 30).toNat i

def FR (w0 : Nat → Word) (m : Word → NoCompiler.Byte) (i : Nat) : NoCompiler.Byte :=
  Person.ConvCmp.FR (Person.ConvFinal.fin w0 m) m (w0 14) (w0 16) (Person.ConvFinal.D8 w0)
    (w0 30).toNat i

/-- **The caller's contract at conv's entry** (an assumption on the environment): conv is called
    from its one call site (`ra = 0x8be18`, after `jal` at 0x8be14), with arguments meeting its
    typed signature `σL`, whose readable memory lies outside `Z` (the bytes the patch rewrites). -/
def PtOk (T : Typed.TokEnv) (Pt : (Word → Prop) → NoCompiler.State → Prop) : Prop :=
  ∀ Z s, Pt Z s → s.reg Reg.ra = 0x8be18#64 ∧ Person.ConvGuard.SpHigh s ∧
    ∃ a, (σL.spec T).pre a s ∧ (∀ y, ((σL.spec T).perm a s).readable y → ¬ Z y) ∧
      (∀ c ∈ σL.entryCaps, ∀ x, c.fp a.1 a.2 x → ¬ (Spec.stackRegion s 2384).mem x) ∧
      2384 ≤ (s.reg Reg.sp).toNat ∧ (s.reg Reg.sp).toNat ≤ 2 ^ 60

theorem hfast_final (E : SysEnv) {inp : Linux.Input} {chP : LinuxRV64.Choice}
    (fp : NoCompiler.Reg → Word) (Pt : (Word → Prop) → NoCompiler.State → Prop)
    (T : Typed.TokEnv) (hPt : PtOk T Pt) :
    FastEquiv E imgL Person.ConvHot.imgR fullDom (initM elfP inp chP fp) Zall K S (Prc Pt) := by
  -- the same-start statement: from one start, the candidate matches the original's run
  have same : ∀ Z l s, Entry Drc Person.ConvHot.ec l → Pr Pt Z l → AgZ Z l s →
      ∀ s', Core.Run (stepOf cLc) (inDom Drc) s s' →
        ∃ r', Core.Run (stepOf cRcF) (inDom Drc) s r' ∧ Obs l s' r' := by
    -- (5) the candidate terminates: the patch and guard explored loop-free up to the body's call,
    --     the body by its own typing (`sig_nc_conv_body`)
    have hexR : ∀ s, Q Pt s → Core.Exec (stepOf cRcF) (inDom Drc) (fun _ => True) s := by
      rintro s ⟨Z, l, he, ⟨⟨⟨hh, hpt⟩, rfl⟩, hg⟩, ag⟩
      obtain ⟨hra, hhigh, ⟨ι, F⟩, hpre, hrd, hlay, hlo, hhi⟩ := hPt Zall l hpt
      exact Person.ConvCandExit.exitR T he hh hg zall_low ag hra hhigh hpre
        (fun c hc x hx => hrd x (Person.ConvCandPre.fp_readable σL T hc hx)) hlay hlo hhi
    -- (5) the two side summaries (`Reorder.sum_of_checked_values` over `machU uq`, the side
    --     checks with the requant contracts)
    have sumL : Person.ConvSummaryU.SideSum uq R R.left cLc Drc FL := sorry
    have sumR : Person.ConvSummaryU.SideSum uq R R.right cRcF Drc FR := sorry
    -- (4) the closed forms agree (`ConvCmp.cmp_lanes`)
    have cmp : ∀ w0 N u0 (v0 : NoCompiler.State),
        R.left.Inv (M := Lowered.machU uq) Lowered.isa w0 N 0 u0 →
        (∀ x, ¬ R.left.Z Lowered.isa w0 x → u0.mem x = v0.mem x) →
        ∀ i, i < (R.len.W (env0 w0)).toNat → FL w0 u0.mem i = FR w0 v0.mem i :=
      Person.ConvCertSame.cmp uq
    -- (4) the write zones lie in the zone
    have hwL : ∀ w0 x, R.left.WZ Lowered.isa w0 x → R.left.Z Lowered.isa w0 x :=
      fun _ _ h => zoneR_mono (by native_decide) (by native_decide) (by native_decide) h
    have hwR : ∀ w0 x, R.right.WZ Lowered.isa w0 x → R.left.Z Lowered.isa w0 x :=
      fun _ _ h => zoneR_mono (by native_decide) (by native_decide) (by native_decide) h
    -- (5) the heads: both preludes from the start reach the loop heads at rank 0
    have heads : ∀ s, Q Pt s → ∀ s' r', Core.Run (stepOf cLc) (inDom Drc) s s' →
        Core.Run (stepOf cRcF) (inDom Drc) s r' →
        ∃ w0 NL NR u0 v0, (fun _ _ => True : NoCompiler.State → (Nat → Word) → Prop) s w0 ∧
          Core.Steps (stepOf cLc) (inDom Drc) s u0 ∧ Core.Steps (stepOf cRcF) (inDom Drc) s v0 ∧
          Core.Run (stepOf cLc) (inDom Drc) u0 s' ∧ Core.Run (stepOf cRcF) (inDom Drc) v0 r' ∧
          0 < NL ∧ 0 < NR ∧ R.left.Inv (M := Lowered.machU uq) Lowered.isa w0 NL 0 u0 ∧
          R.right.Inv (M := Lowered.machU uq) Lowered.isa w0 NR 0 v0 ∧
          (∀ x, ¬ R.left.Z Lowered.isa w0 x → u0.mem x = v0.mem x) ∧ True ∧ True := sorry
    -- (5) the epilogues: from the exits, both return with agreeing ends
    have hepi : ∀ s w0 uE vE, Q Pt s → True →
        R.left.Exit (M := Lowered.machU uq) Lowered.isa w0 uE →
        R.right.Exit (M := Lowered.machU uq) Lowered.isa w0 vE →
        (∀ x, ¬ R.left.Z Lowered.isa w0 x → uE.mem x = vE.mem x) → True → True →
        Core.Steps (stepOf cLc) (inDom Drc) s uE → Core.Steps (stepOf cRcF) (inDom Drc) s vE →
        ∀ l' r', Core.Run (stepOf cLc) (inDom Drc) uE l' →
          Core.Run (stepOf cRcF) (inDom Drc) vE r' →
          ∀ Z l, Entry Drc Person.ConvHot.ec l → Pr Pt Z l → AgZ Z l s → Obs l l' r' := sorry
    intro Z l s he hp ag s' run
    obtain ⟨r', hr, ho⟩ := Person.ConvSummaryU.same_of_nestSem uq
      (Person.ConvSummaryU.nest_of_sums uq R sumL sumR cmp hwL hwR) (Q Pt)
      (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ => True) (fun _ _ _ _ => trivial)
      (fun s l' r' => ∀ Z l, Entry Drc Person.ConvHot.ec l → Pr Pt Z l → AgZ Z l s → Obs l l' r')
      hexR heads (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
      hepi s ⟨Z, l, he, hp, ag⟩ s' run
    exact ⟨r', hr, ho Z l he hp ag⟩
  -- (5) the original terminates: its typing (`σL` against `cLc`, requant by its signature)
  have hexL : ∀ Z l, Entry Drc Person.ConvHot.ec l → Pr Pt Z l →
      ∃ P : Perm, (∀ x, P.readable x → ¬ Z x) ∧
        Core.Exec (Step cLc P) (inDom Drc) (fun _ => True) l := by
    intro Z l he hp
    obtain ⟨-, -, a, hpre, hrd, -⟩ := hPt Z l hp.1.1.2
    exact ⟨_, hrd, Core.Reach.mono (fun _ h => ⟨h.1, trivial⟩)
      (Person.ConvOrigExit.execDone T he hpre)⟩
  have region : RegionEqVZ cLc cRcF Drc Person.ConvHot.ec (Pr Pt) Vret 2400 :=
    Person.ConvCompose.regionEqVZ_of_same Person.ConvCodes.hneL hexL same
  -- (4) conv's callers return outside the region: its one call site's return address
  have hret : ∀ l, ReachedM E imgL fullDom (initM elfP inp chP fp) l → Entry Dc Person.ConvHot.ec l.integer →
      Pz Pt Zall l.integer → Person.ConvGuard.Guard l.integer → ¬ Drc.mem (l.integer.reg Reg.ra) := by
    intro l _ _ hp _
    rw [(hPt Zall l.integer hp.1.2).1]; decide
  -- (4) the exits, from conv's typing: every run in the region from such an entry returns to
  --     0x8be18 with `sp` as at the entry (`Done`), where the scans' maps are checked
  have hdone : ∀ l l', ReachedM E imgL fullDom (initM elfP inp chP fp) l →
      Entry Dc Person.ConvHot.ec l.integer → Pz Pt Zall l.integer → Person.ConvGuard.Guard l.integer →
      Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' →
      l'.integer.pc = 0x8be18#64 ∧ l'.integer.reg Reg.sp = l.integer.reg Reg.sp := by
    intro l l' reach he hp hg run
    obtain ⟨hra, -, a, hpre, -⟩ := hPt Zall l.integer hp.1.2
    have heL : Entry Drc Person.ConvHot.ec l.integer :=
      ⟨he.pc, he.live, hret l reach he hp hg, he.retAligned, he.sp⟩
    obtain ⟨frun, -⟩ := run_lower Person.ConvFinal.bindL run
      (Person.ConvOrigExit.execDoneTop T heL hpre)
    rcases Person.ConvOrigExit.run_done T heL hpre frun with ⟨_, hpc, hpres, _⟩ | ⟨_, hx⟩
    · exact ⟨hpc.trans hra, hpres Reg.sp (by decide)⟩
    · exact hx.elim
  have hexit : ∀ l l', ReachedM E imgL fullDom (initM elfP inp chP fp) l →
      Entry Dc Person.ConvHot.ec l.integer → Pz Pt Zall l.integer → Person.ConvGuard.Guard l.integer →
      Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' → live l' →
      vLe (vAt K l'.integer.pc) Vret = true := by
    intro l l' reach he hp hg run _
    rw [(hdone l l' reach he hp hg run).1]; native_decide
  have hexs : ∀ l l', ReachedM E imgL fullDom (initM elfP inp chP fp) l →
      Entry Dc Person.ConvHot.ec l.integer → Pz Pt Zall l.integer → Person.ConvGuard.Guard l.integer →
      Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' →
      ∀ x, (Spec.stackRegion l.integer 2400).mem x →
        inWin (wAt S l'.integer.pc) (l'.integer.reg Reg.sp) x := by
    intro l l' reach he hp hg run x hx
    obtain ⟨hpc, hsp⟩ := hdone l l' reach he hp hg run
    have hw : retWinOk S [0x8be18#64] 2400 = true := by native_decide
    apply winLe_sound (List.all_eq_true.mp hw _ (by rw [hpc]; simp))
    rw [hsp]
    exact inWin_zone hx
  have hK : K.lookup Person.ConvHot.ec = none := by native_decide
  have hS : S.lookup Person.ConvHot.ec = none := by native_decide
  have hD : Drc.mem Person.ConvHot.ec := by native_decide
  have H := Person.ConvFast.fastEquiv_of_regionEqVZ_run (Pr := Pz Pt) region Person.ConvFinal.bindL
    Person.ConvFinal.bindR (fun _ _ => fullDom_mem _) hret hD hK hS hexit hexs
  exact fun l r reach he hp g ag l' run => H l r reach he ⟨hp, rfl⟩ g ag l' run

end PersonScan.HFast
