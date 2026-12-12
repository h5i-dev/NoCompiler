import PersonScan.OneShotDead
import PersonScan.OneShotScans
import PersonScan.OneShotNo
import PersonScan.OneShotS1
import Person.ConvGuardSpec
import NoCompiler.Rel.Symbolic.Agree
import NoCompiler.Rel.Summary.MapJump
import PersonScan.OneShotTargets
import PersonScan.OneShotReads

/-!
# conv + requant from the files, with the patch's scans discharged

`conv_rq_elf` with its tool-checked scan hypotheses closed by kernel checks of the original image
(`hdead`, `hstack`, `hno`, `hK0`, `hS0`, `hK1`), the stack-window fact `hS1` by hand, and conv's
entry predicate `PtS` that includes the stack location and valid channel shifts. The stack
condition closes `hspPt`. The empty stack-read
exception list gives `hrd`, and the absence of `ecall` at the maps' keys gives `hsd` and `hss`.
The original-image scans and `EnvRegs` handle syscall returns to the two patched regions.
Conv's static entries use the exception scan. The indirect transfers into the protected
addresses without a checked predecessor pair require `OriginHyp`. The original requant
instructions have no data reads at reached PCs.
-/
namespace PersonScan.OneShotFinal
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf
open PersonScan.OneShotElf
open Person.ConvHot (elfO elfP elfR)
open Person.Orig (imgL)
open Person.ConvHot (Dc Dq Dch Drc ec Prc FastEquiv)
open Person.ConvHotGen.HotScansQ (K S Xd Xj)
open Person.RqFastL4 (fnL)

abbrev ShiftData := Person.ConvGuard.ShiftData

theorem ShiftData.of_frame {m m' : Word → Byte} {base : Word} {channels : Nat}
    (data : ShiftData m base channels)
    (agree : ∀ i, i < channels → ∀ j, j < 4 →
      m (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
        m' (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j)) :
    ShiftData m' base channels := by
  intro i hi
  have same := Reorder.readLE_congr 4 _ (agree i hi)
  simpa only [Person.ConvGuard.r32, ← same] using data i hi

/-- A packing jump preserves all shifts if its buffer starts after the shift array. -/
theorem ShiftData.of_map {J : Reorder.MapSpec} {d : Nat} {head : Rel.Side} {ρ : Rel.Env}
    {base : Word} {channels : Nat}
    (data : ShiftData ((J.bEnv head ρ).m J.C.mem) base channels)
    (map : J.Fact d head ρ)
    (apart : base.toNat + 4 * channels ≤ (J.base.W (J.bEnv head ρ)).toNat) :
    ShiftData (ρ.m (Reorder.fb d)) base channels := by
  apply data.of_frame
  intro i hi j hj
  let a := base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j
  let b := J.base.W (J.bEnv head ρ)
  change base.toNat + 4 * channels ≤ b.toNat at apart
  have bLt : b.toNat < 2 ^ 64 := b.isLt
  have aNat : a.toNat = base.toNat + 4 * i + j := by
    simp only [a, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 4 * i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 4 * i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 4 * i + j < 2 ^ 64)]
  have outside : 8 * (J.NN (J.bEnv head ρ)).toNat ≤ (a - b).toNat := by
    have before : a.toNat < b.toNat := by rw [aNat]; omega
    have finish := map.2
    change b.toNat + 8 * (J.NN (J.bEnv head ρ)).toNat < 2 ^ 64 at finish
    rw [BitVec.toNat_sub, aNat, Nat.mod_eq_of_lt (by omega)]
    omega
  exact (map.1.1 a outside).symm

/-- The conv entry predicate includes the stack location and valid requant shifts. -/
def PtS (Pt : (Word → Prop) → NoCompiler.State → Prop) : (Word → Prop) → NoCompiler.State → Prop :=
  fun Z s => (Pt Z s ∧ ShiftData s.mem (Rel.regN s 12) (Person.ConvGuard.OD s)) ∧
    Person.ConvGuard.SpHigh s

theorem conv_rq_final (E : SysEnv) {inp inr : Linux.Input} {chP chR : LinuxRV64.Choice}
    (h : Linux.Coupled inp inr chP chR) (aux : chP.auxiliary = chR.auxiliary)
    (fp : NoCompiler.Reg → Word) (T : Typed.TokEnv)
    (Pt : (Word → Prop) → NoCompiler.State → Prop)
    (foot : NoCompiler.State → Word → Prop) (regs : NoCompiler.State → List NoCompiler.Reg)
    (hfast : FastEquiv E imgL Person.ConvHot.imgR fullDom (initM elfP inp chP fp) Zall K S
      (Prc (PtS Pt)))
    (horigin : PersonScan.OneShotTargets.OriginHyp E inp chP fp)
    (hcallsp : CallSpHyp E imgL fullDom (initM elfP inp chP fp) PersonScan.Hyps.callSites)
    (hpre : PreHyp E imgL fullDom (initM elfP inp chP fp) fnL T)
    (hentryc : EntryHypE E imgL fullDom (initM elfP inp chP fp) Dc ec (Prc (PtS Pt)) Zall)
    (hmiss : MissHypM E imgL fullDom (initM elfP inp chP fp) (regionDL fnL []) Zall)
    (hjump : DeadJumpHyp E imgL fullDom (initM elfP inp chP fp) K Xd)
    (hjs : DeadStackJumpHyp E imgL fullDom (initM elfP inp chP fp) S Xj)
    (hloc : EnvRegs E foot regs)
    (hsm : SysMissHyp E imgL fullDom (initM elfP inp chP fp) foot Zall)
    (hphdr : PhdrHypC E (initM elfO inp chP fp) (initM elfP inp chP fp)) :
    ∃ gs : List (SegW E imgL Person.ConvHot.imgR fullDom (initM elfP inp chP fp) Zall K S),
      Core.CondTotalRefine (stepM E imgL) (stepM E Person.ConvHot.imgR) (inP fullDom)
        (inP fullDom)
        (fun o r => ∃ l, AgM Zp o l ∧
          InvMW E imgL fullDom (initM elfP inp chP fp) Zall K S gs l r)
        (initM elfO inp chP fp) (initM elfR inr chR fp) := by
  obtain ⟨hdynJ, hcallJ⟩ := PersonScan.OneShotTargets.rq horigin
  have hdyn := dynHyp_of_jump hloc PersonScan.OneShotResume.rq hdynJ
  have hcall := callHyp_of_jump hloc PersonScan.OneShotResume.rq
    (by rw [PersonScan.Cfi.regD, PersonScan.Cfi.entryL]; decide) hcallJ
  have hallReads := PersonScan.OneShotReads.miss rfl hdyn hcall hcallsp hmiss
  obtain ⟨hjumpc, hcallc⟩ := PersonScan.OneShotTargets.conv horigin
  have hxc := PersonScan.OneShotTargets.avoids horigin hloc
  exact conv_rq_elf E h aux fp T (PtS Pt) foot regs PersonScan.OneShotDead.hdead
    PersonScan.OneShotScans.hstack PersonScan.OneShotNo.hno PersonScan.OneShotScans.hK0
    PersonScan.OneShotScans.hS0 PersonScan.OneShotScans.hK1 PersonScan.OneShotS1.hS1 hfast
    (fun _ hs => hs.2) hdyn hcall hcallsp hpre (PersonScan.OneShotConvCfi.cfi hloc hjumpc hxc)
    (callHyp_of_jump hloc PersonScan.OneShotResume.conv (by decide) hcallc)
    hentryc hallReads hjump deadStackReadHyp_nil
    hjs hloc hsm PersonScan.OneShotDead.hsd PersonScan.OneShotScans.hss hphdr

end PersonScan.OneShotFinal

#print axioms PersonScan.OneShotFinal.conv_rq_final
