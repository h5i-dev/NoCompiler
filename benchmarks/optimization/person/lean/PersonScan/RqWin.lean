import PersonScan.Hyps
import Person.L4FastFull
import Person.ConvHotGen.HotScans
import NoCompiler.Rel.Replacement.Mixed.WinScan

/-!
# requant entered with conv's stack window

In the one-shot conv + requant theorem (`refine_inPlace_hotPatch_condW`) requant's entry carries
the window of conv's hot-patch stack map (`HotScans.S`): conv's frame differs between the two
images, and requant is called with it live. `rq_winOk` discharges the window condition `WinOkQ`:
requant's precondition reads no memory (`prZ`), and by `winHyp_of_scan` the window at its entry
is within the window at each of the 18 return sites (`hwin`, decided) while requant keeps `sp` and
leaves only by `ret` (`hclosed`, decided over its 35 words).
-/
namespace PersonScan.RqWin
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf
open Person.Orig (elfL imgL)
open Person.RqFastL4 (fnL fnR)
open Person.L4FastFull (hzero atEntry0 h0 h0r cfi_all reg_all)

/-- requant's precondition does not depend on the zone: its signature has no capabilities and no
    stack, so it reads no memory. -/
theorem prZ (T : Typed.TokEnv) :
    ∀ Z Z' s, sigPreRdV fnL fnR T Z s → sigPreRdV fnL fnR T Z' s := by
  rintro Z Z' s ⟨a, hp, -⟩
  refine ⟨a, hp, fun y hy => absurd hy ?_⟩
  rintro ⟨r, hr, hm⟩
  simp [Spec.perm, Typed.Sig.spec, Typed.Sig.readRegions, Typed.Sig.writeRegions,
    Typed.Sig.entryCaps, fnR, Person.RqFastL4.right.fn_rq, Person.RqFastL4.right.sig_rq,
    Spec.stackRegion] at hr
  subst hr
  simp [Shared.Region.mem] at hm

theorem hclosed_scan :
    scan4 (succsIn imgL.fetch (regionDL fnL [])) fnL.entry 35 = true := by
  rw [show fnL.entry = 0x8dbf4 from rfl, Person.L4FastFull.region_eq]; decide +kernel

theorem hwin_dec :
    PersonScan.callSites.all
      (fun c => winLe (wAt Person.ConvHotGen.HotScans.S fnL.entry)
        (wAt Person.ConvHotGen.HotScans.S (c + 4))) = true := by
  decide +kernel

theorem closed_all : ∀ pc, (regionDL fnL []).mem pc → (pc - fnL.entry).toNat % 4 = 0 →
    succsIn imgL.fetch (regionDL fnL []) pc = true := by
  intro pc hD ha
  have hm := (Person.L4Fast.region_mem pc).mp hD
  have h := hclosed_scan
  rw [show fnL.entry = 0x8dbf4 from rfl] at *
  exact scan4_sound h pc (by omega) ha

/-- **requant's entry window is harmless** in the one-shot theorem, from the scans the requant
    theorem already checks and H-dyn, H-call, H-callsp. -/
theorem rq_winOk (E : SysEnv) {inL : Linux.Input} {chL : LinuxRV64.Choice}
    (fp : NoCompiler.Reg → Word) (T : Typed.TokEnv)
    (hscan : scan2 (cfiOk imgL.fetch (regionDL fnL []) 0) 0x8341c 0x2cba6 = true)
    (hreg : scan4 (regionOk imgL.fetch (regionDL fnL []) fnL.entry) fnL.entry 35 = true)
    (hcalls : PersonScan.callSites.all (callOk imgL.fetch (regionDL fnL [])) = true)
    (hdyn : DynHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry)
    (hcall : CallHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry
      PersonScan.callSites)
    (hcallsp : CallSpHyp E imgL fullDom (initM elfL inL chL fp) PersonScan.callSites) :
    WinOkQ E imgL fullDom (initM elfL inL chL fp) Person.ConvHotGen.HotScans.S (regionDL fnL [])
      fnL.entry (sigPreRdV fnL fnR T) := by
  have hscan := cfi_all hscan
  have hcfi : CfiHyp E imgL fullDom (initM elfL inL chL fp) (regionDL fnL []) fnL.entry :=
    cfiHyp_of_scan (fun pc => cfiOk_strict _ hzero (hscan pc)) (atEntry0 inL chL fp) hdyn
  exact .inr ⟨prZ T, winHyp_of_scan hcfi hscan hzero (reg_all hreg) (List.all_eq_true.mp hcalls)
    (h0 fp) (h0r fp _) hcall hcallsp (fun pc _ => fullDom_mem pc) closed_all hwin_dec⟩

end PersonScan.RqWin
