import Person.Program.Replacement.Hot
import Person.Generated.HotPatch.Scans
import NoCompiler.Deployment.RV64.Liveness.DeadStackScan
open NoCompiler.ISA.RV64.Rel

/-!
# The hot region's exit facts (W's list, item 7)

For `Person.Conv.FastPath.Equiv.fastEquiv_of_regionEqVZ` over `Drc` from the patch's entry `ec`:

* `hret` — the entry's `ra` is outside `Drc`: a conjunct of the typed entry facts (`PtRa Pt`), so
  H-entry (`hentryc`) carries it; `hret_of` reads it back.
* `hexit` — `ExitHyp … Drc K V`: the original leaves `Drc` only at a return site of the function's
  callers (`ExitRetHyp`, an obligation of the original program like H-retsp: ConvPerChannel's one
  exit is its `ret` at `0x8d4c4`, the requant calls return inside `Drc`), and at those return sites
  the dead map keeps only `V`'s registers (checked: `retOk'`, decided on the tool's `K` and
  `rets`).
* `hexs` — `ExitStackHyp … Drc ec N S`: `exitStackHyp_of_ret` from H-retsp and the return sites'
  windows (`retWinOk`, decided), for the tool's stack scan with `--stack-zone 2400` (the
  candidate's 96 + 2288 bytes; the walk goes through the callees, the same code in both images).
-/

namespace Person.Program.Replacement.HotExit
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.Deployment.RV64
open Person.ConvHot

/-- The typed entry facts with the entry `ra` outside the hot region. -/
def PtRa (Pt : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop) : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop :=
  fun Z s => Pt Z s ∧ ¬ Drc.mem (s.reg Reg.ra)

/-- **`hret`** from the entry facts. -/
theorem hret_of {Pt : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop} {Z : Word → Prop}
    (s : NoCompiler.ISA.RV64.State) (h : Prc (PtRa Pt) Z s) : ¬ Drc.mem (s.reg Reg.ra) :=
  h.2.2

/-- `Pt`'s other uses read through `PtRa`. -/
theorem pt_of {Pt : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop} {Z : Word → Prop}
    {s : NoCompiler.ISA.RV64.State} (h : PtRa Pt Z s) : Pt Z s := h.1

section
variable (E : SysEnv) (imgL : NoCompiler.ISA.RV64.Mixed.Image) (P : Dom) (s0 : NoCompiler.ISA.RV64.Mixed.State)

/-- **H-ret** (an obligation of the original program, as H-retsp): a step of the original that
    leaves `D` lands at a return site of the function's callers. -/
def ExitRetHyp (D : Dom) (rets : List Word) : Prop :=
  ∀ u l', ReachedM E imgL P s0 u → live u → D.mem u.integer.pc → stepM E imgL u l' → live l' →
    ¬ D.mem l'.integer.pc → l'.integer.pc ∈ rets

end

/-- At the return sites the dead map keeps only `V`'s registers (checked). -/
def retOk' (K : DeadMap) (V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool) (rets : List Word) : Bool :=
  rets.all fun q => vLe (vAt K q) V

/-- **`hexit`** from H-ret and the return sites' check. -/
theorem exitHyp_of_rets {E : SysEnv} {imgL : NoCompiler.ISA.RV64.Mixed.Image} {P : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State}
    {D : Dom} {K : DeadMap} {V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} {rets : List Word}
    (h : ExitRetHyp E imgL P s0 D rets) (hok : retOk' K V rets = true) :
    ExitHyp E imgL P s0 D K V := by
  intro u l' ru hu hD st hl hnD
  exact List.all_eq_true.mp hok _ (h u l' ru hu hD st hl hnD)

/-- The tool's return sites: the one caller's. -/
theorem rets_eq : Person.Generated.HotPatch.Scans.rets = [0x8be18] := rfl

/-- The observed registers at the end: those live at the caller's return site (the tool's dead map
    there, seeded with every caller-saved register dead: `ra`, `sp`, `gp`, `tp`, `s0`–`s11`). -/
def Vret : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool := vAt Person.Generated.HotPatch.Scans.K 0x8be18

/-- **`hexit`** for the tool's maps, observing `Vret`. -/
theorem hexit {E : SysEnv} {imgL : NoCompiler.ISA.RV64.Mixed.Image} {P : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State}
    (h : ExitRetHyp E imgL P s0 Drc Person.Generated.HotPatch.Scans.rets) :
    ExitHyp E imgL P s0 Drc Person.Generated.HotPatch.Scans.K Vret :=
  exitHyp_of_rets h (by native_decide)

/-- **`hexs`** for the tool's stack map, a zone of 2400 bytes (the candidate's 2384). -/
theorem hexs_2400 {E : SysEnv} {imgL : NoCompiler.ISA.RV64.Mixed.Image} {P : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State}
    (h : RetSpHyp E imgL P s0 Drc ec Person.Generated.HotPatch.Scans.rets) :
    ExitStackHyp E imgL P s0 Drc ec 2400 Person.Generated.HotPatch.Scans.S :=
  exitStackHyp_of_ret h (by native_decide)

end Person.Program.Replacement.HotExit

#print axioms Person.Program.Replacement.HotExit.hexs_2400
