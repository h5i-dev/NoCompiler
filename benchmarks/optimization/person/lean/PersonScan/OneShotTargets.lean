import PersonScan.OneShotConvCfi
import PersonScan.NoReenter
import NoCompiler.Rel.Replacement.Mixed.JumpCoverage

namespace PersonScan.OneShotTargets
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf
open Person.Orig (imgL getL)
open Person.ConvHot (Dc ec elfP)
open Person.RqFastL4 (fnL)
open PersonScan.OneShotConvCfi (exceptions)

/-- Selected upper-immediate / indirect-jump pairs from `nocompiler-rel addr-origins`. -/
def pairs : List (Word × Word × Word) :=
  [(0x8be10, 0x8be14, 0x8d3e8),
   (0x8c794, 0x8c798, 0x8dbf4),
   (0x8c960, 0x8c964, 0x8dbf4),
   (0x8ca18, 0x8ca1c, 0x8dbf4),
   (0x8caf8, 0x8cafc, 0x8dbf4),
   (0x8cb94, 0x8cb98, 0x8dbf4),
   (0x8cc38, 0x8cc3c, 0x8dbf4),
   (0x8d624, 0x8d628, 0x8dbf4),
   (0x8d804, 0x8d808, 0x8dbf4),
   (0x8d8c8, 0x8d8cc, 0x8dbf4),
   (0x8d9b4, 0x8d9b8, 0x8dbf4),
   (0x8da5c, 0x8da60, 0x8dbf4),
   (0x8db0c, 0x8db10, 0x8dbf4),
   (0x8f464, 0x8f468, 0x8dbf4),
   (0x8f610, 0x8f614, 0x8dbf4),
   (0x8f718, 0x8f71c, 0x8dbf4),
   (0x8f808, 0x8f80c, 0x8dbf4),
   (0x8f8e4, 0x8f8e8, 0x8dbf4),
   (0x931bc, 0x931c0, 0x8dbf4)]

def protectedAddress (pc : Word) : Prop :=
  (regionDL fnL []).mem pc ∨ Dc.mem pc ∨ pc ∈ exceptions

abbrev OriginHyp (E : SysEnv) (inp : Linux.Input) (ch : LinuxRV64.Choice) (fp : Reg → Word) :=
  PairJumpCoverage E imgL fullDom (initM elfP inp ch fp) protectedAddress pairs

private theorem pair_scan :
    pairs.all (fun (p, q, t) => pairJump (fetchG getL 0x8341c) p == some (q, t)) = true := by
  decide +kernel

private theorem checked :
    pairs.all (fun (p, q, t) => pairJump imgL.fetch p == some (q, t)) = true := by
  rw [Person.Orig.fetchL]
  exact pair_scan

private theorem rq_table :
    pairs.all (fun (_, q, t) => decide ((regionDL fnL []).mem t →
      t = fnL.entry ∧ q ∈ PersonScan.Hyps.callSites)) = true := by
  rw [PersonScan.Cfi.regD, PersonScan.Cfi.entryL]
  decide +kernel

private theorem conv_table :
    pairs.all (fun (_, q, t) => decide (Dc.mem t →
      t = ec ∧ q ∈ PersonScan.NoReenter.convCalls)) = true := by
  decide +kernel

private theorem exception_table :
    pairs.all (fun (_, _, t) => decide (t ∉ exceptions)) = true := by decide +kernel

private theorem exception_scan :
    exceptions.all (fun p => noEcall (fetchG getL 0x8341c) (p - 4)) = true := by decide +kernel

variable {E : SysEnv} {inp : Linux.Input} {ch : LinuxRV64.Choice} {fp : Reg → Word}
local notation "start" => initM elfP inp ch fp

theorem rq (h : OriginHyp E inp ch fp) :
    JumpEntryHyp E imgL fullDom start (regionDL fnL []) fnL.entry ∧
    JumpCallHyp E imgL fullDom start (regionDL fnL []) fnL.entry PersonScan.Hyps.callSites :=
  jumpHyp_of_edge h checked (fun _ hm => .inl hm)
    (by rw [PersonScan.Cfi.regD, PersonScan.Cfi.entryL]; decide)
    (fun p q t hm => of_decide_eq_true (List.all_eq_true.mp rq_table (p, q, t) hm))

theorem conv (h : OriginHyp E inp ch fp) :
    JumpEntryHyp E imgL fullDom start Dc ec ∧
    JumpCallHyp E imgL fullDom start Dc ec PersonScan.NoReenter.convCalls :=
  jumpHyp_of_edge h checked (fun _ hm => .inr (.inl hm)) (by decide)
    (fun p q t hm => of_decide_eq_true (List.all_eq_true.mp conv_table (p, q, t) hm))

theorem avoids {foot : State → Word → Prop} {regs : State → List Reg}
    (h : OriginHyp E inp ch fp) (hloc : EnvRegs E foot regs) :
    DynXHyp E imgL fullDom start exceptions :=
  dynXHyp_of_edge h checked (fun _ hm => .inr (.inr hm))
    (fun p q t hm => of_decide_eq_true (List.all_eq_true.mp exception_table (p, q, t) hm))
    hloc (by rw [Person.Orig.fetchL]; exact List.all_eq_true.mp exception_scan)

/-- The raw 32-bit matches identified by the file-window scan. -/
def fileMatches : List (Nat × Nat) :=
  [(0x18c64, 0x10e508),
    (0x61b63, 0x10e100),
    (0x61b67, 0x10e400),
    (0x6691f, 0x8dc00),
    (0x6f9db, 0x10e400),
    (0xc336a, 0xb0663),
    (0xc4dcc, 0xb0663)]

theorem fileMatches_checked :
    fileMatches.all (fun (offset, value) => le32At 17 Person.Orig.origTree offset == some value) =
      true := by decide +kernel

theorem exception_links :
    exceptions.all (fun p => !raLinkTo (fetchG getL 0x8341c) p) = true := by decide +kernel

theorem rq_link_candidates :
    scan2 (fun p => raLinkTo (fetchG getL 0x8341c) p == (p == 0x8dc0e)) 0x8dbf4 70 = true := by
  decide +kernel

theorem conv_link_candidates :
    scan2 (fun p => !raLinkTo (fetchG getL 0x8341c) p) 0x8d3e8 2 = true := by decide +kernel

theorem segment_link_candidates :
    scan2 (fun p => !raLinkTo (fetchG getL 0x8341c) p) 0x10e000 0x312 = true := by decide +kernel

end PersonScan.OneShotTargets
