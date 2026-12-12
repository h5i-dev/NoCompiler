import Person.Program.Replacement.OneShot.ConvCfi
import Person.Program.Replacement.NoReenter
import NoCompiler.Deployment.RV64.Address.Residual
import NoCompiler.Deployment.RV64.Address.Flow
open NoCompiler.ISA.RV64

namespace Person.Program.Replacement.OneShot.Targets
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open Person.Program.Original (imgL getL)
open Person.ConvHot (Dc ec elfP)
open Person.RqFastL4 (fnL)
open Person.Program.Replacement.OneShot.ConvCfi (exceptions)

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

def allowedEdge (src dst : Word) : Prop :=
  ((regionDL fnL []).mem dst → dst = fnL.entry ∧ src ∈ Person.Generated.Scan.Hyps.callSites) ∧
  (Dc.mem dst → dst = ec ∧ src ∈ Person.Program.Replacement.NoReenter.convCalls) ∧ dst ∉ exceptions

abbrev OriginHyp (E : SysEnv) (inp : Linux.Input) (ch : LinuxRV64.Choice) (fp : Reg → Word) :=
  ResidualJumpHyp E imgL fullDom (initM elfP inp ch fp) protectedAddress pairs allowedEdge

private theorem pair_scan :
    pairs.all (fun (p, q, t) => pairJump (fetchG getL 0x8341c) p == some (q, t)) = true := by
  decide +kernel

theorem checked :
    pairs.all (fun (p, q, t) => pairJump imgL.fetch p == some (q, t)) = true := by
  rw [Person.Program.Original.fetchL]
  exact pair_scan

private theorem rq_table :
    pairs.all (fun (_, q, t) => decide ((regionDL fnL []).mem t →
      t = fnL.entry ∧ q ∈ Person.Generated.Scan.Hyps.callSites)) = true := by
  rw [Person.Generated.Scan.Cfi.regD, Person.Generated.Scan.Cfi.entryL]
  decide +kernel

private theorem conv_table :
    pairs.all (fun (_, q, t) => decide (Dc.mem t →
      t = ec ∧ q ∈ Person.Program.Replacement.NoReenter.convCalls)) = true := by
  decide +kernel

private theorem exception_table :
    pairs.all (fun (_, _, t) => decide (t ∉ exceptions)) = true := by decide +kernel

private theorem exception_scan :
    exceptions.all (fun p => noEcall (fetchG getL 0x8341c) (p - 4)) = true := by decide +kernel

variable {E : SysEnv} {inp : Linux.Input} {ch : LinuxRV64.Choice} {fp : Reg → Word}
local notation "start" => initM elfP inp ch fp

private theorem allowedPair (p q t : Word) (hm : (p, q, t) ∈ pairs) : allowedEdge q t :=
  ⟨of_decide_eq_true (List.all_eq_true.mp rq_table (p, q, t) hm),
   of_decide_eq_true (List.all_eq_true.mp conv_table (p, q, t) hm),
   of_decide_eq_true (List.all_eq_true.mp exception_table (p, q, t) hm)⟩

theorem rq (h : OriginHyp E inp ch fp) :
    JumpEntryHyp E imgL fullDom start (regionDL fnL []) fnL.entry ∧
    JumpCallHyp E imgL fullDom start (regionDL fnL []) fnL.entry Person.Generated.Scan.Hyps.callSites := by
  constructor
  · intro b c hr hp _ hs hd hl ht
    exact ((h.allowed checked allowedPair hr hp hs hd hl (.inl ht)).1 ht).1
  · intro b c hr hp _ hs hd hl ht
    have hm : (regionDL fnL []).mem c.integer.pc := by
      rw [ht, Person.Generated.Scan.Cfi.regD, Person.Generated.Scan.Cfi.entryL]
      decide
    exact ((h.allowed checked allowedPair hr hp hs hd hl (.inl hm)).1 hm).2

theorem conv (h : OriginHyp E inp ch fp) :
    JumpEntryHyp E imgL fullDom start Dc ec ∧
    JumpCallHyp E imgL fullDom start Dc ec Person.Program.Replacement.NoReenter.convCalls := by
  constructor
  · intro b c hr hp _ hs hd hl ht
    exact ((h.allowed checked allowedPair hr hp hs hd hl (.inr (.inl ht))).2.1 ht).1
  · intro b c hr hp _ hs hd hl ht
    have hm : Dc.mem c.integer.pc := ht.symm ▸ (by decide : Dc.mem ec)
    exact ((h.allowed checked allowedPair hr hp hs hd hl (.inr (.inl hm))).2.1 hm).2

theorem avoids {foot : State → Word → Prop} {regs : State → List Reg}
    (h : OriginHyp E inp ch fp) (hloc : EnvRegs E foot regs) :
    DynXHyp E imgL fullDom start exceptions := by
  intro b c hr hp hs hd hl ht
  rcases hs with hw | ⟨hf, _, rfl⟩
  · exact (h.allowed checked allowedPair hr hp hw hd hl (.inr (.inr ht))).2.2 ht
  · have hn := List.all_eq_true.mp exception_scan _ ht
    have hpc := hloc.2 b.integer hl
    change noEcall (fetchG getL 0x8341c) ((E.next b.integer).pc - 4) = true at hn
    rw [hpc, BitVec.add_sub_cancel] at hn
    rw [Person.Program.Original.fetchL] at hf
    simp [noEcall] at hn
    exact hn hf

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
    fileMatches.all (fun (offset, value) => le32At 17 Person.Program.Original.origTree offset == some value) =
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

/-- Upper immediates that themselves point into a protected interval. -/
def upperFlows : List UpperJumpFlow :=
  [⟨0x8bbf4, 0x8bbf8, 0x1, 0x8dbf4, 0x8dd8c, 0x8bbfc⟩,
   ⟨0x8cc38, 0x8cc3c, 0x1, 0x8dc38, 0x8dbf4, 0x8cc40⟩]

theorem upperFlows_checked : upperFlows.all (fun f => f.check imgL.fetch) = true := by
  rw [Person.Program.Original.fetchL]
  decide +kernel

end Person.Program.Replacement.OneShot.Targets
