import PersonScan.RightCellArgs
import PersonScan.RightPairBranch
open NoCompiler.ISA.RV64

/-! The two bytes one right pair visit writes, from the dot return: the
existing pair finish (`finish_pair_progress`) with the requant arguments of
`RightCellArgs`. -/
namespace Person.Fast.RightCellReplay
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen
open Person.Conv.FinalImage (cRcF)
open Person.ConvHot (Drc)

def finW (x a b c : Word) : Word := evalR .min (evalR .max (evalRW .addw x a) b) c

def A0 (f : State) : Word :=
  if zeroBiasT.B (envOf f) = true then lane0T.W (envOf f)
  else (Tm.rwop .addw biasET lane0T).W (envOf f)
def rq0 (f : State) : Word :=
  Person.RqContract.u 110 (A0 f) (multET.W (envOf f)) (shiftET.W (envOf f))
def byte0 (f : State) : Word := finW (rq0 f) (f.reg 25) (f.reg 27) (f.reg 9)
def mem1 (f : State) : Word → Byte := Machine.writeLE f.mem (f.reg 23 - 1) (byte0 f).toNat 1
def carry (f : State) : Word := carryT.W (envOf f)
def biasO (f : State) : Word :=
  loadVal .lw (mem1 f) (evalR .add (loadVal .ld (mem1 f) (evalR .add (f.reg 2) 96)) 0)
def A1 (f : State) : Word :=
  if zeroBiasT.B (envOf f) = true then evalRW .addw (carry f) 0
  else evalRW .addw (evalRW .addw (biasO f) (carry f)) 0
def M1 (f : State) : Word := loadVal .lw (mem1 f) (evalR .add (f.reg 22) 0)
def S1 (f : State) : Word := loadVal .lw (mem1 f) (evalR .add (f.reg 19) 0)
def byte1 (f : State) : Word :=
  finW (Person.RqContract.u 110 (A1 f) (M1 f) (S1 f)) (f.reg 25) (f.reg 27) (f.reg 9)

private theorem regN_eq' {u : State} {r : Nat} (hr : r < 32) : Rel.regN u r = u.reg ⟨r, hr⟩ := by
  simp [Rel.regN, hr]

private theorem rq_a0 {s u : State} (h : RequantPost s u) :
    u.reg 10 = Person.RqContract.u 110 (s.reg 10) (s.reg 11) (s.reg 12) := by
  have := h.2.2.2 10 (by decide)
  rw [regN_eq' (by decide)] at this
  exact this

private theorem rq_keep {s u : State} (h : RequantPost s u) (r : Nat) (hr : r < 32)
    (hn : Person.RqContract.callR0.outs.lookup r = none) : u.reg ⟨r, hr⟩ = s.reg ⟨r, hr⟩ := by
  have := h.2.2.2 r hr
  rw [hn] at this
  simpa [Rel.regN, hr] using this

private theorem advance_transport' {s d u : State}
    (regs : Advance.Registers d u) (output : d.reg 23 = s.reg 23)
    (kept : ∀ r ∈ PackDot.carried, d.reg r = s.reg r) :
    Advance.Registers s u := by
  refine ⟨?_, ?_, ?_, regs.2.2.2⟩
  · intro r member
    have bound := of_decide_eq_true (List.all_eq_true.mp
      (show Advance.unchanged.all (fun i => decide (i < 32)) = true by decide) r member)
    let i : Reg := ⟨r, bound⟩
    have member' : i ∈ PackDot.carried := by
      have h := List.all_eq_true.mp
        (show Advance.unchanged.all (fun j =>
          PackDot.carried.any (fun i => i.val == j)) = true by decide +kernel) r member
      obtain ⟨j, hj, eq⟩ := List.any_eq_true.mp h
      have same : i = j := Fin.ext (beq_iff_eq.mp eq).symm
      exact same.symm ▸ hj
    exact (regs.1 r member).trans (by simpa only [Rel.regN, bound, dite_true] using kept i member')
  · rw [regs.2.1, kept 21 (by decide), kept 26 (by decide)]
  · rw [regs.2.2.1, output, kept 2 (by decide)]

private theorem requant_carried' {s u : State} (h : RequantPost s u)
    (r : Reg) (member : r ∈ PackDot.carried) : u.reg r = s.reg r := by
  have absent := List.all_eq_true.mp
    (show PackDot.carried.all (fun r => (Person.RqContract.callR0.outs.lookup r.val).isNone) =
      true by decide +kernel) r member
  have pin := h.2.2.2 r.val r.isLt
  cases found : Person.RqContract.callR0.outs.lookup r.val with
  | none =>
    rw [found] at pin
    simpa only [Rel.regN, r.isLt, dite_true] using pin
  | some _ => simp [found] at absent

private theorem byte_at (m : Word → Byte) (a : Word) (v : Nat) :
    Machine.writeLE m a v 1 a = BitVec.ofNat 8 v := by
  simp [Machine.writeLE]

private theorem byte_other {m : Word → Byte} {a x : Word} {v : Nat} (h : x ≠ a) :
    Machine.writeLE m a v 1 x = m x := by
  apply Machine.writeLE_other
  bv_omega

def PairBytes (f u : State) : Prop :=
  u.mem (f.reg 23 - 1#64) = BitVec.ofNat 8 (byte0 f).toNat ∧
  u.mem (f.reg 23) = BitVec.ofNat 8 (byte1 f).toNat

/-- `finish_pair_progress` with the two written bytes. -/
theorem finish_pair_bytes {s : State} (pc : s.pc = 0x10e4b8) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) :
    Prefix s (fun u => ((PairFinished s u ∧ Advance.Registers s u) ∧ PersonScan.RightPair.Branch u) ∧
      PairBytes s u) := by
  intro n finish run
  obtain ⟨a, nA, ⟨⟨pcA, linkA, liveA, memA, outA, pixelsA, regsA⟩, valsA⟩, pathA, ltA, tailA⟩ :=
    even_args pc live link run
  obtain ⟨b, nB, postB, pathB, ltB, tailB⟩ :=
    requant_return pcA liveA (linkA.symm ▸ (by decide : aligned (0x10e4f4 : Word) 4)) tailA
  have outB : b.reg 23 = s.reg 23 := (rq_keep postB 23 (by decide) (by decide +kernel)).trans outA
  have raB : b.reg 1 = a.reg 1 := postB.2.2.2 1 (by decide)
  obtain ⟨c, nC, ⟨⟨pcC, linkC, liveC, memC, outC, pixelsC, regsC⟩, valsC⟩, pathC, ltC, tailC⟩ :=
    odd_args (postB.1.trans linkA) postB.2.1
      ((raB.trans linkA).symm ▸ (by decide : aligned (0x10e4f4 : Word) 4)) tailB
  obtain ⟨d, nD, postD, pathD, ltD, tailD⟩ :=
    requant_return pcC liveC (linkC.symm ▸ (by decide : aligned (0x10e480 : Word) 4)) tailC
  have outD : d.reg 23 = s.reg 23 :=
    (rq_keep postD 23 (by decide) (by decide +kernel)).trans (outC.trans outB)
  have raD : d.reg 1 = c.reg 1 := postD.2.2.2 1 (by decide)
  obtain ⟨u, m, ⟨⟨pcU, pixelsU, memU, regsU⟩, branch⟩, took, tail, less⟩ :=
    PersonScan.RightPair.writes_odd_branch (postD.1.trans linkC) postD.2.1
      ((raD.trans linkC).symm ▸ (by decide : aligned (0x10e480 : Word) 4)) tailD
  have pixelsD : d.reg 20 = s.reg 20 :=
    (rq_keep postD 20 (by decide) (by decide +kernel)).trans
      (pixelsC.trans ((rq_keep postB 20 (by decide) (by decide +kernel)).trans pixelsA))
  rw [pixelsD] at pixelsU
  have regsD : ∀ r ∈ PackDot.carried, d.reg r = s.reg r := by
    intro r member
    exact (requant_carried' postD r member).trans ((regsC r member).trans
      ((requant_carried' postB r member).trans (regsA r member)))
  have regsB : ∀ r ∈ PackDot.carried, b.reg r = s.reg r := by
    intro r member
    exact (requant_carried' postB r member).trans (regsA r member)
  have memB : b.mem = s.mem := postB.2.2.1.trans memA
  -- even byte
  have b10 : b.reg 10 = rq0 s := by
    rw [rq_a0 postB, valsA.1, valsA.2.1]
    unfold rq0 A0
    rcases valsA.2.2.2 with ⟨hz, e⟩ | ⟨hz, e⟩ <;> rw [e] <;> simp [hz]
  have memC' : c.mem = mem1 s := by
    rw [memC, memB, outB, b10, regsB 25 (by decide), regsB 27 (by decide), regsB 9 (by decide)]
    rfl
  have oddMem : oddMemT.M (envOf b) = mem1 s := by
    rw [← memC']
    rw [memC]
    rfl
  have b8 : b.reg 8 = carry s := (rq_keep postB 8 (by decide) (by decide +kernel)).trans valsA.2.2.1
  have b24 : b.reg 24 = s.reg 24 := regsB 24 (by decide)
  have z : zeroBiasT.B (envOf b) = zeroBiasT.B (envOf s) := by
    simp only [zeroBiasT, Tm.B_br, Tm.W_var, Tm.W_lit]
    change evalBr .beq (b.reg 24) 0 = evalBr .beq (s.reg 24) 0
    rw [b24]
  have c11 : c.reg 11 = M1 s := by
    rw [valsC.1]; simp only [multOT, Tm.W_ld, Tm.W_rop, Tm.W_var, Tm.W_lit, oddMem]
    change loadVal .lw (mem1 s) (evalR .add (b.reg 22) 0) = _
    rw [regsB 22 (by decide)]; rfl
  have c12 : c.reg 12 = S1 s := by
    rw [valsC.2.1]; simp only [shiftOT, Tm.W_ld, Tm.W_rop, Tm.W_var, Tm.W_lit, oddMem]
    change loadVal .lw (mem1 s) (evalR .add (b.reg 19) 0) = _
    rw [regsB 19 (by decide)]; rfl
  have c10 : c.reg 10 = A1 s := by
    unfold A1
    rcases valsC.2.2 with ⟨hz, e⟩ | ⟨hz, e⟩
    · rw [e, ← z, hz]; simp only [Tm.W_rwop, Tm.W_var, Tm.W_lit, if_true]
      change evalRW .addw (b.reg 8) 0 = _
      rw [b8]
    · rw [e, ← z, hz]
      simp only [biasOT, Tm.W_rwop, Tm.W_ld, Tm.W_rop, Tm.W_var, Tm.W_lit, oddMem]
      change evalRW .addw (evalRW .addw (loadVal .lw (mem1 s)
        (evalR .add (loadVal .ld (mem1 s) (evalR .add (b.reg 2) 96)) 0)) (b.reg 8)) 0 = _
      rw [b8, regsB 2 (by decide)]
      rfl
  have d10 : d.reg 10 = Person.RqContract.u 110 (A1 s) (M1 s) (S1 s) := by
    rw [rq_a0 postD, c10, c11, c12]
  have memD : d.mem = mem1 s := postD.2.2.1.trans memC'
  refine ⟨u, m, ⟨⟨⟨⟨⟨pcU, pixelsU⟩, ?_⟩, advance_transport' regsU outD regsD⟩, branch⟩, ?_, ?_⟩,
    pathA.trans (pathB.trans (pathC.trans (pathD.trans took))), by omega, tail⟩
  · intro x even odd
    rw [memU, outD, byte_other odd, memD]
    unfold mem1
    exact byte_other even
  · rw [memU, outD, byte_other (by bv_omega), memD]
    unfold mem1
    exact byte_at _ _ _
  · rw [memU, outD, byte_at, d10, regsD 25 (by decide), regsD 27 (by decide), regsD 9 (by decide)]
    rfl

/-- From the pair head: the dot, then `finish_pair_bytes`; the bytes over the dot return `f`. -/
theorem pair_bytes_from_head {s : State} {chunks : Nat}
    (pc : s.pc = 0x10e4a4) (live : s.exit = none) (ra : aligned (s.reg 1) 4)
    (sp : aligned (s.reg 2) 16) (positive : 0 < chunks) (bound : chunks < 2 ^ 32)
    (count : loadVal .ld s.mem (s.reg 2 + 112) = BitVec.ofNat 64 chunks) :
    Prefix s (fun u => ((PairFinished s u ∧ Advance.Registers s u) ∧ PersonScan.RightPair.Branch u) ∧
      ∃ f, PackDot.DotAtReturn s f chunks ∧ PairBytes f u) := by
  intro n finish run
  obtain ⟨d, m, dot, dotSteps, dotShorter, afterDot⟩ :=
    PackDot.dot_at_return pc live ra sp positive bound count run
  obtain ⟨dotPc, dotLive, dotLink, dotMem, dotOut, dotPixels, dotVal, dotRegs⟩ := dot
  obtain ⟨u, k, ⟨⟨⟨⟨⟨atNext, pixels⟩, frame⟩, regs⟩, branch⟩, bytes⟩, cells, progress, tail⟩ :=
    finish_pair_bytes dotPc dotLive (dotLink.symm ▸ (by decide : aligned (0x10e4b8 : Word) 4)) afterDot
  rw [dotPixels] at pixels
  refine ⟨u, k, ⟨⟨⟨⟨⟨atNext, pixels⟩, ?_⟩, advance_transport' regs dotOut dotRegs⟩, branch⟩,
    ⟨d, ⟨dotPc, dotLive, dotLink, dotMem, dotOut, dotPixels, dotVal, dotRegs⟩, bytes⟩⟩,
    dotSteps.trans cells, Nat.lt_trans progress dotShorter, tail⟩
  intro x even odd
  exact (frame x (dotOut.symm ▸ even) (dotOut.symm ▸ odd)).trans (congrFun dotMem x)

end Person.Fast.RightCellReplay
