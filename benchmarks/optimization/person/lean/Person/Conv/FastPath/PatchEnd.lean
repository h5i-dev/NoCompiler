import Person.Conv.FastPath.PatchRun
import Person.Conv.Guard.Image
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # Where the patch hands over to the body (the guard true)

From the patch's entry, with the guard's facts and its result nonzero, the patch and the guard
(`codeI` over `DI`, loop-free) run to the body's entry `0x10e2e0`. The exploration's ends
(`patchOuts`) are checked (`ends_ok`): the return address is the patch's `0x10e078`, `sp` is 96
below the entry's, `a0`–`a6` are the entry's, every store lies in the 112 bytes below the entry
`sp` (the patch's 96-byte frame and the guard's 16), and the 8 bytes at `sp + 0, 8, 16` (the body's stack arguments) and `sp + 24` (the saved
`ra`) read the entry's stack arguments and `ra`. `patch_end` gives these facts of the run's last
state (`runsWith_end`). -/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Person.ConvGuard
open NoCompiler NoCompiler.Rel

/-- The end `sp`. -/
def spE : Tm := .rop .add (.var 2) (.lit (0#64 - 96#64))

/-- The 8 bytes at `spE + k` resolve to the term `v`. -/
def readsAs (o : NoCompiler.Rel.Side × Path) (k : Nat) (v : Tm) : Bool :=
  norm (resolveP decTr o.2 .ld o.1.mem (.rop .add spE (.lit (BitVec.ofNat 64 k)))) == norm v

/-- The entry's 8 bytes at `sp + k`. -/
def entryAt (k : Nat) : Tm := .ld .ld (.mvar 0) (.rop .add (.var 2) (.lit (BitVec.ofNat 64 k)))

def endFull (o : NoCompiler.Rel.Side × Path) : Bool :=
  endOk o && base o.1.mem == .mvar 0 && (stores o.1.mem).all (fun p => inZone 112 p.1 p.2) &&
    [0, 8, 16].all (fun k => readsAs o k (entryAt k)) && readsAs o 24 (.var 1)

set_option maxHeartbeats 0 in
theorem ends_ok : patchOuts.map (·.all endFull) = some true := by native_decide


/-- The facts of the hand-over state. -/
structure EndFacts (s u : State) : Prop where
  pc : u.pc = 0x10e2e0#64
  live : u.exit = none
  ra : regN u 1 = 0x10e078#64
  sp : regN u 2 = regN s 2 + (0#64 - 96#64)
  args : ∀ i, i < 7 → regN u (10 + i) = regN s (10 + i)
  frame : ∀ x, ¬ (zoneRegion (regN s 2) 112).mem x → u.mem x = s.mem x
  stackArgs : ∀ k ∈ [0, 8, 16], loadVal .ld u.mem (regN s 2 + (0#64 - 96#64) + BitVec.ofNat 64 k) =
    loadVal .ld s.mem (regN s 2 + BitVec.ofNat 64 k)
  savedRa : loadVal .ld u.mem (regN s 2 + (0#64 - 96#64) + BitVec.ofNat 64 24) = regN s 1

theorem endFull_sound {s u : State} {o : NoCompiler.Rel.Side × Path} (h : endFull o = true)
    (hp : o.2.Holds (entryEnv s))
    (hr : Gen.Rep (traceMach s.trace) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (entryEnv s) o.1 u) : EndFacts s u := by
  simp only [endFull, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hok, hbase⟩, hst⟩, hk⟩, h24⟩ := h
  simp only [endOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨hpc, hra⟩, hsp⟩, hargs⟩ := hok
  simp only [beq_iff_eq] at hbase
  rw [List.all_eq_true] at hst
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hk
  obtain ⟨hk0, hk8, hk16⟩ := hk
  obtain ⟨rpc, rlive, rregs, -, rmem, -⟩ := hr
  have hd := decArithWith_sound (refutesT_sound runTrI.table runTrI.search)
  have hm : u.mem = Tm.M (entryEnv s) o.1.mem := rmem
  have rd : ∀ k v, readsAs o k v = true → loadVal .ld u.mem (regN s 2 + (0#64 - 96#64) +
      BitVec.ofNat 64 k) = v.W (entryEnv s) := by
    intro k v hk
    simp only [readsAs, beq_iff_eq] at hk
    have := resolveP_eval hd hp .ld o.1.mem (.rop .add spE (.lit (BitVec.ofNat 64 k)))
    have same := calc
      v.W (entryEnv s) = (norm v).W (entryEnv s) := (norm_W _ _).symm
      _ = (norm (resolveP decTr o.2 .ld o.1.mem (.rop .add spE (.lit (BitVec.ofNat 64 k))))).W
        (entryEnv s) := congrArg (fun t : Tm => t.W (entryEnv s)) hk.symm
      _ = (resolveP decTr o.2 .ld o.1.mem (.rop .add spE (.lit (BitVec.ofNat 64 k)))).W
        (entryEnv s) := norm_W _ _
    rw [same, show ∀ t : Tm, t.W (entryEnv s) = (t.eval (entryEnv s)).W from fun _ => rfl, this]
    rw [hm]
    simp [Tm.eval, spE, evalR, entryEnv]
  refine ⟨?_, rlive, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc] at rpc; exact rpc
  · have := rregs 1 (by decide); rw [hra] at this; exact this
  · have := rregs 2 (by decide); rw [hsp] at this
    simp [spE, Tm.W, Tm.eval, evalR, entryEnv] at this
    exact this
  · intro i hi
    have := rregs (10 + i) (by omega); rw [hargs i (List.mem_range.mpr hi)] at this
    simp [Tm.W, Tm.eval, entryEnv] at this
    exact this
  · intro x hx
    change (traceMach s.trace).mem u = _ at rmem
    rw [show u.mem = (traceMach s.trace).mem u from rfl, rmem, M_of_not_stores, hbase]
    · rfl
    · intro p hp'
      have := inZone_sound (entryEnv s) (hst p hp') (x := x)
      exact Nat.le_of_not_lt fun hl => hx (this hl)
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · rw [rd 0 _ hk0]; simp [entryAt, Tm.W, Tm.eval, evalR, entryEnv]
    · rw [rd 8 _ hk8]; simp [entryAt, Tm.W, Tm.eval, evalR, entryEnv]
    · rw [rd 16 _ hk16]; simp [entryAt, Tm.W, Tm.eval, evalR, entryEnv]
  · rw [rd 24 _ h24]; rfl

/-- **The patch with the guard true reaches the body's entry**, in the state `EndFacts` describes. -/
theorem patch_end {s : State} (hpc : s.pc = eI) (hlive : s.exit = none)
    (hret : ¬ DI.mem (s.reg Reg.ra)) (hra : aligned (s.reg Reg.ra) 4) (hpre : runTrI.Pre s) :
    ∃ u, Run codeI DI s u ∧ EndFacts s u := by
  have he := ends_ok
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨outs, hx, hall⟩ := he
  have hexits : runTrI.exits.all (fun p => !NoCompiler.ISA.RV64.Rel.Lowered.isa.inDom DI p) = true := by native_decide
  obtain ⟨o, ho, hp, u, hr, run⟩ := runsWith_end (decArithWith_sound (refutesT_sound runTrI.table
    runTrI.search)) hx hexits hpc hlive hret hra hpre
  exact ⟨u, run, endFull_sound (List.all_eq_true.mp hall o ho) hp hr⟩

end Person.ConvGuard
