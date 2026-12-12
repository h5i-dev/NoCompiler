import NoCompiler.ISA.Armv7EM.Rel.Main
open NoCompiler.ISA.Armv7EM

/-!
Shared scaffolding for the 32-bit wraparound tests of the Thumb-2 relational checker
(`NoCompiler.ISA.Armv7EM.Rel.check`, the shared `NoCompiler.ISA.RV64.Rel.Gen` instantiated for ARMv7E-M).

Each test is a pair of tiny hand-assembled Thumb-2 functions (encodings from
`llvm-mc -triple=thumbv7em-none-eabi -mcpu=cortex-m4 -show-encoding`) at the same base address,
compared on `r0`, the AAPCS32 callee-saved registers and every memory byte (`zone = 0`). The
checker's `Bool` result is evaluated by the kernel (`decide +kernel`) on these small terms; every
test module holds a few theorems only, so elaboration stays far below the 8 GiB cap.

The symbolic state keeps 32-bit registers zero-extended in 64-bit terms, so each test pins one
place where 64-bit reasoning would differ from the ARMv7E-M machine (`Armv7em.Machine`).
-/
namespace RelTests.Armv7emWrap
open NoCompiler NoCompiler.ISA.Armv7EM NoCompiler.ISA.Armv7EM.Typed

def base : Addr32 := 0x1000#32

/-- A code image of the given halfwords at `base`. -/
def code (hws : List Halfword) : NoCompiler.ISA.Armv7EM.Code := ⟨base, hws.toArray⟩

/-- The code domain of `hws` at `base`. -/
def dom (hws : List Halfword) : Dom32 := [(base, 2 * hws.length)]

/-- Compare `r0` (plus callee-saved registers) and all memory. -/
def cert : NoCompiler.Rel.Cert := { outs := [⟨0, by decide⟩], zone := 0 }

/-- The relational checker on two functions entered at `base`. -/
def relCheck (L R : List Halfword) : Bool :=
  NoCompiler.ISA.Armv7EM.Rel.check NoCompiler.ISA.Armv7EM.Profile.base (code L) (dom L) base (code R) (dom R) base cert

/-- What an accepted pair proves (`NoCompiler.ISA.Armv7EM.Rel.check_sound`). -/
abbrev Equiv (L R : List Halfword) : Prop :=
  NoCompiler.ISA.Armv7EM.Rel.PartialEquiv NoCompiler.ISA.Armv7EM.Profile.base (code L) (dom L) base (code R) (dom R) base
    (NoCompiler.ISA.Armv7EM.Rel.Pre NoCompiler.ISA.Armv7EM.Profile.base cert) (NoCompiler.ISA.Armv7EM.Rel.obsOf cert)

theorem equiv_of_check {L R : List Halfword} (h : relCheck L R = true) : Equiv L R :=
  NoCompiler.ISA.Armv7EM.Rel.check_sound h

/-! ### Rejection by a concrete counterexample

`relCheck L R = false` evaluated by the kernel replays the checker's refutation searches to their
end where they fail (deciding an IT condition of one side under the other's path, and the pair of
returns that differ): `SignedCmp.slt_ult` and `Extend.asr31_lsr31` need more than 4 GiB that way.
`relCheck_false_of_counter` runs no checker: it takes a concrete entry state the equivalence theorem
covers, from which both functions finish (`runF`, a small interpreter of pure instructions, sound
for `Run`: `runF_run`) with an observed register different. An accepted pair would be equivalent
(`NoCompiler.ISA.Armv7EM.Rel.check_sound`), so the check must reject. The kernel only executes the two functions
on concrete words. -/

/-- One step of `c` from `s` on a pure instruction (one that accesses no memory), as `Step` takes
    it; `none` otherwise. -/
def step1 (c : NoCompiler.ISA.Armv7EM.Code) (s : NoCompiler.ISA.Armv7EM.State) : Option NoCompiler.ISA.Armv7EM.State :=
  if s.halted then none else
  match c.instr s.pc with
  | none => none
  | some i => match access NoCompiler.ISA.Armv7EM.Profile.base i s with
    | .pure => exec NoCompiler.ISA.Armv7EM.Profile.base i s
    | _ => none

/-- Run `c` from `s` while inside `D`, at most `n` steps: the state where the run leaves `D`. -/
def runF (c : NoCompiler.ISA.Armv7EM.Code) (D : Dom32) : Nat → NoCompiler.ISA.Armv7EM.State → Option NoCompiler.ISA.Armv7EM.State
  | 0, _ => none
  | n + 1, s => if D.mem s.pc ∧ s.halted = false then (step1 c s).bind (runF c D n) else some s

theorem runF_run {c : NoCompiler.ISA.Armv7EM.Code} {D : Dom32} :
    ∀ (n : Nat) (s s' : NoCompiler.ISA.Armv7EM.State), runF c D n s = some s' → NoCompiler.ISA.Armv7EM.Rel.Run NoCompiler.ISA.Armv7EM.Profile.base c D s s'
  | 0, _, _, h => by simp [runF] at h
  | n + 1, s, s', h => by
    simp only [runF] at h
    split at h
    · rename_i hin
      cases h1 : step1 c s with
      | none => simp [h1] at h
      | some s1 =>
        simp only [h1, Option.bind_some] at h
        refine Core.Run.step hin ?_ (runF_run n s1 s' h)
        simp only [step1] at h1
        split at h1
        · cases h1
        · rename_i hhalt
          split at h1
          · cases h1
          · rename_i i hi
            split at h1
            · rename_i hacc
              exact Step.exec (by simpa using hhalt) hi (by simp [NoCompiler.ISA.Armv7EM.InstrOk, hacc]) h1
            · cases h1
    · rename_i hout
      cases h
      exact Core.Run.done hout

/-- A running entry state at `base` outside any IT block, with `lr = 0x2001` (a Thumb return to
    0x2000, outside both domains), `sp = 0x20000000`, `r0`, `r1` given, the other registers, the
    flags and memory zero. -/
def entryState (r0 r1 : Word32) : NoCompiler.ISA.Armv7EM.State where
  regs := fun r => if r = 0 then r0 else if r = 1 then r1 else if r = NoCompiler.ISA.Armv7EM.Reg4.lr then 0x2001#32
    else if r = NoCompiler.ISA.Armv7EM.Reg4.sp then 0x20000000#32 else 0#32
  pc := base
  flagN := false
  flagZ := false
  flagC := false
  flagV := false
  flagQ := false
  itState := 0#8
  mem := fun _ => 0#8

/-- From `s` (an entry the theorem covers) both functions finish and an observed register
    differs. -/
def counter (L R : List Halfword) (s : NoCompiler.ISA.Armv7EM.State) : Bool :=
  decide (s.pc = base) && !s.halted && s.itState == 0#8 && (s.reg NoCompiler.ISA.Armv7EM.Reg4.lr).getLsbD 0 &&
    decide ((s.reg NoCompiler.ISA.Armv7EM.Reg4.lr).toNat < 0xF0000000) &&
    !decide ((dom L).mem (returnPc (s.reg NoCompiler.ISA.Armv7EM.Reg4.lr))) &&
    !decide ((dom R).mem (returnPc (s.reg NoCompiler.ISA.Armv7EM.Reg4.lr))) &&
    decide (cert.zone ≤ (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat) &&
    match runF (code L) (dom L) 64 s, runF (code R) (dom R) 64 (s.setPc base) with
    | some sL, some sR => (NoCompiler.ISA.Armv7EM.Rel.obsOf cert).outs.any fun r => sL.reg r != sR.reg r
    | _, _ => false

/-- Rejection from a concrete counterexample (see above). -/
theorem relCheck_false_of_counter {L R : List Halfword} (s : NoCompiler.ISA.Armv7EM.State) (h : counter L R s = true) :
    relCheck L R = false := by
  cases hc : relCheck L R with
  | false => rfl
  | true =>
    exfalso
    have he := equiv_of_check hc
    simp only [counter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq,
      decide_eq_false_iff_not] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpc, hh⟩, hit⟩, hlr⟩, hlr2⟩, hrl⟩, hrr⟩, hz⟩, hrun⟩ := h
    split at hrun
    · rename_i sL sR h1 h2
      obtain ⟨r, hr, hne⟩ := List.any_eq_true.1 hrun
      have hobs := he s sL sR ⟨hpc, ⟨hh, hit, hlr, hlr2, hrl, hrr, hz⟩,
        fun f hf => by simp [cert] at hf⟩ (runF_run _ _ _ h1) (runF_run _ _ _ h2)
      exact (bne_iff_ne.1 hne) (hobs.2.2.2.2.1 r (List.mem_append_left _ hr))
    · cases hrun

end RelTests.Armv7emWrap
