import RelTests.Armv7emCall
import RelTests.Armv7emLoop
import NoCompiler.Armv7em.Rel.Main
import NoCompiler.Armv7em.Sound.Main

/-!
Relational equivalence of real linked Cortex-M4 and Cortex-M7 Thumb-2 ELFs
(`fixtures/armv7em`, clang/lld 15) through the shared relational checker `Rel.Gen`
(`Armv7em.Rel.check` + `Armv7em.Rel.check_sound`), combined with unary typed safety/termination
(`Armv7em.Fn.check` + `Fn.check_sound`) via `Armv7em.Rel.equiv_of_meets` / `equiv_of_exec`.

No fixture-specific instruction replay and no manual functional reference proof appear anywhere
in this file.

Certified real ELF function pairs (Cortex-M4 vs Cortex-M7):
1. `init_pair` (0x8000016, 26 bytes on both):
   - M4: `movw r0,#0; movt r0,#0x2000; movw r1,#8; ldrd r2,r0,[r0]; movt r1,#0x2000;
          strd r2,r0,[r1]; bx lr`
   - M7: `movw r0,#0; movw r1,#8; movt r0,#0x2000; movt r1,#0x2000;
          ldr r2,[r0]; str r2,[r1]; ldr r0,[r0,#4]; str r0,[r1,#4]; bx lr`
   The checker automatically discharges the non-aliasing store-to-load bypass between
   `buf_dst = 0x20000008` and `buf_src + 4 = 0x20000004` and proves equal `r0..r2`, all
   AAPCS32 callee-saved registers, all memory bytes, `pc`, `halted`, and `itState = 0#8`.
   Total equivalence is proved under `loans = ⟨[⟨src, 8⟩], [⟨dst, 8⟩]⟩` and any `P` with
   `loans.le P`.
2. `sum_words` (M4 0x800004c 24B with loop-head `nop` vs M7 0x800004c 22B without `nop`):
   mixed-width `cbz`, `nop`, pre-indexed `ldr r3, [r2, #4]!`, `subs`, `bne`, and a loop cut.
3. `fill_words` (M4 0x8000064 18B vs M7 0x8000062 18B):
   `cmp r1, #0; it eq; bxeq lr` (conditional return inside an IT block), pre-indexed
   `str r2, [r0, #4]!`, `subs`, `bne`, and a loop cut.

Rejected incorrect variants (proved `= false` by `decide +kernel`):
- Overlapping destination (`movw r1, #4` on M7: `dst = 0x20000004` aliases `src + 4`).
- Wrong stored word (`str r2, [r1, #4]` instead of `str r0, [r1, #4]` on M7).
- Clobbered AAPCS32 callee-saved register (`ldr r4, [r0]` on M7).
- Conditional return / IT fallthrough leaving the code domain (`it eq` before `bx lr` on M7).
-/
namespace RelTests.Armv7emEquiv
open NoCompiler NoCompiler.Armv7em NoCompiler.Armv7em.Rel RelTests.Armv7emCall
open NoCompiler.Typed (Sig IExpr Constr)

/-! ## 1. `init_pair` (Cortex-M4 vs Cortex-M7 linked ELFs) -/

def dom : Dom32 := [(0x8000016#32, 0x1a)]

/-- Relational certificate for `init_pair`: compares `r0, r1, r2` (plus `r3, r12, lr`), all
    AAPCS32 callee-saved registers (`r4..r11, sp`), and every memory byte (`zone = 0`). -/
def initPairCert : NoCompiler.Rel.Cert where
  outs := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
           ⟨3, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩]
  zone := 0

/-- Shared `Rel.Gen` certificate check on the actual linked Cortex-M4 and Cortex-M7 ELF bytes. -/
theorem initPair_rel_ok :
    Armv7em.Rel.check Profile.base
      CortexM4Kernels.image dom 0x8000016#32
      CortexM7Kernels.image dom 0x8000016#32
      initPairCert = true := by
  decide +kernel

/-- Partial equivalence lifted directly from `Armv7em.Rel.check_sound`. -/
theorem initPair_partialEquiv :
    Armv7em.Rel.PartialEquiv Profile.base
      CortexM4Kernels.image dom 0x8000016#32
      CortexM7Kernels.image dom 0x8000016#32
      (Armv7em.Rel.Pre Profile.base initPairCert) (obsOf initPairCert) :=
  Armv7em.Rel.check_sound initPair_rel_ok

/-! ### Unary typed safety & termination for `init_pair` via `Armv7em.Fn.check` -/

private def regVarInit : List (Reg4 × Typed.Var) :=
  [(14, 0), (4, 1), (5, 2), (6, 3), (7, 4), (8, 5), (9, 6), (10, 7), (11, 8), (13, 9)]

private def keptInit : List (Reg4 × IExpr) := regVarInit.map fun (r, v) => (r, .var v)

private def constBorrow (addr : Int) (n : Int) (m : Typed.Mode) : Typed.Borrow :=
  ⟨⟨.tt, .bytes ⟨.lit addr, .lit n, m, false, []⟩⟩, []⟩

/-- Exact non-aliasing permission contract: read 8 bytes at `src = 0x20000000`, write 8 bytes
    at `dst = 0x20000008`, 0 bytes of stack. -/
def sigInitPair : Sig :=
  { borrow := [constBorrow 0x20000000 8 .ro, constBorrow 0x20000008 8 .rw] }

def fnInitPairM4 : Fn where
  sig := sigInitPair
  entry := 0x8000016#32
  offsets := [0, 4, 8, 12, 16, 20, 24, 26]
  regVar := regVarInit
  fresh := 10
  types :=
    [(0, { regs := keptInit }),
     (1, { regs := keptInit ++ [(0, .lit 0)] }),
     (2, { regs := keptInit ++ [(0, .lit 0x20000000)] }),
     (3, { regs := keptInit ++ [(0, .lit 0x20000000), (1, .lit 8)] }),
     (4, { regs := keptInit ++ [(1, .lit 8)] }),
     (5, { regs := keptInit ++ [(1, .lit 0x20000008)] }),
     (6, { regs := keptInit })]

def fnInitPairM7 : Fn where
  sig := sigInitPair
  entry := 0x8000016#32
  offsets := [0, 4, 8, 12, 16, 18, 20, 22, 24, 26]
  regVar := regVarInit
  fresh := 10
  types :=
    [(0, { regs := keptInit }),
     (1, { regs := keptInit ++ [(0, .lit 0)] }),
     (2, { regs := keptInit ++ [(0, .lit 0), (1, .lit 8)] }),
     (3, { regs := keptInit ++ [(0, .lit 0x20000000), (1, .lit 8)] }),
     (4, { regs := keptInit ++ [(0, .lit 0x20000000), (1, .lit 0x20000008)] }),
     (5, { regs := keptInit ++ [(0, .lit 0x20000000), (1, .lit 0x20000008)] }),
     (6, { regs := keptInit ++ [(0, .lit 0x20000000), (1, .lit 0x20000008)] }),
     (7, { regs := keptInit ++ [(1, .lit 0x20000008)] }),
     (8, { regs := keptInit })]

theorem initPair_m4_ok : fnInitPairM4.check Profile.base CortexM4Kernels.image = true := by
  decide +kernel

theorem initPair_m7_ok : fnInitPairM7.check Profile.base CortexM7Kernels.image = true := by
  decide +kernel

theorem initPair_m4_meets (T : TokEnv32) :
    Meets Profile.base CortexM4Kernels.image dom 0x8000016#32 T sigInitPair :=
  Fn.check_sound fnInitPairM4 CortexM4Kernels.image T initPair_m4_ok

theorem initPair_m7_meets (T : TokEnv32) :
    Meets Profile.base CortexM7Kernels.image dom 0x8000016#32 T sigInitPair :=
  Fn.check_sound fnInitPairM7 CortexM7Kernels.image T initPair_m7_ok

private def emptyTokEnv : TokEnv32 := fun _ =>
  { inv := fun _ _ => True, local_ := fun _ _ _ _ h => h }

private def emptyFp : TokFp32 := fun _ => []

private theorem specPerm_le_loans (s : State) :
    ((Sig32.spec sigInitPair emptyTokEnv).perm (fun _ => 0, emptyFp) s).le loans := by
  constructor
  · intro x hx
    rcases hx with ⟨r, hr, hmem⟩
    simp only [Sig32.spec, Spec.perm, Sig32.readRegions, Sig32.writeRegions, sigInitPair,
      constBorrow, List.mem_append, List.filterMap, List.mem_cons, List.not_mem_nil, or_false,
      Spec.stackRegion] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨⟨src, 8⟩, by simp [loans], by simpa [src] using hmem⟩
    · exact ⟨⟨dst, 8⟩, by simp [loans], by simpa [dst] using hmem⟩
    · simp [Region32.mem] at hmem
  · intro x hx
    rcases hx with ⟨r, hr, hmem⟩
    simp only [Sig32.spec, Spec.perm, Sig32.writeRegions, sigInitPair, constBorrow,
      List.mem_append, List.filterMap, List.mem_cons, List.not_mem_nil, or_false,
      Spec.stackRegion] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨dst, 8⟩, by simp [loans], by simpa [dst] using hmem⟩
    · simp [Region32.mem] at hmem

private theorem initPair_protected (c : Code) (hc : c.base = 0x8000000#32)
    (hlen : c.hws.size < 0x1000000) (s : State) :
    Protected c ((Sig32.spec sigInitPair emptyTokEnv).perm (fun _ => 0, emptyFp) s) := by
  intro a ha hwr
  have hle := (specPerm_le_loans s).2 a hwr
  rcases hle with ⟨r, hr, hmem⟩
  simp only [loans, List.mem_singleton] at hr; subst hr
  simp only [Code.covers, hc] at ha
  simp only [Region32.mem, dst] at hmem
  have haLt := a.isLt
  simp [BitVec.toNat_sub] at ha hmem
  omega

/-- **Total equivalence of `init_pair` (Cortex-M4 vs Cortex-M7 linked ELFs)** under any parent
    permission `P` covering `loans = ⟨[⟨src, 8⟩], [⟨dst, 8⟩]⟩`.
    Both runs terminate safely under `P` and agree on `pc`, `halted = false`, `itState = 0#8`,
    `r0..r3`, `r12`, `lr`, all AAPCS32 callee-saved registers (`r4..r11, sp`), and every memory
    byte (`zone = 0`). -/
theorem initPair_equiv {P : Perm32} (le : loans.le P) (s : State)
    (he : Entry dom 0x8000016#32 s) :
    (∃ sL sR, Core.Run (Step Profile.base CortexM4Kernels.image P) (InD dom) s sL ∧
      Core.Run (Step Profile.base CortexM7Kernels.image P) (InD dom) s sR) ∧
    (∀ sL sR, Core.Run (Step Profile.base CortexM4Kernels.image P) (InD dom) s sL →
      Core.Run (Step Profile.base CortexM7Kernels.image P) (InD dom) s sR →
      (obsOf initPairCert).Eq s sL sR) := by
  have hpre : (Sig32.spec sigInitPair emptyTokEnv).pre (fun _ => 0, emptyFp) s := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [sigInitPair]
    · simp [sigInitPair, Constr.holds, Constr.eval]
    · intro b hb
      simp only [sigInitPair, constBorrow, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;>
        exact ⟨trivial, by decide, by decide, by simp [IExpr.eval]⟩
    · intro _ _ _; trivial
    · simp [sigInitPair, constBorrow, Region32.disjoint, Region32.mem, IExpr.eval]
      intro x hx1 hx2
      have := x.isLt
      simp [BitVec.toNat_sub] at hx1 hx2
      omega
  have hprotL := initPair_protected CortexM4Kernels.image rfl (by decide) s
  have hprotR := initPair_protected CortexM7Kernels.image rfl (by decide) s
  have hpeL : ((Sig32.spec sigInitPair emptyTokEnv).perm (fun _ => 0, emptyFp) s).le P :=
    ⟨fun x hx => le.1 x ((specPerm_le_loans s).1 x hx),
     fun x hx => le.2 x ((specPerm_le_loans s).2 x hx)⟩
  have xL : Exec Profile.base CortexM4Kernels.image P dom
      ((Sig32.spec sigInitPair emptyTokEnv).Done (fun _ => 0, emptyFp) s) s :=
    Core.Reach.mono (fun _ _ h => Step.mono hpeL h)
      (initPair_m4_meets emptyTokEnv (fun _ => 0, emptyFp) s he hpre hprotL)
  have xR : Exec Profile.base CortexM7Kernels.image P dom
      ((Sig32.spec sigInitPair emptyTokEnv).Done (fun _ => 0, emptyFp) s) s :=
    Core.Reach.mono (fun _ _ h => Step.mono hpeL h)
      (initPair_m7_meets emptyTokEnv (fun _ => 0, emptyFp) s he hpre hprotR)
  have hsetPc : s.setPc 0x8000016#32 = s := by
    cases s with | mk regs pc fN fZ fC fV fQ it mem halted =>
      simp only [State.setPc]; congr; exact he.pc.symm
  have hrelPre : Armv7em.Rel.Pre Profile.base initPairCert s := by
    simp [Armv7em.Rel.Pre, Rel.Gen.Pre, initPairCert, Rel.Path.Holds, Rel.factsPath]
  have htot := Armv7em.Rel.equiv_of_exec initPair_partialEquiv s xL
    (by simpa [hsetPc] using xR) he.pc
    ⟨he.live, he.itClear, he.lrThumb, he.lrNotExc, he.retOutside, he.retOutside, Nat.zero_le _⟩
    hrelPre
  have hPtop : P.le Perm32.top := ⟨fun x _ => Perm32.top_readable x, fun x _ => Perm32.top_writable x⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨sL, hrunL, _⟩ := Core.Exec.run xL
    obtain ⟨sR, hrunR, _⟩ := Core.Exec.run xR
    exact ⟨sL, sR, hrunL, hrunR⟩
  · intro sL sR hL hR
    have hLtop : Run Profile.base CortexM4Kernels.image dom s sL :=
      Core.Run.mono (fun _ _ h => Step.mono hPtop h) hL
    have hRtop : Run Profile.base CortexM7Kernels.image dom (s.setPc 0x8000016#32) sR := by
      rw [hsetPc]; exact Core.Run.mono (fun _ _ h => Step.mono hPtop h) hR
    exact htot.2.2.2 sL sR hLtop hRtop

/-! ## 2. Real ELF loop kernels (`sum_words` and `fill_words`, M4 vs M7) -/

private def keptCutRegs : List (NoCompiler.Reg × NoCompiler.Rel.Tm) :=
  Armv7em.Rel.keepRegs.map (fun r => (r, .var r.val)) ++ [(⟨14, by decide⟩, .var 14)]

/-- `sum_words`: M4 (0x800004c, 24B with loop-head alignment `nop`) vs M7 (0x800004c, 22B). -/
def sumDomM4 : Dom32 := [(0x800004c#32, 24)]
def sumDomM7 : Dom32 := [(0x800004c#32, 22)]

def sumWordsCert : NoCompiler.Rel.Cert where
  outs := [⟨0, by decide⟩]
  zone := 0
  cuts := [{
    pcL := 0x8000054#64
    pcR := 0x8000052#64
    vars := [32, 33, 34]
    regsL := [(⟨0, by decide⟩, .var 32), (⟨1, by decide⟩, .var 33), (⟨2, by decide⟩, .var 34)] ++ keptCutRegs
    regsR := [(⟨0, by decide⟩, .var 32), (⟨1, by decide⟩, .var 33), (⟨2, by decide⟩, .var 34)] ++ keptCutRegs
  }]

theorem sumWords_rel_ok :
    Armv7em.Rel.check Profile.base
      CortexM4Kernels.image sumDomM4 0x800004c#32
      CortexM7Kernels.image sumDomM7 0x800004c#32
      sumWordsCert = true := by
  decide +kernel

theorem sumWords_partialEquiv :
    Armv7em.Rel.PartialEquiv Profile.base
      CortexM4Kernels.image sumDomM4 0x800004c#32
      CortexM7Kernels.image sumDomM7 0x800004c#32
      (Armv7em.Rel.Pre Profile.base sumWordsCert) (obsOf sumWordsCert) :=
  Armv7em.Rel.check_sound sumWords_rel_ok

/-- `fill_words`: M4 (0x8000064, 18B) vs M7 (0x8000062, 18B), exercising `cmp; it eq; bxeq lr`
    (conditional return inside an IT block) and pre-indexed `str r2, [r0, #4]!`. -/
def fillDomM4 : Dom32 := [(0x8000064#32, 18)]
def fillDomM7 : Dom32 := [(0x8000062#32, 18)]

def fillWordsCert : NoCompiler.Rel.Cert where
  outs := []
  zone := 0
  cuts := [{
    pcL := 0x800006c#64
    pcR := 0x800006a#64
    vars := [32, 33]
    regsL := [(⟨0, by decide⟩, .var 32), (⟨1, by decide⟩, .var 33), (⟨2, by decide⟩, .var 2)] ++ keptCutRegs
    regsR := [(⟨0, by decide⟩, .var 32), (⟨1, by decide⟩, .var 33), (⟨2, by decide⟩, .var 2)] ++ keptCutRegs
  }]

theorem fillWords_rel_ok :
    Armv7em.Rel.check Profile.base
      CortexM4Kernels.image fillDomM4 0x8000064#32
      CortexM7Kernels.image fillDomM7 0x8000062#32
      fillWordsCert = true := by
  decide +kernel

theorem fillWords_partialEquiv :
    Armv7em.Rel.PartialEquiv Profile.base
      CortexM4Kernels.image fillDomM4 0x8000064#32
      CortexM7Kernels.image fillDomM7 0x8000062#32
      (Armv7em.Rel.Pre Profile.base fillWordsCert) (obsOf fillWordsCert) :=
  Armv7em.Rel.check_sound fillWords_rel_ok

/-! ## 3. Rejected incorrect variants (negative tests) -/

private def patchHw (c : Code) (idx : Nat) (hw : Halfword) : Code :=
  { c with hws := c.hws.set! idx hw }

/-- Incorrect variant 1 (aliasing bug): M7 writes to `0x20000004` (`movw r1, #4` instead of `#8`),
    overlapping `buf_src + 4`. The interleaved second load reads the overwritten word, breaking
    equivalence with M4's `ldrd`/`strd`. Rejected by `Armv7em.Rel.check`. -/
def m7AliasingDst : Code := patchHw CortexM7Kernels.image 14 0x0104#16

theorem reject_aliasing_dst :
    Armv7em.Rel.check Profile.base
      CortexM4Kernels.image dom 0x8000016#32
      m7AliasingDst dom 0x8000016#32
      initPairCert = false := by
  decide +kernel

/-- Incorrect variant 2 (wrong stored word): M7 stores `r2` twice (`str r2, [r1, #4]` = `0x604a`
    instead of `str r0, [r1, #4]` = `0x6048`). Rejected by `Armv7em.Rel.check`. -/
def m7WrongStore : Code := patchHw CortexM7Kernels.image 22 0x604a#16

theorem reject_wrong_store :
    Armv7em.Rel.check Profile.base
      CortexM4Kernels.image dom 0x8000016#32
      m7WrongStore dom 0x8000016#32
      initPairCert = false := by
  decide +kernel

/-- Incorrect variant 3 (AAPCS32 callee-saved clobber): M7 loads into `r4` (`0x6804`) instead of
    `r2` (`0x6802`), clobbering a callee-saved register. Rejected by `Armv7em.Rel.check`. -/
def m7ClobberR4 : Code := patchHw CortexM7Kernels.image 19 0x6804#16

theorem reject_clobber_r4 :
    Armv7em.Rel.check Profile.base
      CortexM4Kernels.image dom 0x8000016#32
      m7ClobberR4 dom 0x8000016#32
      initPairCert = false := by
  decide +kernel

/-- Incorrect variant 4 (broken IT block / conditional return): replaces M7's final `str`
    before `bx lr` with `it eq` (`0xbf08`), turning `bx lr` into conditional `bxeq lr` whose
    false path falls out of `dom` without returning. Rejected by `Armv7em.Rel.check`. -/
def m7BadIT : Code := patchHw CortexM7Kernels.image 22 0xbf08#16

theorem reject_bad_it :
    Armv7em.Rel.check Profile.base
      CortexM4Kernels.image dom 0x8000016#32
      m7BadIT dom 0x8000016#32
      initPairCert = false := by
  decide +kernel

/-! ## 4. Axiom audit -/

#print axioms initPair_partialEquiv
#print axioms initPair_equiv
#print axioms sumWords_partialEquiv
#print axioms fillWords_partialEquiv

end RelTests.Armv7emEquiv
