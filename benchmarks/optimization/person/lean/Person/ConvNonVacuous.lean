import Person.ConvGuardCode
import NoCompiler.Rel.Checker.Soundness
import NoCompiler.ISA.RV64.Typed.Sem
import Person.ConvPreL

/-! # Non-vacuity: one concrete entry state meets every entry assumption

The e2e theorem (`Person.ConvHotMain`) assumes, at ConvPerChannel's entry, `Hyp` (the guard's
layout), `Pt` (here: the typed precondition of `sig_conv_orig`, the hypothesis `hexL_of_meets`
consumes) and, on the fast path, `Guard`. If these contradicted each other the theorem would
hold vacuously. `s0` is one consistent entry state, built by hand from a real layer of the person
detection model (MobileNet v1 0.25 at 96×96, the first pointwise convolution: 48×48×8 → 16,
stride 1, pad 0, input offset 128). Addresses are free; only their consistency matters: the
shapes and `ConvParams` are the caller's locals above `sp`, the arrays and the output in the
arena far below the stack.

`sig_conv_orig` is the Rust export's term (`nocompiler-typed check --export-lean` of
`conv/conv_orig.typed.s`, person/conv-typed d89a064f), copied verbatim.
-/

namespace Person.ConvNonVacuous
open NoCompiler NoCompiler.Typed NoCompiler.Rel

def sig_conv_orig : Sig :=
  { params := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], inRegs := [(10, ⟨0, [(1, 0)]⟩), (11, ⟨0, [(1, 1)]⟩), (12, ⟨0, [(1, 2)]⟩), (13, ⟨0, [(1, 3)]⟩), (14, ⟨0, [(1, 4)]⟩), (15, ⟨0, [(1, 5)]⟩), (16, ⟨0, [(1, 6)]⟩), (2, ⟨0, [(1, 7)]⟩)], borrow := [{ cap := { guard := .tt, kind := .bytes { base := ⟨0, [(1, 0)]⟩, len := ⟨48, []⟩, mode := .ro, heap := false, fields := [] } }, outFields := [] }, { cap := { guard := .tt, kind := .bytes { base := ⟨0, [(1, 1)]⟩, len := ⟨0, [(4, 14)]⟩, mode := .ro, heap := false, fields := [] } }, outFields := [] }, { cap := { guard := .tt, kind := .bytes { base := ⟨0, [(1, 2)]⟩, len := ⟨0, [(4, 14)]⟩, mode := .ro, heap := false, fields := [] } }, outFields := [] }, { cap := { guard := .tt, kind := .bytes { base := ⟨0, [(1, 3)]⟩, len := ⟨24, []⟩, mode := .ro, heap := false, fields := [⟨4, ⟨1, []⟩, false, true⟩, ⟨8, ⟨0, [(1, 11)]⟩, false, true⟩, ⟨12, ⟨0, [(1, 12)]⟩, false, true⟩, ⟨16, ⟨0, [(1, 13)]⟩, false, true⟩] } }, outFields := [] }, { cap := { guard := .tt, kind := .bytes { base := ⟨0, [(1, 4)]⟩, len := ⟨0, [(1, 16)]⟩, mode := .ro, heap := false, fields := [] } }, outFields := [] }, { cap := { guard := .tt, kind := .bytes { base := ⟨0, [(1, 5)]⟩, len := ⟨24, []⟩, mode := .ro, heap := false, fields := [⟨4, ⟨0, [(1, 14)]⟩, false, true⟩, ⟨8, ⟨1, []⟩, false, true⟩, ⟨12, ⟨1, []⟩, false, true⟩, ⟨16, ⟨0, [(1, 13)]⟩, false, true⟩] } }, outFields := [] }, { cap := { guard := .tt, kind := .bytes { base := ⟨0, [(1, 6)]⟩, len := ⟨0, [(1, 17)]⟩, mode := .ro, heap := false, fields := [] } }, outFields := [] }, { cap := { guard := .tt, kind := .bytes { base := ⟨0, [(1, 7)]⟩, len := ⟨24, []⟩, mode := .ro, heap := false, fields := [⟨0, ⟨0, [(1, 8)]⟩, false, false⟩, ⟨8, ⟨0, [(1, 9)]⟩, false, false⟩, ⟨16, ⟨0, [(1, 10)]⟩, false, false⟩] } }, outFields := [⟨0, ⟨0, [(1, 8)]⟩, false, false⟩, ⟨8, ⟨0, [(1, 9)]⟩, false, false⟩, ⟨16, ⟨0, [(1, 10)]⟩, false, false⟩] }, { cap := { guard := .tt, kind := .bytes { base := ⟨0, [(1, 8)]⟩, len := ⟨0, [(4, 14)]⟩, mode := .ro, heap := false, fields := [] } }, outFields := [] }, { cap := { guard := .tt, kind := .bytes { base := ⟨0, [(1, 9)]⟩, len := ⟨24, []⟩, mode := .ro, heap := false, fields := [⟨4, ⟨1, []⟩, false, true⟩, ⟨8, ⟨0, [(1, 11)]⟩, false, true⟩, ⟨12, ⟨0, [(1, 12)]⟩, false, true⟩, ⟨16, ⟨0, [(1, 14)]⟩, false, true⟩] } }, outFields := [] }, { cap := { guard := .tt, kind := .bytes { base := ⟨0, [(1, 10)]⟩, len := ⟨0, [(1, 18)]⟩, mode := .rw, heap := false, fields := [] } }, outFields := [] }], take := [], pre := (.and (.dvd 4 ⟨0, [(1, 0)]⟩) (.and (.dvd 4 ⟨0, [(1, 1)]⟩) (.and (.dvd 4 ⟨0, [(1, 2)]⟩) (.and (.dvd 4 ⟨0, [(1, 3)]⟩) (.and (.dvd 4 ⟨0, [(1, 5)]⟩) (.and (.dvd 4 ⟨0, [(1, 8)]⟩) (.and (.dvd 4 ⟨0, [(1, 9)]⟩) (.and (.and (.le ⟨0, []⟩ ⟨-1, [(1, 11)]⟩) (.le ⟨0, []⟩ ⟨128, [(-1, 11)]⟩)) (.and (.and (.le ⟨0, []⟩ ⟨-1, [(1, 12)]⟩) (.le ⟨0, []⟩ ⟨128, [(-1, 12)]⟩)) (.and (.and (.le ⟨0, []⟩ ⟨-1, [(1, 13)]⟩) (.le ⟨0, []⟩ ⟨256, [(-1, 13)]⟩)) (.and (.and (.le ⟨0, []⟩ ⟨-1, [(1, 14)]⟩) (.le ⟨0, []⟩ ⟨256, [(-1, 14)]⟩)) (.and (.mul ⟨0, [(1, 15)]⟩ ⟨0, [(1, 11)]⟩ ⟨0, [(1, 12)]⟩) (.and (.mul ⟨0, [(1, 16)]⟩ ⟨0, [(1, 15)]⟩ ⟨0, [(1, 13)]⟩) (.and (.mul ⟨0, [(1, 17)]⟩ ⟨0, [(1, 14)]⟩ ⟨0, [(1, 13)]⟩) (.and (.mul ⟨0, [(1, 18)]⟩ ⟨0, [(1, 15)]⟩ ⟨0, [(1, 14)]⟩) (.and (.le ⟨0, []⟩ ⟨16384, [(-1, 15)]⟩) (.and (.le ⟨0, []⟩ ⟨4194304, [(-1, 16)]⟩) (.and (.le ⟨0, []⟩ ⟨65536, [(-1, 17)]⟩) (.and (.le ⟨0, []⟩ ⟨4194304, [(-1, 18)]⟩) (.le ⟨0, []⟩ ⟨18446744073709551600, [(-1, 7)]⟩)))))))))))))))))))), outVars := [], outRegs := [], give := [], post := .tt, stack := 352 }


/-! ## The state -/

/-- The layer: H = W = 48, D = 8, OD = 16. -/
def H : Nat := 48
def W : Nat := 48
def D : Nat := 8
def OD : Nat := 16

def sp : Nat := 0x3ffff000
def aPar : Nat := sp + 0x40   -- π, ConvParams (48 bytes)
def aIS : Nat := sp + 0x80    -- ι, input shape
def aFS : Nat := sp + 0xa0    -- φ, filter shape
def aOS : Nat := sp + 0xc0    -- ω, output shape
def aIn : Nat := 0x100000     -- xi, H·W·D bytes
def aFl : Nat := 0x110000     -- fd, OD·D bytes
def aMu : Nat := 0x111000     -- μ, 4·OD bytes
def aSh : Nat := 0x112000     -- σ, 4·OD bytes
def aBi : Nat := 0x113000     -- b, 4·OD bytes
def aOut : Nat := 0x200000    -- o, H·W·OD bytes

/-- Little-endian bytes of `v` (`n` bytes) at `a`. -/
def le (a v n : Nat) : List (Nat × Nat) := (List.range n).map fun i => (a + i, (v >>> (8 * i)) % 256)

/-- A RuntimeShape `[4, d0, d1, d2, d3]` (int32 size, then the dims). -/
def shape (a d0 d1 d2 d3 : Nat) : List (Nat × Nat) :=
  le a 4 4 ++ le (a + 4) d0 4 ++ le (a + 8) d1 4 ++ le (a + 12) d2 4 ++ le (a + 16) d3 4

/-- The nonzero bytes: the stack arguments (bias, output shape, output data), ConvParams
    (padding 0, stride 1/1, dilation 1/1, input offset 128) and the three shapes. -/
def bytes : List (Nat × Nat) :=
  le sp aBi 8 ++ le (sp + 8) aOS 8 ++ le (sp + 16) aOut 8 ++
  le (aPar + 10) 1 2 ++ le (aPar + 12) 1 2 ++ le (aPar + 14) 1 2 ++ le (aPar + 16) 1 2 ++
  le (aPar + 20) 128 4 ++
  shape aIS 1 H W D ++ shape aFS OD 1 1 D ++ shape aOS 1 H W OD

def mem (x : Word) : Byte :=
  BitVec.ofNat 8 (((bytes.find? (·.1 == x.toNat)).map (·.2)).getD 0)

def regs (r : Reg) : Word :=
  BitVec.ofNat 64 <| match r.val with
  | 1 => 0x11000 | 2 => sp
  | 10 => aPar | 11 => aMu | 12 => aSh | 13 => aIS | 14 => aIn | 15 => aFS | 16 => aFl
  | _ => 0

def s0 : State := ⟨regs, 0x8d3e8, mem, [], none⟩

/-- The signature's parameters `[π, μ, σ, ι, xi, φ, fd, sa, b, ω, o, H, W, D, OD, HW, NI, NF, NO]`. -/
def ι : Val := fun v => match v with
  | 0 => aPar | 1 => aMu | 2 => aSh | 3 => aIS | 4 => aIn | 5 => aFS | 6 => aFl | 7 => sp
  | 8 => aBi | 9 => aOS | 10 => aOut | 11 => H | 12 => W | 13 => D | 14 => OD
  | 15 => H * W | 16 => H * W * D | 17 => OD * D | 18 => H * W * OD
  | _ => 0

def F : TokFp := fun _ => []

/-! ## The guard's layout (`Hyp`) and the guard (`Guard`), by evaluation

`Person.ConvGuard.Hyp s` is `∀ f ∈ hypT, …` with `hypT = certAl.pre.take 9`, and `Guard` is
`alignedT` true and `okZeroT` false (`certAl.pre[9]!`, `[10]!`): these statements are theirs
by definition. -/

theorem hyp_s0 : ∀ f ∈ Person.ConvGuard.certAl.pre.take 9, f.B (entryEnv s0) = true := by
  native_decide

theorem guard_s0 : (Person.ConvGuard.certAl.pre[9]!).B (entryEnv s0) = true ∧
    (Person.ConvGuard.certAl.pre[10]!).B (entryEnv s0) = false := by
  native_decide

/-! ## The typed precondition (`Pt`): `sig_conv_orig.Pre T ι F s0`, for every token meaning `T`

Registers, the entry constraint and the stack size by evaluation. The capabilities are byte
ranges with guard `tt` (`caps_eq`); their validity, their separation and their distance from the
stack region follow from a Boolean check on the intervals (`Shared.Region.mem_iff_of_noWrap`). -/

/-- The entry capabilities' byte ranges. -/
def bs : List BytesCap := sig_conv_orig.entryCaps.filterMap fun c =>
  match c.kind with
  | .bytes b => some b
  | .token _ => none

def mk (b : BytesCap) : Cap := { kind := .bytes b }

theorem caps_eq : sig_conv_orig.entryCaps = bs.map mk := by native_decide

instance (m : Word → Byte) (b : BytesCap) (f : Field) : Decidable (Cap.Field.holds ι m b f) := by
  unfold Cap.Field.holds HasInt; exact inferInstance

/-- Each range inside the address space, its fields holding, not on the heap. -/
def validB : Bool := bs.all fun b =>
  !b.heap && decide (0 ≤ b.base.eval ι) && decide (0 ≤ b.len.eval ι) &&
    decide (b.base.eval ι + b.len.eval ι ≤ 2 ^ 64) &&
    b.fields.all fun f => decide (Cap.Field.holds ι mem b f)

def noWrapB (r : Region) : Bool := decide (r.base.toNat + r.size ≤ 2 ^ 64)
def disjB (r1 r2 : Region) : Bool :=
  decide (r1.base.toNat + r1.size ≤ r2.base.toNat) || decide (r2.base.toNat + r2.size ≤ r1.base.toNat)

def stk : Region := Spec.stackRegion s0 sig_conv_orig.stack

/-- Every range without wrap, pairwise disjoint, and disjoint from the stack region. -/
def sepB : Bool :=
  noWrapB stk && bs.all (fun b => noWrapB (b.region ι) && disjB (b.region ι) stk) &&
    (List.range bs.length).all fun i => (List.range bs.length).all fun j =>
      i == j || match bs[i]?, bs[j]? with
        | some a, some b => disjB (a.region ι) (b.region ι)
        | _, _ => true

theorem validB_true : validB = true := by native_decide
theorem sepB_true : sepB = true := by native_decide

theorem not_both {r1 r2 : Region} (h1 : noWrapB r1 = true) (h2 : noWrapB r2 = true)
    (hd : disjB r1 r2 = true) (x : Word) (a : r1.mem x) : ¬ r2.mem x := by
  intro b
  simp only [noWrapB, disjB, decide_eq_true_eq, Bool.or_eq_true] at h1 h2 hd
  rw [Shared.Region.mem_iff_of_noWrap h1] at a
  rw [Shared.Region.mem_iff_of_noWrap h2] at b
  omega

theorem fp_mk {b : BytesCap} {x : Word} : (mk b).fp ι F x ↔ (b.region ι).mem x := by
  simp [Cap.fp, Cap.regions, mk, Constr.eval]

theorem pt_s0 (T : TokEnv) : sig_conv_orig.Pre T ι F s0 := by
  have hv := validB_true
  have hs := sepB_true
  simp only [validB, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hv
  simp only [sepB, List.all_eq_true, Bool.and_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq] at hs
  obtain ⟨⟨hstk, hbs⟩, hpair⟩ := hs
  refine ⟨?_, ?_, ?_, ?_, ?_, by native_decide⟩
  · unfold Sig.RegsHave HasInt; native_decide
  · show sig_conv_orig.pre.eval ι = true; native_decide
  · rw [caps_eq]
    intro c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hv b hb
    intro _
    exact ⟨h2, h3, h4, h5, fun h => by simp [h] at h1⟩
  · rw [caps_eq]
    intro i j hi hj hij _ x hx hy
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map, fp_mk] at hx hy
    have h := hpair i hi j hj
    have hi' := hbs _ (List.getElem_mem hi)
    have hj' := hbs _ (List.getElem_mem hj)
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at h
    rcases h with h | h
    · exact hij h
    · exact not_both hi'.1 hj'.1 h x hx hy
  · rw [caps_eq]
    intro c hc x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    rw [fp_mk] at hx
    have h := hbs b hb
    exact not_both h.1 hstk h.2 x hx

/-! ## The L prelude's start cut (`Person.ConvReorder.XL`, conv/pre-l.cert)

Its start cut, at the entry `0x8d3e8`, names the entry registers and stack arguments by the
block's variables (entry `sp = v2 + 0x950`) and states the entry facts. Under `ρ`, the
variables' values in `s0`, every register equation and every fact holds (`CutHolds`' register
and fact conjuncts; its pc/live/memory conjuncts are those of any entry state, memory `mvar 1`
being `s0.mem`). -/

def ρ : Rel.Env where
  w := fun v => BitVec.ofNat 64 <| match v with
    | 1 => 0x11000 | 2 => sp - 0x950 | 11 => aMu | 12 => aSh | 14 => aIn | 16 => aFl
    | 43 => aPar | 37 => aIS | 36 => aFS | 38 => aOS | 17 => aBi | 29 => aOut
    | 3 => H | 4 => W | 31 => D | 30 => OD
    | _ => 0
  h := fun _ _ => 0
  m := fun _ => s0.mem
  u := fun _ _ _ _ => 0

theorem xl_start :
    (∀ q ∈ Person.ConvReorder.XL.left.C.regsL, s0.reg q.1 = q.2.W ρ) ∧
    (∀ f ∈ Person.ConvReorder.XL.left.C.facts, f.B ρ = true) := by
  native_decide

/-! ## Together -/

/-- **Non-vacuity**: `s0` satisfies `Hyp`, `Guard`, the typed precondition and the L prelude's
    start cut at once. -/
theorem nonvacuous (T : TokEnv) :
    (∀ f ∈ Person.ConvGuard.certAl.pre.take 9, f.B (entryEnv s0) = true) ∧
    ((Person.ConvGuard.certAl.pre[9]!).B (entryEnv s0) = true ∧
      (Person.ConvGuard.certAl.pre[10]!).B (entryEnv s0) = false) ∧
    sig_conv_orig.Pre T ι F s0 ∧
    ((∀ q ∈ Person.ConvReorder.XL.left.C.regsL, s0.reg q.1 = q.2.W ρ) ∧
      (∀ f ∈ Person.ConvReorder.XL.left.C.facts, f.B ρ = true)) :=
  ⟨hyp_s0, guard_s0, pt_s0 T, xl_start⟩

end Person.ConvNonVacuous
