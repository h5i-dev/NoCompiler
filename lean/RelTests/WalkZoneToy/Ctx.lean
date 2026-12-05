import NoCompiler.Rel.WalkReuse
/-
A toy whose changed function is called twice with different stack contents in between
(`Rel.Cert.entryZone`, the walker's `Tab.Zin`):

  0x11104 main: mv s1, a0 ; jal ra, f ; mv a1, a0 ; mv a0, s1 ; jal ra, f ; li a7, 93 ; ecall
  0x11120 f:    addi sp, sp, -16 ; sd a1, 8(sp) ; ld a0, 0(a0) ; ld a1, 8(sp) ; add a0, a0, a1 ;
                addi sp, sp, 16 ; ret

A candidate `f′` keeps `a1` in another slot of its frame, so after the first call the 16 bytes
below `main`'s sp differ (`Zret = 16`), and the second call enters `f` / `f′` with memories
that differ there (`Zin = 16`). The memory zone of `main`'s rows after the first call is
`(-16, 16)` relative to sp.

This module is the one-time check of the original program (`CtxOk`); no candidate is mentioned.
-/
namespace RelTests.WalkZoneToy
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree NoCompiler.Rel.Walk

def ofList (l : List Nat) : Reg → Bool := fun r => l.contains r.val

/-- Callee-saved registers and x0 (`Spec.preservedRegs` + 0). -/
def saved : List Nat := [0, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
/-- Agreeing at f's entry: arguments a0, a1, the return address, callee-saved. -/
def E : Reg → Bool := ofList (saved ++ [1, 10, 11])
/-- Agreeing after f returns: a0 and callee-saved. -/
def Eret : Reg → Bool := ofList (saved ++ [10])

def mainW : Array (BitVec 32) :=
  #[0x00050493#32, 0x018000ef#32, 0x00050593#32, 0x00048513#32, 0x00c000ef#32, 0x05d00893#32,
    0x00000073#32]
def fW : Array (BitVec 32) :=
  #[0xff010113#32, 0x00b13423#32, 0x00053503#32, 0x00813583#32, 0x00b50533#32, 0x01010113#32,
    0x00008067#32]

def all : Reg → Bool := fun _ => true

/-- Registers known equal at each pc of the unchanged code. -/
def Vtbl : List (Word × (Reg → Bool)) :=
  [(0x11104, all), (0x11108, all), (0x1110c, Eret), (0x11110, ofList (saved ++ [10, 11])),
   (0x11114, ofList (saved ++ [10, 11])), (0x11118, Eret), (0x1111c, ofList (saved ++ [10, 17]))]
def V (q : Word) : Reg → Bool := match Vtbl.lookup q with | some v => v | none => Eret

/-- Left constants (only `a7 = 93` before the ECALL). -/
def K (q : Word) : Konst := if q = 0x1111c#64 then [(17, 93#64)] else []

/-- The memory zone: from the first return on, the 16 bytes below sp may differ. -/
def Z (q : Word) : Int × Nat :=
  if q ∈ [0x1110c#64, 0x11110#64, 0x11114#64, 0x11118#64, 0x1111c#64] then (-16, 16) else (0, 0)

def segC : Seg := { base := 0x11104#64, n := 7, words := mainW }
def segB : Seg := { base := 0x11120#64, n := 7, words := fW, ctx := false }
def segs : List Seg := [segC, segB]
/-- The original image. -/
def W : Code := image 0x11104#64 segs
def DB : Dom := [(0x11120#64, 28)]
def eB : Word := 0x11120#64

/-- Jump targets of f's return (for the type checker's observation; the walker never visits
    f's rows). -/
def Jt (p : Word) : List Word := if p = 0x11138#64 then [0x1110c#64, 0x11118#64] else []

def T : Tab :=
  { D := DB, e := eB, V := V, K := K, Ein := E, Eret := Eret, cov := covOf segs, J := Jt,
    Z := Z, Zret := 16, Zin := 16 }

theorem lay : laid 0x11104#64 (2 ^ 64 - 1) segs = true := by decide
theorem sz : AllP (fun s => s.words.size = s.n) segs := by
  dsimp only [segs, AllP]; exact ⟨by decide, by decide, trivial⟩

theorem rowsL : RowsOkL W T :=
  rowsOkL_of_segs (findOk_list _) rfl lay sz
    (by dsimp only [segs, AllP]; exact ⟨fun _ => by decide +kernel, fun h => absurd h (by decide), trivial⟩)

theorem rowsZ : RowsZ W T :=
  rowsZ_of_segs (findOk_list _) rfl lay sz
    (by dsimp only [segs, AllP]; exact ⟨fun _ => by decide +kernel, fun h => absurd h (by decide), trivial⟩)

/-- **The one-time facts about the original program.** -/
theorem ok : CtxOk 0x11104#64 segs 1 segB T (findSeg segs) 0x11104#64 where
  hfind := findOk_list _
  hcov := rfl
  lay := lay
  sz := sz
  rows := rowsL
  zrows := rowsZ
  hk := rfl
  hc := rfl
  hD := by decide
  covD := covD_of_points (a := 0x11120#64) (len := 28) (by decide) (by decide +kernel)
  h0 := by decide
  k0 := by decide

end RelTests.WalkZoneToy

#print axioms RelTests.WalkZoneToy.ok
