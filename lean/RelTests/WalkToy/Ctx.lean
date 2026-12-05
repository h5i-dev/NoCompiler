import NoCompiler.Rel.WalkReuse
/-
The toy's original program and its one-time check (`CtxOk`), no candidate mentioned:

  0x11100 main: mv s1, a0 ; mv s2, a1 ; jal ra, sum ; mv a0, s1 ; mv a1, s2 ; jal ra, sum ;
                li a7, 93 ; ecall
  0x11120 sum (examples/rel/sum.s), the function candidates replace

Candidates (`RelTests/WalkToy/E2E*.lean`) import this module's `.olean`; nothing here is
re-elaborated or re-checked for them.
-/
namespace RelTests.WalkToy
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree NoCompiler.Rel.Walk

def ofList (l : List Nat) : Reg → Bool := fun r => l.contains r.val

/-- Callee-saved registers and x0 (`Spec.preservedRegs` + 0). -/
def saved : List Nat := [0, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
/-- Agreeing at B's entry: arguments a0, a1, the return address, callee-saved. -/
def E : Reg → Bool := ofList (saved ++ [1, 10, 11])
/-- Agreeing after B returns: a0 and callee-saved. -/
def Eret : Reg → Bool := ofList (saved ++ [10])

def mainW : Array (BitVec 32) :=
  #[0x00050493#32, 0x00058913#32, 0x018000ef#32, 0x00048513#32,
    0x00090593#32, 0x00c000ef#32, 0x05d00893#32, 0x00000073#32]
/-- `sum` as linked (examples/rel/sum.s). -/
def sumW : Array (BitVec 32) :=
  #[0x00000613#32, 0x00058c63#32, 0x00053683#32, 0x00c68633#32, 0xfff58593#32, 0x00850513#32,
    0xfe0598e3#32, 0x00060513#32, 0x00008067#32]

def all : Reg → Bool := fun _ => true

/-- Registers known equal at each pc of the unchanged code. -/
def Vtbl : List (Word × (Reg → Bool)) :=
  [(0x11100, all), (0x11104, all), (0x11108, all), (0x1110c, Eret),
   (0x11110, ofList (saved ++ [10])), (0x11114, ofList (saved ++ [10, 11])),
   (0x11118, Eret), (0x1111c, ofList (saved ++ [10, 17]))]
def V (q : Word) : Reg → Bool := match Vtbl.lookup q with | some v => v | none => Eret

/-- Left constants (only `a7 = 93` before the ECALL). -/
def K (q : Word) : Konst := if q = 0x1111c#64 then [(17, 93#64)] else []

def segC : Seg := { base := 0x11100#64, n := 8, words := mainW }
def segB : Seg := { base := 0x11120#64, n := 9, words := sumW, ctx := false }
def segs : List Seg := [segC, segB]
/-- The original image. -/
def W : Code := image 0x11100#64 segs
def DB : Dom := [(0x11120#64, 36)]
def eB : Word := 0x11120#64

def T : Tab :=
  { D := DB, e := eB, V := V, K := K, Ein := E, Eret := Eret, cov := covOf segs,
    J := fun _ => [] }

theorem lay : laid 0x11100#64 (2 ^ 64 - 1) segs = true := by decide
theorem sz : AllP (fun s => s.words.size = s.n) segs := by
  dsimp only [segs, AllP]; exact ⟨by decide, by decide, trivial⟩

theorem rowsL : RowsOkL W T :=
  rowsOkL_of_segs (findOk_list _) rfl lay sz
    (by dsimp only [segs, AllP]; exact ⟨fun _ => by decide +kernel, fun h => absurd h (by decide), trivial⟩)

/-- **The one-time facts about the original program.** -/
theorem ok : CtxOk 0x11100#64 segs 1 segB T (findSeg segs) 0x11100#64 where
  hfind := findOk_list _
  hcov := rfl
  lay := lay
  sz := sz
  rows := rowsL
  hk := rfl
  hc := rfl
  hD := by decide
  covD := covD_of_points (a := 0x11120#64) (len := 36) (by decide) (by decide +kernel)
  indirect := fun _ _ => indirect_of_noJalr (rowsOk_of_left (WR := W) rowsL fun _ _ => rfl)
    (noJalr_of_segs (findOk_list _) rfl lay sz
      (by dsimp only [segs, AllP]; exact ⟨fun _ => by decide +kernel, fun h => absurd h (by decide), trivial⟩))
  h0 := by decide
  k0 := by decide

end RelTests.WalkToy

#print axioms RelTests.WalkToy.ok
