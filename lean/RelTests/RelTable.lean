import NoCompiler.Rel.Arith
import NoCompiler.Rel.Check

/-!
Constant tables (`Rel/Table.lean`) on terms:

* a table fact is proved from one comparison per entry on the path (what a run-time check of
  the table leaves there), and not when an entry differs;
* under that fact, a 32-bit view of a 64-bit table word read at a symbolic index (the shape of
  `ldr x9, [x0, x9, lsl #3]; eor w8, w9, …`) becomes the table entry, and a wider mask than
  the fact covers leaves the load alone;
* a table entry at a literal index folds to the constant.
-/
namespace RelTests.RelTable
open NoCompiler NoCompiler.Rel

def T : List Word := [0x11, 0x22, 0x33, 0x44]
def mask32 : Word := 0xffffffff
def m : Tm := .mvar 1
def t : Tm := .var 0

/-- The comparison of entry `j` the check made. -/
def entry (T : List Word) (j : Nat) : Tm :=
  .br .beq (.rop .and (.ld .ld m (.rop .add t (.lit (BitVec.ofNat 64 (8 * j))))) (.lit mask32))
    (.lit (T.getD j 0))

def checked : Path := (List.range 4).map fun j => litOf (norm (entry T j))

def fact (T : List Word) : Tm := .tbl T .ld 8 mask32 m t

-- the fact follows from the four comparisons
#guard decArith checked (norm (fact T)) == some true
-- a table with one entry different does not
#guard decArith checked (norm (fact [0x11, 0x22, 0x34, 0x44])) != some true
-- nor does a longer one
#guard decArith checked (norm (fact (T ++ [0x55]))) != some true

def withFact : Path := [litOf (norm (fact T))]
def idx : Tm := .rop .and (.var 1) (.lit 3)
def load : Tm := .ld .ld m (.rop .add t (.sh .slli idx 3))

-- `and (xor (ld …) x2) 0xffffffff` reads the table
#guard norm (simpP decArith withFact (.rop .and (.rop .xor load (.var 2)) (.lit mask32))) ==
  norm (.rop .and (.rop .xor (.tab T idx) (.var 2)) (.lit mask32))
-- the whole 64-bit word is not fixed by the fact: left alone
#guard norm (simpP decArith withFact (.rop .xor load (.var 2))) ==
  norm (.rop .xor load (.var 2))
-- without the fact: left alone
#guard norm (simpP decArith [] (.rop .and (.rop .xor load (.var 2)) (.lit mask32))) ==
  norm (.rop .and (.rop .xor load (.var 2)) (.lit mask32))
-- an index the path does not bound below the table's length: left alone
#guard norm (simpP decArith withFact
    (.rop .and (.ld .ld m (.rop .add t (.sh .slli (.var 1) 3))) (.lit mask32))) ==
  norm (.rop .and (.ld .ld m (.rop .add t (.sh .slli (.var 1) 3))) (.lit mask32))
-- a literal index folds
#guard norm (.tab T (.lit 2)) == .lit 0x33

end RelTests.RelTable
