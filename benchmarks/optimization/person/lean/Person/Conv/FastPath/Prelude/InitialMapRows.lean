import Person.Conv.FastPath.Right.Check
import NoCompiler.Rel.Symbolic.Arithmetic.Decide

namespace Person.Conv.FastPath.Prelude.InitialMapRows
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

/-- The filter's first `2n` bytes end at or below `Sp`. -/
def factBelow : Tm := .bnot (.br .bltu (.var 33) (.rop .add (.var 34) (.rop .mul (.lit 0x2#64) (.var 35))))

/-- The filter starts at or above the 2384-byte stack window's end, `Sp + 2384`. -/
def factAbove : Tm := .bnot (.br .bltu (.var 34) (.rop .add (.var 33) (.lit 0x950#64)))

/-- The map's filter fact (weakened from `conv/cert/map-facts.lines`' `F + 2 * n <=u Sp`): one of the two. The map is checked once per
    case (`rowsBelow`, `rowsAbove`): `MapSpec.hOut` asks each load on one side of the buffer. -/
def factFilter : Tm := orT factBelow factAbove

/-- The buffer's end (`MapSpec.endT` of the map). -/
def endT : Tm :=
  .rop .add (.rop .add (.var 33) (.lit 0x88#64)) (.rop .mul (.lit 0x8#64) (.rop .sub (.var 35) (.lit 0x0#64)))

/-- The Below case's no-wrap: the filter's end `F + 2n` itself does not wrap. When it would, the
    filter lies above the stack window (`InitialMap.inv_cases`). -/
def factNoWrapB : Tm := .bnot (.br .bltu (.rop .add (.var 34) (.rop .mul (.lit 0x2#64) (.var 35))) (.var 34))

/-- The map's no-wrap fact, up to the filter pair's last byte. -/
def factNoWrap : Tm :=
  .bnot (.br .bltu (.rop .sub (.rop .add (.var 34) (.rop .mul (.lit 0x2#64) (.var 35))) (.lit 0x1#64))
    (.var 34))

def row0B : Path × Tm × Bool :=
  ([(NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.var 35), true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.lit 0x0000000000000100#64) (NoCompiler.Rel.Tm.var 35),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x1000000000000000#64),
     true),
    litOf (norm factBelow),
    litOf (norm factNoWrapB)],
   NoCompiler.Rel.Tm.bnot
     (NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.bltu)
       (NoCompiler.Rel.Tm.var 32)
       (NoCompiler.Rel.Tm.lit 0x0000000000000000#64)),
   true)
theorem row0B_ok : TabNOk [row0B] :=
  decOk_sound decArith_sound (by decide +kernel)

def row0A : Path × Tm × Bool :=
  ([(NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.var 35), true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.lit 0x0000000000000100#64) (NoCompiler.Rel.Tm.var 35),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x1000000000000000#64),
     true),
    litOf (norm factAbove),
    litOf (norm factNoWrap)],
   NoCompiler.Rel.Tm.bnot
     (NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.bltu)
       (NoCompiler.Rel.Tm.var 32)
       (NoCompiler.Rel.Tm.lit 0x0000000000000000#64)),
   true)
theorem row0A_ok : TabNOk [row0A] :=
  decOk_sound decArith_sound (by decide +kernel)

def row1B : Path × Tm × Bool :=
  ([(NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.var 35), true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.lit 0x0000000000000100#64) (NoCompiler.Rel.Tm.var 35),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x1000000000000000#64),
     true),
    litOf (norm factBelow),
    litOf (norm factNoWrapB)],
   NoCompiler.Rel.Tm.br
     (NoCompiler.BrOp.bltu)
     (NoCompiler.Rel.Tm.rop (NoCompiler.ROp.sub) (NoCompiler.Rel.Tm.var 35) (NoCompiler.Rel.Tm.lit 0x0000000000000000#64))
     (NoCompiler.Rel.Tm.lit 0x1fffffffffffffff#64),
   true)
theorem row1B_ok : TabNOk [row1B] :=
  decOk_sound decArith_sound (by decide +kernel)

def row1A : Path × Tm × Bool :=
  ([(NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.var 35), true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.lit 0x0000000000000100#64) (NoCompiler.Rel.Tm.var 35),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x1000000000000000#64),
     true),
    litOf (norm factAbove),
    litOf (norm factNoWrap)],
   NoCompiler.Rel.Tm.br
     (NoCompiler.BrOp.bltu)
     (NoCompiler.Rel.Tm.rop (NoCompiler.ROp.sub) (NoCompiler.Rel.Tm.var 35) (NoCompiler.Rel.Tm.lit 0x0000000000000000#64))
     (NoCompiler.Rel.Tm.lit 0x1fffffffffffffff#64),
   true)
theorem row1A_ok : TabNOk [row1A] :=
  decOk_sound decArith_sound (by decide +kernel)

def row2B : Path × Tm × Bool :=
  ([(NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.var 35), true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.lit 0x0000000000000100#64) (NoCompiler.Rel.Tm.var 35),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x1000000000000000#64),
     true),
    litOf (norm factBelow),
    litOf (norm factNoWrapB)],
   NoCompiler.Rel.Tm.br
     (NoCompiler.BrOp.bltu)
     (NoCompiler.Rel.Tm.rop (NoCompiler.ROp.add) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x0000000000000088#64))
     (NoCompiler.Rel.Tm.rop
       (NoCompiler.ROp.add)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.var 33)
         (NoCompiler.Rel.Tm.lit 0x0000000000000088#64))
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.mul)
         (NoCompiler.Rel.Tm.lit 0x0000000000000008#64)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.sub)
           (NoCompiler.Rel.Tm.var 35)
           (NoCompiler.Rel.Tm.lit 0x0000000000000000#64)))),
   true)
theorem row2B_ok : TabNOk [row2B] :=
  decOk_sound decArith_sound (by decide +kernel)

def row2A : Path × Tm × Bool :=
  ([(NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.var 35), true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.lit 0x0000000000000100#64) (NoCompiler.Rel.Tm.var 35),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x1000000000000000#64),
     true),
    litOf (norm factAbove),
    litOf (norm factNoWrap)],
   NoCompiler.Rel.Tm.br
     (NoCompiler.BrOp.bltu)
     (NoCompiler.Rel.Tm.rop (NoCompiler.ROp.add) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x0000000000000088#64))
     (NoCompiler.Rel.Tm.rop
       (NoCompiler.ROp.add)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.var 33)
         (NoCompiler.Rel.Tm.lit 0x0000000000000088#64))
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.mul)
         (NoCompiler.Rel.Tm.lit 0x0000000000000008#64)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.sub)
           (NoCompiler.Rel.Tm.var 35)
           (NoCompiler.Rel.Tm.lit 0x0000000000000000#64)))),
   true)
theorem row2A_ok : TabNOk [row2A] :=
  decOk_sound decArith_sound (by decide +kernel)

def row3B : Path × Tm × Bool :=
  ([(NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.var 35), true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.lit 0x0000000000000100#64) (NoCompiler.Rel.Tm.var 35),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x1000000000000000#64),
     true),
    litOf (norm factBelow),
    litOf (norm factNoWrapB)],
   NoCompiler.Rel.Tm.br
     (NoCompiler.BrOp.bltu)
     (NoCompiler.Rel.Tm.rop
       (NoCompiler.ROp.add)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.rop (NoCompiler.ROp.add) (NoCompiler.Rel.Tm.var 34) (NoCompiler.Rel.Tm.var 35))
         (NoCompiler.Rel.Tm.var 32))
       (NoCompiler.Rel.Tm.lit 0x0000000000000000#64))
     (NoCompiler.Rel.Tm.rop
       (NoCompiler.ROp.add)
       (NoCompiler.Rel.Tm.var 33)
       (NoCompiler.Rel.Tm.lit 0x0000000000000088#64)),
   true)
theorem row3B_ok : TabNOk [row3B] :=
  decOk_sound decArith_sound (by decide +kernel)

def row3A : Path × Tm × Bool :=
  ([(NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.var 35), true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.lit 0x0000000000000100#64) (NoCompiler.Rel.Tm.var 35),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x1000000000000000#64),
     true),
    litOf (norm factAbove),
    litOf (norm factNoWrap)],
   NLemma.leT endT (.rop .add (.rop .add (.rop .add (.var 34) (.var 35)) (.var 32)) (.lit 0x0#64)),
   true)
theorem row3A_ok : TabNOk [row3A] :=
  decOk_sound decArith_sound (by decide +kernel)

def row4B : Path × Tm × Bool :=
  ([(NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.var 35), true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.lit 0x0000000000000100#64) (NoCompiler.Rel.Tm.var 35),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x1000000000000000#64),
     true),
    litOf (norm factBelow),
    litOf (norm factNoWrapB)],
   NoCompiler.Rel.Tm.br
     (NoCompiler.BrOp.bltu)
     (NoCompiler.Rel.Tm.rop
       (NoCompiler.ROp.add)
       (NoCompiler.Rel.Tm.rop (NoCompiler.ROp.add) (NoCompiler.Rel.Tm.var 34) (NoCompiler.Rel.Tm.var 32))
       (NoCompiler.Rel.Tm.lit 0x0000000000000000#64))
     (NoCompiler.Rel.Tm.rop
       (NoCompiler.ROp.add)
       (NoCompiler.Rel.Tm.var 33)
       (NoCompiler.Rel.Tm.lit 0x0000000000000088#64)),
   true)
theorem row4B_ok : TabNOk [row4B] :=
  decOk_sound decArith_sound (by decide +kernel)

def row4A : Path × Tm × Bool :=
  ([(NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.var 35), true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.lit 0x0000000000000100#64) (NoCompiler.Rel.Tm.var 35),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x1000000000000000#64),
     true),
    litOf (norm factAbove),
    litOf (norm factNoWrap)],
   NLemma.leT endT (.rop .add (.rop .add (.var 34) (.var 32)) (.lit 0x0#64)),
   true)
theorem row4A_ok : TabNOk [row4A] :=
  decOk_sound decArith_sound (by decide +kernel)

def row5B : Path × Tm × Bool :=
  ([(NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.beq)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.add)
           (NoCompiler.Rel.Tm.var 32)
           (NoCompiler.Rel.Tm.rop
             (NoCompiler.ROp.mul)
             (NoCompiler.Rel.Tm.lit 0xffffffffffffffff#64)
             (NoCompiler.Rel.Tm.var 35)))
         (NoCompiler.Rel.Tm.lit 0x0000000000000001#64))
       (NoCompiler.Rel.Tm.lit 0x0000000000000000#64),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.var 35), true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.lit 0x0000000000000100#64) (NoCompiler.Rel.Tm.var 35),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x1000000000000000#64),
     true),
    litOf (norm factBelow),
    litOf (norm factNoWrapB)],
   NoCompiler.Rel.Tm.br
     (NoCompiler.BrOp.bltu)
     (NoCompiler.Rel.Tm.rop (NoCompiler.ROp.add) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.lit 0x0000000000000001#64))
     (NoCompiler.Rel.Tm.var 35),
   true)
theorem row5B_ok : TabNOk [row5B] :=
  decOk_sound decArith_sound (by decide +kernel)

def row5A : Path × Tm × Bool :=
  ([(NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.beq)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.add)
           (NoCompiler.Rel.Tm.var 32)
           (NoCompiler.Rel.Tm.rop
             (NoCompiler.ROp.mul)
             (NoCompiler.Rel.Tm.lit 0xffffffffffffffff#64)
             (NoCompiler.Rel.Tm.var 35)))
         (NoCompiler.Rel.Tm.lit 0x0000000000000001#64))
       (NoCompiler.Rel.Tm.lit 0x0000000000000000#64),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.var 35), true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.lit 0x0000000000000100#64) (NoCompiler.Rel.Tm.var 35),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x1000000000000000#64),
     true),
    litOf (norm factAbove),
    litOf (norm factNoWrap)],
   NoCompiler.Rel.Tm.br
     (NoCompiler.BrOp.bltu)
     (NoCompiler.Rel.Tm.rop (NoCompiler.ROp.add) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.lit 0x0000000000000001#64))
     (NoCompiler.Rel.Tm.var 35),
   true)
theorem row5A_ok : TabNOk [row5A] :=
  decOk_sound decArith_sound (by decide +kernel)

def row6B : Path × Tm × Bool :=
  ([(NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.beq)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.add)
           (NoCompiler.Rel.Tm.var 32)
           (NoCompiler.Rel.Tm.rop
             (NoCompiler.ROp.mul)
             (NoCompiler.Rel.Tm.lit 0xffffffffffffffff#64)
             (NoCompiler.Rel.Tm.var 35)))
         (NoCompiler.Rel.Tm.lit 0x0000000000000001#64))
       (NoCompiler.Rel.Tm.lit 0x0000000000000000#64),
     true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.var 35), true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.lit 0x0000000000000100#64) (NoCompiler.Rel.Tm.var 35),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x1000000000000000#64),
     true),
    litOf (norm factBelow),
    litOf (norm factNoWrapB)],
   NoCompiler.Rel.Tm.br
     (NoCompiler.BrOp.beq)
     (NoCompiler.Rel.Tm.rop (NoCompiler.ROp.add) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.lit 0x0000000000000001#64))
     (NoCompiler.Rel.Tm.var 35),
   true)
theorem row6B_ok : TabNOk [row6B] :=
  decOk_sound decArith_sound (by decide +kernel)

def row6A : Path × Tm × Bool :=
  ([(NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.beq)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.add)
           (NoCompiler.Rel.Tm.var 32)
           (NoCompiler.Rel.Tm.rop
             (NoCompiler.ROp.mul)
             (NoCompiler.Rel.Tm.lit 0xffffffffffffffff#64)
             (NoCompiler.Rel.Tm.var 35)))
         (NoCompiler.Rel.Tm.lit 0x0000000000000001#64))
       (NoCompiler.Rel.Tm.lit 0x0000000000000000#64),
     true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.var 35), true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.lit 0x0000000000000100#64) (NoCompiler.Rel.Tm.var 35),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x1000000000000000#64),
     true),
    litOf (norm factAbove),
    litOf (norm factNoWrap)],
   NoCompiler.Rel.Tm.br
     (NoCompiler.BrOp.beq)
     (NoCompiler.Rel.Tm.rop (NoCompiler.ROp.add) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.lit 0x0000000000000001#64))
     (NoCompiler.Rel.Tm.var 35),
   true)
theorem row6A_ok : TabNOk [row6A] :=
  decOk_sound decArith_sound (by decide +kernel)

/-- The map's rows with the filter below the stack window. -/
def rowsBelow : TabN := [row0B] ++ [row1B] ++ [row2B] ++ [row3B] ++ [row4B] ++ [row5B] ++ [row6B]
theorem rowsBelow_ok : TabNOk rowsBelow := ((((((row0B_ok.append row1B_ok).append row2B_ok).append row3B_ok).append row4B_ok).append row5B_ok).append row6B_ok)

/-- The map's rows with the filter above the stack window: the filter loads from the buffer's end on. -/
def rowsAbove : TabN := [row0A] ++ [row1A] ++ [row2A] ++ [row3A] ++ [row4A] ++ [row5A] ++ [row6A]
theorem rowsAbove_ok : TabNOk rowsAbove := ((((((row0A_ok.append row1A_ok).append row2A_ok).append row3A_ok).append row4A_ok).append row5A_ok).append row6A_ok)
end Person.Conv.FastPath.Prelude.InitialMapRows
