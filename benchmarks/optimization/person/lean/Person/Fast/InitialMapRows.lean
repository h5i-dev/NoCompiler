import Person.Fast.CheckR
import NoCompiler.Rel.Symbolic.Arith

namespace PersonInitialMapRows
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

def row0 : Path × Tm × Bool :=
  ([(NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.var 35), true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.lit 0x0000000000000100#64) (NoCompiler.Rel.Tm.var 35),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x1000000000000000#64),
     true),
    (NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.bltu)
       (NoCompiler.Rel.Tm.var 33)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.var 34)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.mul)
           (NoCompiler.Rel.Tm.lit 0x0000000000000002#64)
           (NoCompiler.Rel.Tm.var 35))),
     false),
    (NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.bltu)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.var 34)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.mul)
           (NoCompiler.Rel.Tm.lit 0x0000000000000002#64)
           (NoCompiler.Rel.Tm.var 35)))
       (NoCompiler.Rel.Tm.var 34),
     false)],
   NoCompiler.Rel.Tm.bnot
     (NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.bltu)
       (NoCompiler.Rel.Tm.var 32)
       (NoCompiler.Rel.Tm.lit 0x0000000000000000#64)),
   true)
theorem row0_ok : TabNOk [row0] :=
  decOk_sound decArith_sound (by decide +kernel)

def row1 : Path × Tm × Bool :=
  ([(NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.var 35), true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.lit 0x0000000000000100#64) (NoCompiler.Rel.Tm.var 35),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x1000000000000000#64),
     true),
    (NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.bltu)
       (NoCompiler.Rel.Tm.var 33)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.var 34)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.mul)
           (NoCompiler.Rel.Tm.lit 0x0000000000000002#64)
           (NoCompiler.Rel.Tm.var 35))),
     false),
    (NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.bltu)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.var 34)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.mul)
           (NoCompiler.Rel.Tm.lit 0x0000000000000002#64)
           (NoCompiler.Rel.Tm.var 35)))
       (NoCompiler.Rel.Tm.var 34),
     false)],
   NoCompiler.Rel.Tm.br
     (NoCompiler.BrOp.bltu)
     (NoCompiler.Rel.Tm.rop (NoCompiler.ROp.sub) (NoCompiler.Rel.Tm.var 35) (NoCompiler.Rel.Tm.lit 0x0000000000000000#64))
     (NoCompiler.Rel.Tm.lit 0x1fffffffffffffff#64),
   true)
theorem row1_ok : TabNOk [row1] :=
  decOk_sound decArith_sound (by decide +kernel)

def row2 : Path × Tm × Bool :=
  ([(NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.var 35), true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.lit 0x0000000000000100#64) (NoCompiler.Rel.Tm.var 35),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x1000000000000000#64),
     true),
    (NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.bltu)
       (NoCompiler.Rel.Tm.var 33)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.var 34)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.mul)
           (NoCompiler.Rel.Tm.lit 0x0000000000000002#64)
           (NoCompiler.Rel.Tm.var 35))),
     false),
    (NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.bltu)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.var 34)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.mul)
           (NoCompiler.Rel.Tm.lit 0x0000000000000002#64)
           (NoCompiler.Rel.Tm.var 35)))
       (NoCompiler.Rel.Tm.var 34),
     false)],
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
theorem row2_ok : TabNOk [row2] :=
  decOk_sound decArith_sound (by decide +kernel)

def row3 : Path × Tm × Bool :=
  ([(NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.var 35), true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.lit 0x0000000000000100#64) (NoCompiler.Rel.Tm.var 35),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x1000000000000000#64),
     true),
    (NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.bltu)
       (NoCompiler.Rel.Tm.var 33)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.var 34)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.mul)
           (NoCompiler.Rel.Tm.lit 0x0000000000000002#64)
           (NoCompiler.Rel.Tm.var 35))),
     false),
    (NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.bltu)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.var 34)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.mul)
           (NoCompiler.Rel.Tm.lit 0x0000000000000002#64)
           (NoCompiler.Rel.Tm.var 35)))
       (NoCompiler.Rel.Tm.var 34),
     false)],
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
theorem row3_ok : TabNOk [row3] :=
  decOk_sound decArith_sound (by decide +kernel)

def row4 : Path × Tm × Bool :=
  ([(NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.var 35), true),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.lit 0x0000000000000100#64) (NoCompiler.Rel.Tm.var 35),
     false),
    (NoCompiler.Rel.Tm.br (NoCompiler.BrOp.bltu) (NoCompiler.Rel.Tm.var 33) (NoCompiler.Rel.Tm.lit 0x1000000000000000#64),
     true),
    (NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.bltu)
       (NoCompiler.Rel.Tm.var 33)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.var 34)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.mul)
           (NoCompiler.Rel.Tm.lit 0x0000000000000002#64)
           (NoCompiler.Rel.Tm.var 35))),
     false),
    (NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.bltu)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.var 34)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.mul)
           (NoCompiler.Rel.Tm.lit 0x0000000000000002#64)
           (NoCompiler.Rel.Tm.var 35)))
       (NoCompiler.Rel.Tm.var 34),
     false)],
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
theorem row4_ok : TabNOk [row4] :=
  decOk_sound decArith_sound (by decide +kernel)

def row5 : Path × Tm × Bool :=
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
    (NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.bltu)
       (NoCompiler.Rel.Tm.var 33)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.var 34)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.mul)
           (NoCompiler.Rel.Tm.lit 0x0000000000000002#64)
           (NoCompiler.Rel.Tm.var 35))),
     false),
    (NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.bltu)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.var 34)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.mul)
           (NoCompiler.Rel.Tm.lit 0x0000000000000002#64)
           (NoCompiler.Rel.Tm.var 35)))
       (NoCompiler.Rel.Tm.var 34),
     false)],
   NoCompiler.Rel.Tm.br
     (NoCompiler.BrOp.bltu)
     (NoCompiler.Rel.Tm.rop (NoCompiler.ROp.add) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.lit 0x0000000000000001#64))
     (NoCompiler.Rel.Tm.var 35),
   true)
theorem row5_ok : TabNOk [row5] :=
  decOk_sound decArith_sound (by decide +kernel)

def row6 : Path × Tm × Bool :=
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
    (NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.bltu)
       (NoCompiler.Rel.Tm.var 33)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.var 34)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.mul)
           (NoCompiler.Rel.Tm.lit 0x0000000000000002#64)
           (NoCompiler.Rel.Tm.var 35))),
     false),
    (NoCompiler.Rel.Tm.br
       (NoCompiler.BrOp.bltu)
       (NoCompiler.Rel.Tm.rop
         (NoCompiler.ROp.add)
         (NoCompiler.Rel.Tm.var 34)
         (NoCompiler.Rel.Tm.rop
           (NoCompiler.ROp.mul)
           (NoCompiler.Rel.Tm.lit 0x0000000000000002#64)
           (NoCompiler.Rel.Tm.var 35)))
       (NoCompiler.Rel.Tm.var 34),
     false)],
   NoCompiler.Rel.Tm.br
     (NoCompiler.BrOp.beq)
     (NoCompiler.Rel.Tm.rop (NoCompiler.ROp.add) (NoCompiler.Rel.Tm.var 32) (NoCompiler.Rel.Tm.lit 0x0000000000000001#64))
     (NoCompiler.Rel.Tm.var 35),
   true)
theorem row6_ok : TabNOk [row6] :=
  decOk_sound decArith_sound (by decide +kernel)

def rows : TabN := [row0] ++ [row1] ++ [row2] ++ [row3] ++ [row4] ++ [row5] ++ [row6]
theorem rows_ok : TabNOk rows := ((((((row0_ok.append row1_ok).append row2_ok).append row3_ok).append row4_ok).append row5_ok).append row6_ok)
end PersonInitialMapRows
