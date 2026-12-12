import Person.Conv.FastPath.Block
import Person.Conv.FastPath.Prelude.Left
import Person.Conv.Code

/-!
# ConvPerChannel's outer certificate (block route)

`X` takes both sides from the entry `0x8d3e8` (one start state, `entrySide` on both sides) to the
reorder block's start (`BCI`: `0x8d69c` on the left, `nc_conv_body`'s post-prologue point
`0x10e31c` on the right), where `checkWithBlocks` hands over to the block; from the block's exit
cut the general checker runs on to the returns.

* `X.pre`: the entry facts, those of L's prelude (`XL`, conv/cert/pre-l.cert) over the entry registers
  (`preSubst`): the block's names for entry registers become those registers, its frame `sp`
  becomes `entry sp - 0x950`, the other names fresh variables, its memory the entry memory;
* the one cut: the block's own entry cut (`BCI.entryC`), so `Block.entryOk` there is immediate.
-/
namespace Person.ConvReorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder

/-- pre-l.cert's names at the entry: `PR`/`IS`/`FS` are `a0`/`a3`/`a5`; `a1 a2 a4 a6 ra` are
    themselves; `var 2` is the frame's `sp` (the entry `sp` less `0x950`); the rest (the shapes'
    dimensions, the stack arguments, the parameters' fields) are fresh. -/
def preTheta (v : Nat) : Option Tm :=
  if v == 43 then some (.var 10) else
  if v == 37 then some (.var 13) else
  if v == 36 then some (.var 15) else
  if v == 2 then some (.rop .sub (.var 2) (.lit 0x950#64)) else
  if v == 1 || v == 11 || v == 12 || v == 14 || v == 16 then some (.var v) else
  some (.var (5000 + v))

def preMu (m : Nat) : Option Tm := if m == 1 then some (.mvar 0) else none

def preX : List Tm := XL.left.C.facts.map (substUsing preTheta preMu)

/-- The callee-saved registers (with `sp`, `ra`) compared at the returns. -/
def keepX : List Reg := [1, 2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- The outer certificate: the entry facts and the block's entry cut. Zone: both frames below the
    entry `sp` (L's `0x950`, R's wrapper and body frames). -/
def X : Cert := { outs := [], zone := 0x1000, pre := preX, cuts := [BCI.entryC NoCompiler.ISA.RV64.Rel.Lowered.isa.ra] }

end Person.ConvReorder
