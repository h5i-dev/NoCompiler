import Person.ConvPreLEnd
import Person.Conv.Guard.Basic
import Person.Conv.FastPath.Summary
import Person.Conv.FastPath.Right.Segment
open NoCompiler.ISA.RV64

/-! # R's entry segment (hand route): the patch from the entry to nc_conv_body's prelude start

`XR` is conv/pre-r.cert (`nocompiler-rel cert to-lean`; only `left` is used, checked over the
right code `cRc`). The guard is explored inline; its condition enters as entry facts: the guard
certificate's `hypT`, `alignedT` and `¬ okZeroT` over the entry registers, renamed to this cut's
variables (`renG`: entry sp = block sp + 0x950, a0/a3/a5/a7 = PR/IS/FS/BSH, entry memory M1). The
exit cut is the R prelude's start cut (`seg_to_pre`).
-/
namespace Person.ConvReorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder

def XR : ReorderCert :=
{ left := { C := { pcL := 0x8d3e8#64, pcR := 0x8d3e8#64, vars := [36, 37, 38, 43, 44], regsL := [((2 : Reg), ((.rop .add (.var 2) (.lit 0x950#64)) : Tm)), ((10 : Reg), ((.var 43) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 37) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 36) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 44) : Tm)), ((1 : Reg), ((.var 1) : Tm))], regsR := [((2 : Reg), ((.rop .add (.var 2) (.lit 0x950#64)) : Tm)), ((10 : Reg), ((.var 43) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 37) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 36) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 44) : Tm)), ((1 : Reg), ((.var 1) : Tm))], facts := [((.br .beq (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x950#64))) (.var 17)) : Tm), ((.br .beq (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x958#64))) (.var 38)) : Tm), ((.br .beq (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x960#64))) (.var 29)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 37) (.lit 0x4#64))) (.lit 0x1#64)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 37) (.lit 0x8#64))) (.var 3)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 37) (.lit 0xc#64))) (.var 4)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 37) (.lit 0x10#64))) (.var 31)) : Tm), ((.br .beq (.ld .lwu (.mvar 1) (.rop .add (.var 36) (.lit 0x8#64))) (.lit 0x1#64)) : Tm), ((.br .beq (.ld .lwu (.mvar 1) (.rop .add (.var 36) (.lit 0xc#64))) (.lit 0x1#64)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 36) (.lit 0x10#64))) (.var 31)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x958#64))) (.lit 0x8#64))) (.var 3)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x958#64))) (.lit 0xc#64))) (.var 4)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x958#64))) (.lit 0x10#64))) (.var 30)) : Tm), ((.br .blt (.lit 0x0#64) (.var 3)) : Tm), ((.br .blt (.lit 0x0#64) (.var 4)) : Tm), ((.br .blt (.lit 0x0#64) (.var 31)) : Tm), ((.br .blt (.lit 0x0#64) (.var 30)) : Tm), ((.br .blt (.var 3) (.lit 0x81#64)) : Tm), ((.br .blt (.var 4) (.lit 0x81#64)) : Tm), ((.br .blt (.var 31) (.lit 0x101#64)) : Tm), ((.br .blt (.var 30) (.lit 0x101#64)) : Tm), ((.br .beq (.ld .lh (.mvar 1) (.rop .add (.var 43) (.lit 0x2#64))) (.lit 0x0#64)) : Tm), ((.br .beq (.ld .lh (.mvar 1) (.rop .add (.var 43) (.lit 0x4#64))) (.lit 0x0#64)) : Tm), ((.br .beq (.ld .lh (.mvar 1) (.rop .add (.var 43) (.lit 0xa#64))) (.lit 0x1#64)) : Tm), ((.br .beq (.ld .lh (.mvar 1) (.rop .add (.var 43) (.lit 0xc#64))) (.lit 0x1#64)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 43) (.lit 0x14#64))) (.lit 0x80#64)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 43) (.lit 0x1c#64))) (.var 13)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 43) (.lit 0x28#64))) (.var 15)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 43) (.lit 0x2c#64))) (.var 10)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x958#64))) (.lit 0x4#64))) (.lit 0x1#64)) : Tm), ((.br .beq (.rop .or (.rop .or (.b2w (.br .blt (.ld .lw (.mvar 1) (.rop .add (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x958#64))) (.lit 0x8#64))) (.lit 0x1#64))) (.b2w (.br .blt (.ld .lw (.mvar 1) (.rop .add (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x958#64))) (.lit 0xc#64))) (.lit 0x1#64)))) (.b2w (.br .blt (.ite (.br .blt (.ld .lw (.mvar 1) (.rop .add (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x958#64))) (.lit 0x10#64))) (.ld .lw (.mvar 1) (.rop .add (.var 36) (.lit 0x4#64)))) (.ld .lw (.mvar 1) (.rop .add (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x958#64))) (.lit 0x10#64))) (.ld .lw (.mvar 1) (.rop .add (.var 36) (.lit 0x4#64)))) (.lit 0x1#64)))) (.lit 0x0#64)) : Tm), ((.br .blt (.lit 0x0#64) (.rwop .addw (.ld .lwu (.mvar 1) (.rop .add (.var 36) (.lit 0x8#64))) (.lit 0x0#64))) : Tm), ((.br .blt (.lit 0x0#64) (.rwop .addw (.ld .lwu (.mvar 1) (.rop .add (.var 36) (.lit 0xc#64))) (.lit 0x0#64))) : Tm), ((.br .blt (.lit 0x0#64) (.ld .lw (.mvar 1) (.rop .add (.var 36) (.lit 0x10#64)))) : Tm), ((.br .beq (.rwop .divw (.ld .lw (.mvar 1) (.rop .add (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x958#64))) (.lit 0x10#64))) (.rwop .divw (.ld .lw (.mvar 1) (.rop .add (.var 37) (.lit 0x10#64))) (.ld .lw (.mvar 1) (.rop .add (.var 36) (.lit 0x10#64))))) (.var 30)) : Tm), ((.br .bltu (.lit 0x0#64) (.rop .mul (.rop .mul (.ld .lw (.mvar 1) (.rop .add (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x958#64))) (.lit 0x8#64))) (.ld .lw (.mvar 1) (.rop .add (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x958#64))) (.lit 0xc#64)))) (.ld .lw (.mvar 1) (.rop .add (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x958#64))) (.lit 0x10#64))))) : Tm), ((.bnot (.br .bltu (.var 43) (.rop .add (.var 2) (.lit 0x968#64)))) : Tm), ((.bnot (.br .bltu (.rop .add (.var 43) (.lit 0x30#64)) (.var 43))) : Tm), ((.bnot (.br .bltu (.var 37) (.rop .add (.var 2) (.lit 0x968#64)))) : Tm), ((.bnot (.br .bltu (.rop .add (.var 37) (.lit 0x18#64)) (.var 37))) : Tm), ((.bnot (.br .bltu (.var 36) (.rop .add (.var 2) (.lit 0x968#64)))) : Tm), ((.bnot (.br .bltu (.rop .add (.var 36) (.lit 0x18#64)) (.var 36))) : Tm), ((.bnot (.br .bltu (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x958#64))) (.rop .add (.var 2) (.lit 0x968#64)))) : Tm), ((.bnot (.br .bltu (.rop .add (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x958#64))) (.lit 0x18#64)) (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x958#64))))) : Tm), ((.bnot (.br .bltu (.rop .add (.var 2) (.lit 0x968#64)) (.var 2))) : Tm), ((.bnot (.br .bltu (.var 3) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.lit 0x80#64) (.var 3))) : Tm), ((.bnot (.br .bltu (.var 4) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.lit 0x80#64) (.var 4))) : Tm), ((.bnot (.br .bltu (.var 30) (.lit 0x2#64))) : Tm), ((.bnot (.br .bltu (.lit 0x100#64) (.var 30))) : Tm), ((.bnot (.br .bltu (.var 31) (.lit 0x8#64))) : Tm), ((.bnot (.br .bltu (.lit 0x100#64) (.var 31))) : Tm), ((.bnot (.br .bltu (.var 2) (.rop .add (.var 29) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30))))) : Tm), ((.br .bltu (.var 2) (.lit 0x1000000000000000#64)) : Tm), ((.bnot (.br .bltu (.var 29) (.rop .add (.var 14) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 31))))) : Tm), ((.bnot (.br .bltu (.var 29) (.rop .add (.var 16) (.rop .mul (.var 30) (.var 31))))) : Tm), ((.bnot (.br .bltu (.var 29) (.rop .add (.var 11) (.rop .mul (.lit 0x4#64) (.var 30))))) : Tm), ((.bnot (.br .bltu (.var 29) (.rop .add (.var 12) (.rop .mul (.lit 0x4#64) (.var 30))))) : Tm), ((.bnot (.br .bltu (.var 29) (.rop .add (.var 17) (.rop .mul (.lit 0x4#64) (.var 30))))) : Tm)] }, exit := 0x10e31c#64, rank := (.lit 0x0#64), N := (.lit 0x1#64), cells := [(.reg 29)], zone := 0, zoneHi := 2384, fuel := 400 }, right := { C := { pcL := 0x8d3e8#64, pcR := 0x8d3e8#64, vars := [], regsL := [((2 : Reg), ((.var 2) : Tm))], regsR := [((2 : Reg), ((.var 2) : Tm))], facts := [] }, exit := 0x10e31c#64, rank := (.lit 0x0#64), N := (.lit 0x1#64), cells := [(.reg 29)], zone := 0, zoneHi := 2384, fuel := 400 }, out := ((.var 29) : Tm), len := ((.lit 0x1#64) : Tm), lemmas := [{ lem := .mulwExact, args := [((.var 3) : Tm), ((.var 4) : Tm), ((.lit 0x80#64) : Tm), ((.lit 0x80#64) : Tm)] }, { lem := .mulwExact, args := [((.var 4) : Tm), ((.var 3) : Tm), ((.lit 0x80#64) : Tm), ((.lit 0x80#64) : Tm)] }, { lem := .mulwExact, args := [((.rop .mul (.var 3) (.var 4)) : Tm), ((.var 30) : Tm), ((.lit 0x4000#64) : Tm), ((.lit 0x100#64) : Tm)] }, { lem := .mulwExact, args := [((.rop .mul (.var 3) (.var 4)) : Tm), ((.var 31) : Tm), ((.lit 0x4000#64) : Tm), ((.lit 0x100#64) : Tm)] }, { lem := .mulwExact, args := [((.var 30) : Tm), ((.var 31) : Tm), ((.lit 0x100#64) : Tm), ((.lit 0x100#64) : Tm)] }, { lem := .mulwExact, args := [((.var 31) : Tm), ((.var 30) : Tm), ((.lit 0x100#64) : Tm), ((.lit 0x100#64) : Tm)] }, { lem := .mulBound, args := [((.var 3) : Tm), ((.var 4) : Tm), ((.lit 0x80#64) : Tm), ((.lit 0x80#64) : Tm)] }, { lem := .mulBound, args := [((.rop .mul (.var 3) (.var 4)) : Tm), ((.var 30) : Tm), ((.lit 0x4000#64) : Tm), ((.lit 0x100#64) : Tm)] }, { lem := .mulBound, args := [((.rop .mul (.var 3) (.var 4)) : Tm), ((.var 31) : Tm), ((.lit 0x4000#64) : Tm), ((.lit 0x100#64) : Tm)] }, { lem := .mulBound, args := [((.var 30) : Tm), ((.var 31) : Tm), ((.lit 0x100#64) : Tm), ((.lit 0x100#64) : Tm)] }, { lem := .mulBound, args := [((.lit 0x4#64) : Tm), ((.var 30) : Tm), ((.lit 0x4#64) : Tm), ((.lit 0x100#64) : Tm)] }] }

/-- The guard certificate's entry variables as this cut's. -/
def renV : Nat → Tm
  | 2 => .rop .add (.var 2) (.lit 0x950#64)
  | 10 => .var 43
  | 13 => .var 37
  | 15 => .var 36
  | 17 => .var 44
  | i => .var i

def renG : Tm → Tm
  | .var i => renV i
  | .mvar _ => .mvar 1
  | .rop op a b => .rop op (renG a) (renG b)
  | .rwop op a b => .rwop op (renG a) (renG b)
  | .uop op a => .uop op (renG a)
  | .sh op a n => .sh op (renG a) n
  | .shw op a n => .shw op (renG a) n
  | .ld op m a => .ld op (renG m) (renG a)
  | .uf k a b c => .uf k (renG a) (renG b) (renG c)
  | .b2w c => .b2w (renG c)
  | .br op a b => .br op (renG a) (renG b)
  | .bnot c => .bnot (renG c)
  | .ite c a b => .ite (renG c) (renG a) (renG b)
  | .st w m a v => .st w (renG m) (renG a) (renG v)
  | t => t

/-- The guard's condition (Hyp and Guard) as entry facts of this cut. -/
def guardFacts : List Tm :=
  (Person.ConvGuard.hypT ++ [Person.ConvGuard.alignedT, .bnot Person.ConvGuard.okZeroT]).map renG

/-- The candidate prelude establishes its packed buffer on the first visit to the loop. -/
def preRS : Spec :=
  Person.Fast.PairCellRightSegment.spec.asPre { (BCI.preR.getD BCI.R.right) with bufs := [] }

/-- R's entry segment: pre-r.cert's start with the guard facts, the prelude's start cut as exit. -/
def startR : Cut := { XR.left.C with facts := XR.left.C.facts ++ guardFacts }

def preRB : Spec :=
  { XR.left with C := startR, exitC := some preRS.preC, exitBufs := preRS.bufs, cells := [],
                 hints := RC.hints ++ XL.hints ++ XR.hints }

end Person.ConvReorder
