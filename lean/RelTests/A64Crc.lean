import NoCompiler.A64.Rel.Main

/-!
AArch64 CRC32 in the relational checker: `crc32x` of one 64-bit load is eight `crc32b` of
the eight byte loads (`crcRes`, A64/Rel/Exec.lean: the instruction becomes byte steps, the
bytes of a 64-bit load byte loads). A variant whose first step is `crc32cb` (the other
polynomial) is rejected.

Source (`clang --target=aarch64-unknown-elf`, `ld.lld --no-relax -Ttext=0x210120`):
```
crcL:	ldr x9, [x1];  crc32x w0, w0, x9;  ret
crcR:	ldrb w9, [x1, #i]; crc32b w0, w0, w9   (i = 0..7);  ret
crcW:	as crcR, with crc32cb for i = 0
```
-/
namespace RelTests.A64Crc
open NoCompiler NoCompiler.Rel NoCompiler.A64.Rel

def code : Code := ⟨0x210120#64, #[0xf9400029#32, 0x9ac94c00#32, 0xd65f03c0#32, 0x39400029#32, 0x1ac94000#32, 0x39400429#32, 0x1ac94000#32, 0x39400829#32, 0x1ac94000#32, 0x39400c29#32, 0x1ac94000#32, 0x39401029#32, 0x1ac94000#32, 0x39401429#32, 0x1ac94000#32, 0x39401829#32, 0x1ac94000#32, 0x39401c29#32, 0x1ac94000#32, 0xd65f03c0#32, 0x39400029#32, 0x1ac95000#32, 0x39400429#32, 0x1ac94000#32, 0x39400829#32, 0x1ac94000#32, 0x39400c29#32, 0x1ac94000#32, 0x39401029#32, 0x1ac94000#32, 0x39401429#32, 0x1ac94000#32, 0x39401829#32, 0x1ac94000#32, 0x39401c29#32, 0x1ac94000#32, 0xd65f03c0#32]⟩
def DL : Dom := [(0x210120, 12)]
def DR : Dom := [(0x21012c, 68)]
def DW : Dom := [(0x210170, 68)]

def X : Cert := { outs := [0], zone := 0, search := false }

theorem chk : A64.Rel.check code DL 0x210120 code DR 0x21012c X = true := by decide +kernel

set_option maxRecDepth 20000 in
theorem crc_equiv : A64.Rel.PartialEquiv code DL 0x210120 code DR 0x21012c (A64.Rel.Pre X) (obsOf X) :=
  check_sound (cL := code) (cR := code) (DL := DL) (DR := DR) (eL := 0x210120) (eR := 0x21012c)
    (X := X) chk

theorem crc32c_rejected : A64.Rel.check code DL 0x210120 code DW 0x210170 X = false := by decide +kernel

/--
info: 'RelTests.A64Crc.crc_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms crc_equiv

end RelTests.A64Crc
