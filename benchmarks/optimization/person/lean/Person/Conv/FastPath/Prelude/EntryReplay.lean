import NoCompiler.ISA.RV64.Rel.Checker.Replay
import Person.Conv.FinalImage
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel


set_option maxHeartbeats 2500000

namespace Person.Fast

namespace LPrelude
open NoCompiler NoCompiler.Rel

def code : Code := ⟨0x8d3e8, #[0xea010113#32, 0x14113c23#32, 0x14813823#32, 0x14913423#32, 0x15213023#32, 0x13313c23#32, 0x13413823#32, 0x13513423#32, 0x13613023#32, 0x11713c23#32, 0x11813823#32, 0x11913423#32, 0x11a13023#32, 0x0fb13c23#32, 0x16813883#32, 0x06d13423#32, 0x0046a683#32, 0x09113423#32, 0x0048a883#32, 0x0ad8c6b3#32, 0x07013023#32, 0x04e13c23#32, 0x0ac13423#32, 0x0ab13023#32, 0x00d13423#32, 0x04d05063#32, 0x0047a583#32, 0x08813683#32, 0x0106a603#32, 0x0086a703#32, 0x00c6a683#32, 0x0ab64633#32, 0x02e13423#32, 0x00172593#32, 0x08c13023#32, 0x00162613#32, 0x04d13023#32, 0x0016a693#32, 0x00d5e5b3#32, 0x00c5e5b3#32, 0x04058063#32, 0x15813083#32, 0x15013403#32, 0x14813483#32, 0x14013903#32, 0x13813983#32, 0x13013a03#32, 0x12813a83#32, 0x12013b03#32, 0x11813b83#32, 0x11013c03#32, 0x10813c83#32, 0x10013d03#32, 0x0f813d83#32, 0x16010113#32, 0x00008067#32, 0x17013583#32, 0x06b13c23#32, 0x16013603#32, 0x01c52583#32, 0x0ab13c23#32, 0x0087e683#32, 0x02852583#32, 0x0cb13c23#32, 0x02c52583#32, 0x0cb13823#32, 0x0ed13823#32, 0x0006859b#32, 0x0ac13823#32, 0x2cb05463#32, 0x00c7e983#32, 0x0009859b#32, 0x38b05063#32, 0x0107ab03#32, 0x43605e63#32, 0x00000393#32, 0x01452d03#32, 0x00a51683#32, 0x00c51583#32, 0x02b13023#32, 0x00e51d83#32, 0x01051b83#32, 0x00251703#32, 0x06813603#32, 0x01062583#32, 0x00451503#32, 0x00a13c23#32, 0x00862c03#32, 0x00c62c83#32, 0x0365c53b#32, 0x08013583#32, 0x02a5c53b#32, 0x04a13423#32, 0x02e13823#32, 0x40e00533#32, 0x00a13823#32, 0x04f13823#32, 0x02d13c23#32, 0x0100006f#32, 0x0013839b#32, 0x00813503#32, 0xf0a3d8e3#32, 0x00000713#32, 0x06713823#32, 0x0100006f#32, 0x0017071b#32, 0x02813503#32, 0xfea750e3#32, 0x00000813#32, 0x02013503#32, 0x02a7053b#32, 0x01813583#32, 0x40b5043b#32, 0x01013503#32, 0x0ea13023#32, 0x08e13823#32, 0x0200006f#32, 0x0018081b#32, 0x03813683#32, 0x0e013503#32, 0x00d5053b#32, 0x0ea13023#32, 0x04013503#32, 0xfaa85ce3#32, 0x00000e13#32, 0x00000493#32, 0x02d8053b#32, 0x03013583#32, 0x40b50a3b#32, 0x09013c23#32, 0x0ac0006f#32, 0x0b013583#32, 0x1c058263#32, 0x0c013483#32, 0x20b4c5b3#32, 0x0005a583#32, 0x00a5853b#32, 0x0a013583#32, 0x20b4c5b3#32, 0x0005a583#32, 0x0a813603#32, 0x20c4c633#32, 0x00062603#32, 0x00000097#32, 0x5d0080e7#32, 0x0b813583#32, 0x00b5053b#32, 0x0d813583#32, 0x0ab56533#32, 0x08813683#32, 0x0086a583#32, 0x0d013603#32, 0x0aa64533#32, 0x00c6a603#32, 0x0106a683#32, 0x07013383#32, 0x027585bb#32, 0x09013703#32, 0x00e585bb#32, 0x02c585bb#32, 0x09813803#32, 0x010585bb#32, 0x02d585bb#32, 0x009585bb#32, 0x07813603#32, 0x00b605b3#32, 0x00a58023#32, 0x00148493#32, 0x0c813e03#32, 0x001e0e1b#32, 0x08013503#32, 0x05013783#32, 0xf2a482e3#32]⟩
def domain : Dom := [(0x8d3e8, 692)]
def cuts : List (Word × Nat) := [(0x8d48c, 1), (0x8d69c, 1), (0x8d7c4, 1), (0x8d888, 1), (0x8d94c, 1)]
def entry : Word := 0x8d3e8
def fuel : Nat := 256
def tree : Gen.Replay :=
  (.next 0x8d3e8 0xea010113 (.next 0x8d3ec 0x14113c23 (.next 0x8d3f0 0x14813823 (.next 0x8d3f4 0x14913423 (.next 0x8d3f8 0x15213023 (.next 0x8d3fc 0x13313c23 (.next 0x8d400 0x13413823 (.next 0x8d404 0x13513423 (.next 0x8d408 0x13613023 (.next 0x8d40c 0x11713c23 (.next 0x8d410 0x11813823 (.next 0x8d414 0x11913423 (.next 0x8d418 0x11a13023 (.next 0x8d41c 0x0fb13c23 (.next 0x8d420 0x16813883 (.next 0x8d424 0x06d13423 (.next 0x8d428 0x0046a683 (.next 0x8d42c 0x09113423 (.next 0x8d430 0x0048a883 (.next 0x8d434 0x0ad8c6b3 (.next 0x8d438 0x07013023 (.next 0x8d43c 0x04e13c23 (.next 0x8d440 0x0ac13423 (.next 0x8d444 0x0ab13023 (.next 0x8d448 0x00d13423 (.fork 0x8d44c 0x04d05063 (.stop (some 0x8d48c)) (.next 0x8d450 0x0047a583 (.next 0x8d454 0x08813683 (.next 0x8d458 0x0106a603 (.next 0x8d45c 0x0086a703 (.next 0x8d460 0x00c6a683 (.next 0x8d464 0x0ab64633 (.next 0x8d468 0x02e13423 (.next 0x8d46c 0x00172593 (.next 0x8d470 0x08c13023 (.next 0x8d474 0x00162613 (.next 0x8d478 0x04d13023 (.next 0x8d47c 0x0016a693 (.next 0x8d480 0x00d5e5b3 (.next 0x8d484 0x00c5e5b3 (.fork 0x8d488 0x04058063 (.next 0x8d4c8 0x17013583 (.next 0x8d4cc 0x06b13c23 (.next 0x8d4d0 0x16013603 (.next 0x8d4d4 0x01c52583 (.next 0x8d4d8 0x0ab13c23 (.next 0x8d4dc 0x0087e683 (.next 0x8d4e0 0x02852583 (.next 0x8d4e4 0x0cb13c23 (.next 0x8d4e8 0x02c52583 (.next 0x8d4ec 0x0cb13823 (.next 0x8d4f0 0x0ed13823 (.next 0x8d4f4 0x0006859b (.next 0x8d4f8 0x0ac13823 (.fork 0x8d4fc 0x2cb05463 (.stop (some 0x8d7c4)) (.next 0x8d500 0x00c7e983 (.next 0x8d504 0x0009859b (.fork 0x8d508 0x38b05063 (.stop (some 0x8d888)) (.next 0x8d50c 0x0107ab03 (.fork 0x8d510 0x43605e63 (.stop (some 0x8d94c)) (.next 0x8d514 0x00000393 (.next 0x8d518 0x01452d03 (.next 0x8d51c 0x00a51683 (.next 0x8d520 0x00c51583 (.next 0x8d524 0x02b13023 (.next 0x8d528 0x00e51d83 (.next 0x8d52c 0x01051b83 (.next 0x8d530 0x00251703 (.next 0x8d534 0x06813603 (.next 0x8d538 0x01062583 (.next 0x8d53c 0x00451503 (.next 0x8d540 0x00a13c23 (.next 0x8d544 0x00862c03 (.next 0x8d548 0x00c62c83 (.next 0x8d54c 0x0365c53b (.next 0x8d550 0x08013583 (.next 0x8d554 0x02a5c53b (.next 0x8d558 0x04a13423 (.next 0x8d55c 0x02e13823 (.next 0x8d560 0x40e00533 (.next 0x8d564 0x00a13823 (.next 0x8d568 0x04f13823 (.next 0x8d56c 0x02d13c23 (.next 0x8d570 0x0100006f (.next 0x8d580 0x00000713 (.next 0x8d584 0x06713823 (.next 0x8d588 0x0100006f (.next 0x8d598 0x00000813 (.next 0x8d59c 0x02013503 (.next 0x8d5a0 0x02a7053b (.next 0x8d5a4 0x01813583 (.next 0x8d5a8 0x40b5043b (.next 0x8d5ac 0x01013503 (.next 0x8d5b0 0x0ea13023 (.next 0x8d5b4 0x08e13823 (.next 0x8d5b8 0x0200006f (.next 0x8d5d8 0x00000e13 (.next 0x8d5dc 0x00000493 (.next 0x8d5e0 0x02d8053b (.next 0x8d5e4 0x03013583 (.next 0x8d5e8 0x40b50a3b (.next 0x8d5ec 0x09013c23 (.next 0x8d5f0 0x0ac0006f (.stop (some 0x8d69c)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.stop (some 0x8d48c)))))))))))))))))))))))))))))))))))))))))))
def seed : Path := factsPath []
def outcomes := (replaySegment code domain cuts fuel entry seed tree).getD []
theorem accepted : (replaySegment code domain cuts fuel entry seed tree).isSome = true := by decide +kernel
theorem checked : replaySegment code domain cuts fuel entry seed tree = some outcomes := Gen.replayOut_eq_some accepted

end LPrelude

namespace RJump
open NoCompiler NoCompiler.Rel

def code : Code := ⟨0x8d3e8, #[0x4198006f#32]⟩
def domain : Dom := [(0x8d3e8, 4)]
def cuts : List (Word × Nat) := [(0x10e000, 1)]
def entry : Word := 0x8d3e8
def fuel : Nat := 256
def tree : Gen.Replay :=
  (.next 0x8d3e8 0x4198006f (.stop (some 0x10e000)))
def seed : Path := factsPath []
def outcomes := (replaySegment code domain cuts fuel entry seed tree).getD []
theorem accepted : (replaySegment code domain cuts fuel entry seed tree).isSome = true := by decide +kernel
theorem checked : replaySegment code domain cuts fuel entry seed tree = some outcomes := Gen.replayOut_eq_some accepted

end RJump

namespace RPatch
open NoCompiler NoCompiler.Rel

def code : Code := ⟨0x10e000, #[0xfa010113#32, 0x00113c23#32, 0x02a13023#32, 0x02b13423#32, 0x02c13823#32, 0x02d13c23#32, 0x04e13023#32, 0x04f13423#32, 0x05013823#32, 0x05113c23#32, 0x06013283#32, 0x00513023#32, 0x06813283#32, 0x00513423#32, 0x07013283#32, 0x00513823#32, 0x00000097#32, 0x054080e7#32, 0x00050293#32, 0x02013503#32, 0x02813583#32, 0x03013603#32, 0x03813683#32, 0x04013703#32, 0x04813783#32, 0x05013803#32, 0x05813883#32, 0x00028c63#32, 0x00000097#32, 0x270080e7#32, 0x01813083#32, 0x06010113#32, 0x00008067#32, 0x01813083#32, 0x06010113#32, 0x00000317#32, 0x59030067#32, 0xff010113#32, 0x00813423#32, 0x01813e03#32, 0x01013303#32, 0x00a5e8b3#32, 0x00c8e8b3#32, 0x00d8e8b3#32, 0x00f8e8b3#32, 0x0068e8b3#32, 0x01c8e8b3#32, 0x0038f293#32, 0x00000893#32, 0x20029663#32, 0x02013283#32, 0x0106e383#32, 0x0047a883#32, 0x0087ae83#32, 0x00c7af03#32, 0x0086af83#32, 0x0107a783#32, 0x001ece93#32, 0x001f4f13#32, 0x01eeeeb3#32, 0x0077c7b3#32, 0x00a55f03#32, 0x00fee7b3#32, 0x00c55e83#32, 0x0007879b#32, 0x001f4f13#32, 0x01e7e7b3#32, 0x001ece93#32, 0x00255f03#32, 0x00455403#32, 0x01d7e7b3#32, 0x00c6ae83#32, 0x0046a683#32, 0x01e46f33#32, 0x01e7e7b3#32, 0x004e2f03#32, 0x0016c693#32, 0x00f6e6b3#32, 0x008e2783#32, 0x001f4f13#32, 0x00df66b3#32, 0x00ce2f03#32, 0x01f7c7b3#32, 0x010e2e03#32, 0x00d7e6b3#32, 0x01df47b3#32, 0x00d7e6b3#32, 0x011e47b3#32, 0x00d7e6b3#32, 0x0016b693#32, 0xffff879b#32, 0xfffe8e1b#32, 0x00fe67b3#32, 0x0807b793#32, 0x00d7f6b3#32, 0xfff3879b#32, 0x1007b793#32, 0x00d7f6b3#32, 0x0073f793#32, 0x0017b793#32, 0x00d7f6b3#32, 0x01452783#32, 0xfff8851b#32, 0x10053513#32, 0x00d57533#32, 0xf8078693#32, 0x0016b693#32, 0x020f9793#32, 0x020e9e13#32, 0x02fe3e33#32, 0x02089e93#32, 0x020edf13#32, 0x03ee07b3#32, 0x027e0e33#32, 0x00573fb3#32, 0x40e28433#32, 0x01c43e33#32, 0x001e4e13#32, 0x01cffe33#32, 0x001fcf93#32, 0x40570733#32, 0x00f73733#32, 0x00174713#32, 0x00eff733#32, 0x00ee6733#32, 0x027f03b3#32, 0x00583e33#32, 0x41028f33#32, 0x007f33b3#32, 0x0013c393#32, 0x007e73b3#32, 0x001e4e13#32, 0x40580833#32, 0x00f83833#32, 0x00184813#32, 0x010e7833#32, 0x0103e833#32, 0x01077733#32, 0x00133813#32, 0x01eed393#32, 0x00533e33#32, 0x40628eb3#32, 0x007ebeb3#32, 0x001ece93#32, 0x01de7eb3#32, 0x001e4e13#32, 0x40530333#32, 0x00f33333#32, 0x00134313#32, 0x006e7333#32, 0x006ee333#32, 0x00686833#32, 0x01077733#32, 0x0055b833#32, 0x40b28333#32, 0x00733333#32, 0x00134313#32, 0x00687333#32, 0x00184813#32, 0x405585b3#32, 0x00f5b5b3#32, 0x0015c593#32, 0x00b875b3#32, 0x00b365b3#32, 0x00e5f5b3#32, 0x00563733#32, 0x40c28833#32, 0x00783833#32, 0x00184813#32, 0x01077833#32, 0x00174713#32, 0x40560633#32, 0x00f63633#32, 0x00164613#32, 0x00c77633#32, 0x00c86633#32, 0x00b675b3#32, 0x4115f5b3#32, 0x00d5f5b3#32, 0x00b578b3#32, 0x00088513#32, 0x00813403#32, 0x01010113#32, 0x00008067#32]⟩
def domain : Dom := [(0x10e000, 736)]
def cuts : List (Word × Nat) := [(0x10e084, 1), (0x10e2e0, 1)]
def entry : Word := 0x10e000
def fuel : Nat := 256
def tree : Gen.Replay :=
  (.next 0x10e000 0xfa010113 (.next 0x10e004 0x00113c23 (.next 0x10e008 0x02a13023 (.next 0x10e00c 0x02b13423 (.next 0x10e010 0x02c13823 (.next 0x10e014 0x02d13c23 (.next 0x10e018 0x04e13023 (.next 0x10e01c 0x04f13423 (.next 0x10e020 0x05013823 (.next 0x10e024 0x05113c23 (.next 0x10e028 0x06013283 (.next 0x10e02c 0x00513023 (.next 0x10e030 0x06813283 (.next 0x10e034 0x00513423 (.next 0x10e038 0x07013283 (.next 0x10e03c 0x00513823 (.next 0x10e040 0x00000097 (.next 0x10e044 0x054080e7 (.next 0x10e094 0xff010113 (.next 0x10e098 0x00813423 (.next 0x10e09c 0x01813e03 (.next 0x10e0a0 0x01013303 (.next 0x10e0a4 0x00a5e8b3 (.next 0x10e0a8 0x00c8e8b3 (.next 0x10e0ac 0x00d8e8b3 (.next 0x10e0b0 0x00f8e8b3 (.next 0x10e0b4 0x0068e8b3 (.next 0x10e0b8 0x01c8e8b3 (.next 0x10e0bc 0x0038f293 (.next 0x10e0c0 0x00000893 (.fork 0x10e0c4 0x20029663 (.next 0x10e2d0 0x00088513 (.next 0x10e2d4 0x00813403 (.next 0x10e2d8 0x01010113 (.next 0x10e2dc 0x00008067 (.next 0x10e048 0x00050293 (.next 0x10e04c 0x02013503 (.next 0x10e050 0x02813583 (.next 0x10e054 0x03013603 (.next 0x10e058 0x03813683 (.next 0x10e05c 0x04013703 (.next 0x10e060 0x04813783 (.next 0x10e064 0x05013803 (.next 0x10e068 0x05813883 (.fork 0x10e06c 0x00028c63 (.stop (some 0x10e084)) (.next 0x10e070 0x00000097 (.next 0x10e074 0x270080e7 (.stop (some 0x10e2e0)))))))))))))))))) (.next 0x10e0c8 0x02013283 (.next 0x10e0cc 0x0106e383 (.next 0x10e0d0 0x0047a883 (.next 0x10e0d4 0x0087ae83 (.next 0x10e0d8 0x00c7af03 (.next 0x10e0dc 0x0086af83 (.next 0x10e0e0 0x0107a783 (.next 0x10e0e4 0x001ece93 (.next 0x10e0e8 0x001f4f13 (.next 0x10e0ec 0x01eeeeb3 (.next 0x10e0f0 0x0077c7b3 (.next 0x10e0f4 0x00a55f03 (.next 0x10e0f8 0x00fee7b3 (.next 0x10e0fc 0x00c55e83 (.next 0x10e100 0x0007879b (.next 0x10e104 0x001f4f13 (.next 0x10e108 0x01e7e7b3 (.next 0x10e10c 0x001ece93 (.next 0x10e110 0x00255f03 (.next 0x10e114 0x00455403 (.next 0x10e118 0x01d7e7b3 (.next 0x10e11c 0x00c6ae83 (.next 0x10e120 0x0046a683 (.next 0x10e124 0x01e46f33 (.next 0x10e128 0x01e7e7b3 (.next 0x10e12c 0x004e2f03 (.next 0x10e130 0x0016c693 (.next 0x10e134 0x00f6e6b3 (.next 0x10e138 0x008e2783 (.next 0x10e13c 0x001f4f13 (.next 0x10e140 0x00df66b3 (.next 0x10e144 0x00ce2f03 (.next 0x10e148 0x01f7c7b3 (.next 0x10e14c 0x010e2e03 (.next 0x10e150 0x00d7e6b3 (.next 0x10e154 0x01df47b3 (.next 0x10e158 0x00d7e6b3 (.next 0x10e15c 0x011e47b3 (.next 0x10e160 0x00d7e6b3 (.next 0x10e164 0x0016b693 (.next 0x10e168 0xffff879b (.next 0x10e16c 0xfffe8e1b (.next 0x10e170 0x00fe67b3 (.next 0x10e174 0x0807b793 (.next 0x10e178 0x00d7f6b3 (.next 0x10e17c 0xfff3879b (.next 0x10e180 0x1007b793 (.next 0x10e184 0x00d7f6b3 (.next 0x10e188 0x0073f793 (.next 0x10e18c 0x0017b793 (.next 0x10e190 0x00d7f6b3 (.next 0x10e194 0x01452783 (.next 0x10e198 0xfff8851b (.next 0x10e19c 0x10053513 (.next 0x10e1a0 0x00d57533 (.next 0x10e1a4 0xf8078693 (.next 0x10e1a8 0x0016b693 (.next 0x10e1ac 0x020f9793 (.next 0x10e1b0 0x020e9e13 (.next 0x10e1b4 0x02fe3e33 (.next 0x10e1b8 0x02089e93 (.next 0x10e1bc 0x020edf13 (.next 0x10e1c0 0x03ee07b3 (.next 0x10e1c4 0x027e0e33 (.next 0x10e1c8 0x00573fb3 (.next 0x10e1cc 0x40e28433 (.next 0x10e1d0 0x01c43e33 (.next 0x10e1d4 0x001e4e13 (.next 0x10e1d8 0x01cffe33 (.next 0x10e1dc 0x001fcf93 (.next 0x10e1e0 0x40570733 (.next 0x10e1e4 0x00f73733 (.next 0x10e1e8 0x00174713 (.next 0x10e1ec 0x00eff733 (.next 0x10e1f0 0x00ee6733 (.next 0x10e1f4 0x027f03b3 (.next 0x10e1f8 0x00583e33 (.next 0x10e1fc 0x41028f33 (.next 0x10e200 0x007f33b3 (.next 0x10e204 0x0013c393 (.next 0x10e208 0x007e73b3 (.next 0x10e20c 0x001e4e13 (.next 0x10e210 0x40580833 (.next 0x10e214 0x00f83833 (.next 0x10e218 0x00184813 (.next 0x10e21c 0x010e7833 (.next 0x10e220 0x0103e833 (.next 0x10e224 0x01077733 (.next 0x10e228 0x00133813 (.next 0x10e22c 0x01eed393 (.next 0x10e230 0x00533e33 (.next 0x10e234 0x40628eb3 (.next 0x10e238 0x007ebeb3 (.next 0x10e23c 0x001ece93 (.next 0x10e240 0x01de7eb3 (.next 0x10e244 0x001e4e13 (.next 0x10e248 0x40530333 (.next 0x10e24c 0x00f33333 (.next 0x10e250 0x00134313 (.next 0x10e254 0x006e7333 (.next 0x10e258 0x006ee333 (.next 0x10e25c 0x00686833 (.next 0x10e260 0x01077733 (.next 0x10e264 0x0055b833 (.next 0x10e268 0x40b28333 (.next 0x10e26c 0x00733333 (.next 0x10e270 0x00134313 (.next 0x10e274 0x00687333 (.next 0x10e278 0x00184813 (.next 0x10e27c 0x405585b3 (.next 0x10e280 0x00f5b5b3 (.next 0x10e284 0x0015c593 (.next 0x10e288 0x00b875b3 (.next 0x10e28c 0x00b365b3 (.next 0x10e290 0x00e5f5b3 (.next 0x10e294 0x00563733 (.next 0x10e298 0x40c28833 (.next 0x10e29c 0x00783833 (.next 0x10e2a0 0x00184813 (.next 0x10e2a4 0x01077833 (.next 0x10e2a8 0x00174713 (.next 0x10e2ac 0x40560633 (.next 0x10e2b0 0x00f63633 (.next 0x10e2b4 0x00164613 (.next 0x10e2b8 0x00c77633 (.next 0x10e2bc 0x00c86633 (.next 0x10e2c0 0x00b675b3 (.next 0x10e2c4 0x4115f5b3 (.next 0x10e2c8 0x00d5f5b3 (.next 0x10e2cc 0x00b578b3 (.next 0x10e2d0 0x00088513 (.next 0x10e2d4 0x00813403 (.next 0x10e2d8 0x01010113 (.next 0x10e2dc 0x00008067 (.next 0x10e048 0x00050293 (.next 0x10e04c 0x02013503 (.next 0x10e050 0x02813583 (.next 0x10e054 0x03013603 (.next 0x10e058 0x03813683 (.next 0x10e05c 0x04013703 (.next 0x10e060 0x04813783 (.next 0x10e064 0x05013803 (.next 0x10e068 0x05813883 (.fork 0x10e06c 0x00028c63 (.stop (some 0x10e084)) (.next 0x10e070 0x00000097 (.next 0x10e074 0x270080e7 (.stop (some 0x10e2e0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def seed : Path := factsPath []
def outcomes := (replaySegment code domain cuts fuel entry seed tree).getD []
theorem accepted : (replaySegment code domain cuts fuel entry seed tree).isSome = true := by decide +kernel
theorem checked : replaySegment code domain cuts fuel entry seed tree = some outcomes := Gen.replayOut_eq_some accepted

end RPatch

namespace RRepackStep
open NoCompiler NoCompiler.Rel

def code : Code := ⟨0x10e3f0, #[0x01a606b3#32, 0x00068683#32, 0x00060703#32, 0x01869693#32, 0x00e686b3#32, 0x00d53023#32, 0x00850513#32, 0xfff58593#32, 0x00160613#32, 0xfc059ee3#32]⟩
def domain : Dom := [(0x10e3f0, 40)]
def cuts : List (Word × Nat) := [(0x10e3f0, 1), (0x10e418, 1)]
def entry : Word := 0x10e3f0
def fuel : Nat := 256
def tree : Gen.Replay :=
  (.next 0x10e3f0 0x01a606b3 (.next 0x10e3f4 0x00068683 (.next 0x10e3f8 0x00060703 (.next 0x10e3fc 0x01869693 (.next 0x10e400 0x00e686b3 (.next 0x10e404 0x00d53023 (.next 0x10e408 0x00850513 (.next 0x10e40c 0xfff58593 (.next 0x10e410 0x00160613 (.fork 0x10e414 0xfc059ee3 (.stop (some 0x10e3f0)) (.stop (some 0x10e418))))))))))))
def seed : Path := factsPath []
def outcomes := (replaySegment code domain cuts fuel entry seed tree).getD []
theorem accepted : (replaySegment code domain cuts fuel entry seed tree).isSome = true := by decide +kernel
theorem checked : replaySegment code domain cuts fuel entry seed tree = some outcomes := Gen.replayOut_eq_some accepted

end RRepackStep

namespace RPostMap
open NoCompiler NoCompiler.Rel

def code : Code := ⟨0x10e418, #[0x05013423#32, 0x04013503#32, 0xf8050ae3#32, 0x05813503#32, 0x00251513#32, 0x00ac05b3#32, 0x06b13423#32, 0x02013603#32, 0x00a605b3#32, 0x06b13c23#32, 0x02813583#32, 0x00a58933#32, 0x00456513#32, 0x00ac06b3#32, 0x06d13023#32, 0x00a60b33#32, 0x00a589b3#32, 0x03013a83#32, 0x05013b83#32, 0x01013a03#32, 0x03c0006f#32]⟩
def domain : Dom := [(0x10e418, 84)]
def cuts : List (Word × Nat) := [(0x10e3b4, 1), (0x10e4a4, 1)]
def entry : Word := 0x10e418
def fuel : Nat := 256
def tree : Gen.Replay :=
  (.next 0x10e418 0x05013423 (.next 0x10e41c 0x04013503 (.fork 0x10e420 0xf8050ae3 (.stop (some 0x10e3b4)) (.next 0x10e424 0x05813503 (.next 0x10e428 0x00251513 (.next 0x10e42c 0x00ac05b3 (.next 0x10e430 0x06b13423 (.next 0x10e434 0x02013603 (.next 0x10e438 0x00a605b3 (.next 0x10e43c 0x06b13c23 (.next 0x10e440 0x02813583 (.next 0x10e444 0x00a58933 (.next 0x10e448 0x00456513 (.next 0x10e44c 0x00ac06b3 (.next 0x10e450 0x06d13023 (.next 0x10e454 0x00a60b33 (.next 0x10e458 0x00a589b3 (.next 0x10e45c 0x03013a83 (.next 0x10e460 0x05013b83 (.next 0x10e464 0x01013a03 (.next 0x10e468 0x03c0006f (.stop (some 0x10e4a4)))))))))))))))))))))))
def seed : Path := factsPath []
def outcomes := (replaySegment code domain cuts fuel entry seed tree).getD []
theorem accepted : (replaySegment code domain cuts fuel entry seed tree).isSome = true := by decide +kernel
theorem checked : replaySegment code domain cuts fuel entry seed tree = some outcomes := Gen.replayOut_eq_some accepted

end RPostMap

namespace RPostMapGuarded
open NoCompiler NoCompiler.Rel

def code : Code := ⟨0x10e418, #[0x05013423#32, 0x04013503#32, 0xf8050ae3#32, 0x05813503#32, 0x00251513#32, 0x00ac05b3#32, 0x06b13423#32, 0x02013603#32, 0x00a605b3#32, 0x06b13c23#32, 0x02813583#32, 0x00a58933#32, 0x00456513#32, 0x00ac06b3#32, 0x06d13023#32, 0x00a60b33#32, 0x00a589b3#32, 0x03013a83#32, 0x05013b83#32, 0x01013a03#32, 0x03c0006f#32]⟩
def domain : Dom := [(0x10e418, 84)]
def cuts : List (Word × Nat) := [(0x10e4a4, 1)]
def entry : Word := 0x10e418
def fuel : Nat := 256
def tree : Gen.Replay :=
  (.next 0x10e418 0x05013423 (.next 0x10e41c 0x04013503 (.pick 0x10e420 0xf8050ae3 false (.next 0x10e424 0x05813503 (.next 0x10e428 0x00251513 (.next 0x10e42c 0x00ac05b3 (.next 0x10e430 0x06b13423 (.next 0x10e434 0x02013603 (.next 0x10e438 0x00a605b3 (.next 0x10e43c 0x06b13c23 (.next 0x10e440 0x02813583 (.next 0x10e444 0x00a58933 (.next 0x10e448 0x00456513 (.next 0x10e44c 0x00ac06b3 (.next 0x10e450 0x06d13023 (.next 0x10e454 0x00a60b33 (.next 0x10e458 0x00a589b3 (.next 0x10e45c 0x03013a83 (.next 0x10e460 0x05013b83 (.next 0x10e464 0x01013a03 (.next 0x10e468 0x03c0006f (.stop (some 0x10e4a4)))))))))))))))))))))))
def seed : Path := factsPath [(.br .bne (.ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 0x40#64))) (.lit 0x0#64))]
def outcomes := (replaySegment code domain cuts fuel entry seed tree).getD []
theorem accepted : (replaySegment code domain cuts fuel entry seed tree).isSome = true := by decide +kernel
theorem checked : replaySegment code domain cuts fuel entry seed tree = some outcomes := Gen.replayOut_eq_some accepted

end RPostMapGuarded

namespace RSetup
open NoCompiler NoCompiler.Rel

def code : Code := ⟨0x10e2e0, #[0x81010113#32, 0x7e113423#32, 0x7e813023#32, 0x7c913c23#32, 0x7d213823#32, 0x7d313423#32, 0x7d413023#32, 0x7b513c23#32, 0x7b613823#32, 0x7b713423#32, 0x7b813023#32, 0x79913c23#32, 0x79a13823#32, 0x79b13423#32, 0xf0010113#32]⟩
def domain : Dom := [(0x10e2e0, 60)]
def cuts : List (Word × Nat) := [(0x10e31c, 1)]
def entry : Word := 0x10e2e0
def fuel : Nat := 256
def tree : Gen.Replay :=
  (.next 0x10e2e0 0x81010113 (.next 0x10e2e4 0x7e113423 (.next 0x10e2e8 0x7e813023 (.next 0x10e2ec 0x7c913c23 (.next 0x10e2f0 0x7d213823 (.next 0x10e2f4 0x7d313423 (.next 0x10e2f8 0x7d413023 (.next 0x10e2fc 0x7b513c23 (.next 0x10e300 0x7b613823 (.next 0x10e304 0x7b713423 (.next 0x10e308 0x7b813023 (.next 0x10e30c 0x79913c23 (.next 0x10e310 0x79a13823 (.next 0x10e314 0x79b13423 (.next 0x10e318 0xf0010113 (.stop (some 0x10e31c)))))))))))))))))
def seed : Path := factsPath []
def outcomes := (replaySegment code domain cuts fuel entry seed tree).getD []
theorem accepted : (replaySegment code domain cuts fuel entry seed tree).isSome = true := by decide +kernel
theorem checked : replaySegment code domain cuts fuel entry seed tree = some outcomes := Gen.replayOut_eq_some accepted

end RSetup

namespace RBody
open NoCompiler NoCompiler.Rel

def code : Code := ⟨0x10e31c, #[0x0047a783#32, 0x02e13823#32, 0x02c13423#32, 0x02b13023#32, 0x08f13023#32, 0x1ef05463#32, 0x04013c23#32, 0x000015b7#32, 0x9005859b#32, 0x00b105b3#32, 0x0005b583#32, 0x00001637#32, 0x8f06061b#32, 0x00c10633#32, 0x00063c03#32, 0x01c52c83#32, 0x0106e703#32, 0x00c6a603#32, 0x0086a683#32, 0x02852d83#32, 0x02c52483#32, 0x00070d1b#32, 0x02d6063b#32, 0x41f7551b#32, 0x01d5551b#32, 0x00e13c23#32, 0x00a7053b#32, 0x4035551b#32, 0x06a13823#32, 0x00100513#32, 0x04c13023#32, 0x0aa67533#32, 0x00a13823#32, 0x001d1513#32, 0x02a13c23#32, 0x00158513#32, 0x04a13823#32, 0x0300006f#32, 0x05813583#32, 0x00258593#32, 0x04813803#32, 0x03813503#32, 0x00a80833#32, 0x05013503#32, 0x00250513#32, 0x04a13823#32, 0x08013503#32, 0x04b13c23#32, 0x12a5de63#32, 0x03a05c63#32, 0x08810513#32, 0x01813583#32, 0x00080613#32]⟩
def domain : Dom := [(0x10e31c, 212)]
def cuts : List (Word × Nat) := [(0x10e3f0, 1), (0x10e418, 1), (0x10e518, 1)]
def entry : Word := 0x10e31c
def fuel : Nat := 256
def tree : Gen.Replay :=
  (.next 0x10e31c 0x0047a783 (.next 0x10e320 0x02e13823 (.next 0x10e324 0x02c13423 (.next 0x10e328 0x02b13023 (.next 0x10e32c 0x08f13023 (.fork 0x10e330 0x1ef05463 (.stop (some 0x10e518)) (.next 0x10e334 0x04013c23 (.next 0x10e338 0x000015b7 (.next 0x10e33c 0x9005859b (.next 0x10e340 0x00b105b3 (.next 0x10e344 0x0005b583 (.next 0x10e348 0x00001637 (.next 0x10e34c 0x8f06061b (.next 0x10e350 0x00c10633 (.next 0x10e354 0x00063c03 (.next 0x10e358 0x01c52c83 (.next 0x10e35c 0x0106e703 (.next 0x10e360 0x00c6a603 (.next 0x10e364 0x0086a683 (.next 0x10e368 0x02852d83 (.next 0x10e36c 0x02c52483 (.next 0x10e370 0x00070d1b (.next 0x10e374 0x02d6063b (.next 0x10e378 0x41f7551b (.next 0x10e37c 0x01d5551b (.next 0x10e380 0x00e13c23 (.next 0x10e384 0x00a7053b (.next 0x10e388 0x4035551b (.next 0x10e38c 0x06a13823 (.next 0x10e390 0x00100513 (.next 0x10e394 0x04c13023 (.next 0x10e398 0x0aa67533 (.next 0x10e39c 0x00a13823 (.next 0x10e3a0 0x001d1513 (.next 0x10e3a4 0x02a13c23 (.next 0x10e3a8 0x00158513 (.next 0x10e3ac 0x04a13823 (.next 0x10e3b0 0x0300006f (.fork 0x10e3e0 0x03a05c63 (.stop (some 0x10e418)) (.next 0x10e3e4 0x08810513 (.next 0x10e3e8 0x01813583 (.next 0x10e3ec 0x00080613 (.stop (some 0x10e3f0))))))))))))))))))))))))))))))))))))))))))))
def seed : Path := factsPath []
def outcomes := (replaySegment code domain cuts fuel entry seed tree).getD []
theorem accepted : (replaySegment code domain cuts fuel entry seed tree).isSome = true := by decide +kernel
theorem checked : replaySegment code domain cuts fuel entry seed tree = some outcomes := Gen.replayOut_eq_some accepted

end RBody

namespace PersonReplayChecks
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen
open NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf

/-- The finite image check compares fetched raw words, even at unvisited holes. -/
def fetchedWith (get : Word → Option (NoCompiler.ISA.RV64.Mixed.Width × BitVec 32)) (c : Code) : Bool :=
  (List.range c.words.size).all fun i =>
    get (c.base + BitVec.ofNat 64 (4 * i)) == (c.words[i]?).map (fun w => (.ordinary, w))

def fetched (img : NoCompiler.ISA.RV64.Mixed.Image) (c : Code) : Bool := fetchedWith img.fetch c

/-- A fetched, decoded word is covered by the existing final-image binding. -/
private theorem bound_word {img : NoCompiler.ISA.RV64.Mixed.Image} {big : Code} {pc : Word}
    {word : BitVec 32} (bound : bindB img big = true)
    (read : big.fetch pc = some word) (decoded : (decode word).isSome = true) :
    img.fetch pc = some (.ordinary, word) := by
  unfold Code.fetch at read
  dsimp only at read
  split at read
  next align =>
    let k := (pc - big.base).toNat / 4
    have kw : big.words[k]? = some word := read
    have hk : k < big.words.size := by
      rcases Nat.lt_or_ge k big.words.size with inside | outside
      · exact inside
      · rw [Array.getElem?_eq_none outside] at kw; cases kw
    have atK : pc = big.base + BitVec.ofNat 64 (4 * k) := by
      dsimp only [k]
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero align), BitVec.ofNat_toNat]
      bv_omega
    have h := List.all_eq_true.mp bound k (List.mem_range.mpr hk)
    rw [kw] at h
    have named : (img.fetch (big.base + BitVec.ofNat 64 (4 * k)) == some (.ordinary, word)) = true := by
      cases hd : decode word with
      | none => simp [hd] at decoded
      | some instruction =>
        simp only [hd, Option.isNone_some, Bool.false_or, Bool.and_eq_true] at h
        exact h.1.1
    rw [atK]
    exact beq_iff_eq.mp named
  next => cases read

def sliceMatches (big small : Code) : Bool :=
  (List.range small.words.size).all fun i =>
    match small.words[i]? with
    | none => false
    | some word =>
      (big.fetch (small.base + BitVec.ofNat 64 (4 * i)) == some word) && (decode word).isSome

private theorem right_slice (c : Code)
    (same : sliceMatches Person.ConvGuard.codeI c = true) :
    fetched Person.ConvHot.imgR c = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.all_eq_true.mp same i hi
  change (match c.words[i]? with
    | none => false
    | some word =>
      (Person.ConvGuard.codeI.fetch (c.base + BitVec.ofNat 64 (4 * i)) == some word) &&
        (decode word).isSome) = true at h
  change (Person.ConvHot.imgR.fetch (c.base + BitVec.ofNat 64 (4 * i)) ==
    (c.words[i]?).map (fun w => (.ordinary, w))) = true
  cases hw : c.words[i]? with
  | none => simp [hw] at h
  | some word =>
    rw [hw] at h
    obtain ⟨fetch, decode⟩ := Bool.and_eq_true_iff.mp h
    exact beq_iff_eq.mpr (bound_word Person.ConvHot.bindI (beq_iff_eq.mp fetch) decode)

theorem left_fetched : fetched Person.Program.Original.imgL LPrelude.code = true := by
  rw [fetched, fetchedWith, Person.Program.Original.fetchL]
  decide +kernel

theorem jump_fetched : fetched Person.ConvHot.imgR RJump.code = true := by
  rw [fetched, fetchedWith, Person.ConvHot.fetchR]
  decide +kernel

theorem patch_fetched : fetched Person.ConvHot.imgR RPatch.code = true := by
  exact right_slice _ (by decide +kernel)

theorem repack_fetched : fetched Person.ConvHot.imgR RRepackStep.code = true := by
  exact right_slice _ (by decide +kernel)

theorem post_fetched : fetched Person.ConvHot.imgR RPostMapGuarded.code = true := by
  exact right_slice _ (by decide +kernel)

theorem setup_fetched : fetched Person.ConvHot.imgR RSetup.code = true :=
  right_slice _ (by decide +kernel)

theorem split_body_fetched : fetched Person.ConvHot.imgR RBody.code = true :=
  right_slice _ (by decide +kernel)

#print axioms jump_fetched
#print axioms setup_fetched
#print axioms split_body_fetched
#print axioms NoCompiler.Rel.Gen.replay_sound
#print axioms left_fetched
#print axioms patch_fetched
#print axioms repack_fetched
#print axioms post_fetched
#print axioms RPostMapGuarded.checked
end PersonReplayChecks

end Person.Fast
