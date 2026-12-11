import Person.Fast.ReplayEndpoints

/-! Schedules exported by Rust from the final linked Person ELF. -/

namespace PersonScan.CallerPlans
open NoCompiler NoCompiler.Rel

namespace ConvSave
def code : Code := ⟨0x8b8f4, #[0xec010113#32, 0x12113c23#32, 0x12813823#32]⟩
def domain : Dom := [(0x8b8f4, 12)]
def cuts : List (Word × Nat) := [(0x8b900, 1)]
def entry : Word := 0x8b8f4
def fuel : Nat := 3
def tree : Gen.Replay :=
  (.next 0x8b8f4 0xec010113 (.next 0x8b8f8 0x12113c23 (.next 0x8b8fc 0x12813823 (.stop (some 0x8b900)))))
end ConvSave

namespace ConvRestore
def code : Code := ⟨0x8be18, #[0x00000b13#32, 0x000b0513#32, 0x13813083#32, 0x13013403#32, 0x12813483#32, 0x12013903#32, 0x11813983#32, 0x11013a03#32, 0x10813a83#32, 0x10013b03#32, 0x0f813b83#32, 0x14010113#32]⟩
def domain : Dom := [(0x8be18, 48)]
def cuts : List (Word × Nat) := [(0x8be48, 1)]
def entry : Word := 0x8be18
def fuel : Nat := 12
def tree : Gen.Replay :=
  (.next 0x8be18 0x00000b13 (.next 0x8be1c 0x000b0513 (.next 0x8be20 0x13813083 (.next 0x8be24 0x13013403 (.next 0x8be28 0x12813483 (.next 0x8be2c 0x12013903 (.next 0x8be30 0x11813983 (.next 0x8be34 0x11013a03 (.next 0x8be38 0x10813a83 (.next 0x8be3c 0x10013b03 (.next 0x8be40 0x0f813b83 (.next 0x8be44 0x14010113 (.stop (some 0x8be48))))))))))))))
end ConvRestore

namespace SelectRegistration
def code : Code := ⟨0x89ee8, #[0x038a3d03#32]⟩
def domain : Dom := [(0x89ee8, 4)]
def cuts : List (Word × Nat) := [(0x89eec, 1)]
def entry : Word := 0x89ee8
def fuel : Nat := 1
def tree : Gen.Replay :=
  (.next 0x89ee8 0x038a3d03 (.stop (some 0x89eec)))
end SelectRegistration

namespace DispatcherCallback
def code : Code := ⟨0x89f34, #[0x018d3603#32, 0x00843503#32, 0x000a0593#32]⟩
def domain : Dom := [(0x89f34, 12)]
def cuts : List (Word × Nat) := [(0x89f40, 1)]
def entry : Word := 0x89f34
def fuel : Nat := 3
def tree : Gen.Replay :=
  (.next 0x89f34 0x018d3603 (.next 0x89f38 0x00843503 (.next 0x89f3c 0x000a0593 (.stop (some 0x89f40)))))
end DispatcherCallback

namespace RegisterConv
def code : Code := ⟨0x8b8d0, #[0x0008c6b7#32, 0x8f468693#32, 0x00000713#32, 0x00000793#32, 0x00005097#32, 0x07c080e7#32]⟩
def domain : Dom := [(0x8b8d0, 24)]
def cuts : List (Word × Nat) := [(0x9095c, 1)]
def entry : Word := 0x8b8d0
def fuel : Nat := 6
def tree : Gen.Replay :=
  (.next 0x8b8d0 0x0008c6b7 (.next 0x8b8d4 0x8f468693 (.next 0x8b8d8 0x00000713 (.next 0x8b8dc 0x00000793 (.next 0x8b8e0 0x00005097 (.next 0x8b8e4 0x07c080e7 (.stop (some 0x9095c))))))))
end RegisterConv

namespace StoreCallback
def code : Code := ⟨0x9095c, #[0x00b53023#32, 0x00e53423#32, 0x00c53823#32, 0x00d53c23#32, 0x02f53023#32, 0x02052423#32, 0x02053823#32, 0x00008067#32]⟩
def domain : Dom := [(0x9095c, 32)]
def cuts : List (Word × Nat) := []
def entry : Word := 0x9095c
def fuel : Nat := 8
def tree : Gen.Replay :=
  (.next 0x9095c 0x00b53023 (.next 0x90960 0x00e53423 (.next 0x90964 0x00c53823 (.next 0x90968 0x00d53c23 (.next 0x9096c 0x02f53023 (.next 0x90970 0x02052423 (.next 0x90974 0x02053823 (.next 0x90978 0x00008067 (.stop none)))))))))
end StoreCallback

namespace ConvCallSetup
def code : Code := ⟨0x8bde0, #[0x00043503#32, 0x00a13823#32, 0x01213423#32, 0x0c010513#32, 0x0a010693#32, 0x08010793#32, 0x06010893#32, 0x00913023#32, 0x000a8593#32, 0x000a0613#32, 0x00098713#32, 0x000b0813#32, 0x00001097#32, 0x5d8080e7#32]⟩
def domain : Dom := [(0x8bde0, 56)]
def cuts : List (Word × Nat) := [(0x8d3e8, 1)]
def entry : Word := 0x8bde0
def fuel : Nat := 14
def tree : Gen.Replay :=
  (.next 0x8bde0 0x00043503 (.next 0x8bde4 0x00a13823 (.next 0x8bde8 0x01213423 (.next 0x8bdec 0x0c010513 (.next 0x8bdf0 0x0a010693 (.next 0x8bdf4 0x08010793 (.next 0x8bdf8 0x06010893 (.next 0x8bdfc 0x00913023 (.next 0x8be00 0x000a8593 (.next 0x8be04 0x000a0613 (.next 0x8be08 0x00098713 (.next 0x8be0c 0x000b0813 (.next 0x8be10 0x00001097 (.next 0x8be14 0x5d8080e7 (.stop (some 0x8d3e8))))))))))))))))
end ConvCallSetup

end PersonScan.CallerPlans
