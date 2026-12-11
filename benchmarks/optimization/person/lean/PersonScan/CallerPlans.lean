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

namespace QuantizedSetup
def code : Code := ⟨0x8dd8c, #[0xfe010113#32, 0x00113c23#32, 0x00813823#32, 0x00913423#32, 0x01213023#32, 0x00060413#32, 0x01062603#32, 0x00050493#32, 0x40c0053b#32, 0x00a4aa23#32, 0x01442503#32, 0x40a0053b#32, 0x00a4ac23#32, 0x01842503#32, 0x00a4ae23#32, 0x01c42503#32, 0x02a4a023#32, 0x02042503#32, 0x00058913#32, 0x40a0053b#32, 0x02a4a223#32, 0x0005a503#32, 0x00003097#32, 0xc30080e7#32]⟩
def domain : Dom := [(0x8dd8c, 96)]
def cuts : List (Word × Nat) := [(0x90a14, 1)]
def entry : Word := 0x8dd8c
def fuel : Nat := 24
def tree : Gen.Replay :=
  (.next 0x8dd8c 0xfe010113 (.next 0x8dd90 0x00113c23 (.next 0x8dd94 0x00813823 (.next 0x8dd98 0x00913423 (.next 0x8dd9c 0x01213023 (.next 0x8dda0 0x00060413 (.next 0x8dda4 0x01062603 (.next 0x8dda8 0x00050493 (.next 0x8ddac 0x40c0053b (.next 0x8ddb0 0x00a4aa23 (.next 0x8ddb4 0x01442503 (.next 0x8ddb8 0x40a0053b (.next 0x8ddbc 0x00a4ac23 (.next 0x8ddc0 0x01842503 (.next 0x8ddc4 0x00a4ae23 (.next 0x8ddc8 0x01c42503 (.next 0x8ddcc 0x02a4a023 (.next 0x8ddd0 0x02042503 (.next 0x8ddd4 0x00058913 (.next 0x8ddd8 0x40a0053b (.next 0x8dddc 0x02a4a223 (.next 0x8dde0 0x0005a503 (.next 0x8dde4 0x00003097 (.next 0x8dde8 0xc30080e7 (.stop (some 0x90a14))))))))))))))))))))))))))
end QuantizedSetup

namespace RuntimePadding
def code : Code := ⟨0x90a14, #[0x00100593#32, 0x00b50863#32, 0xffe50513#32, 0x00153513#32, 0x00151593#32, 0x00058513#32, 0x00008067#32]⟩
def domain : Dom := [(0x90a14, 28)]
def cuts : List (Word × Nat) := []
def entry : Word := 0x90a14
def fuel : Nat := 8
def tree : Gen.Replay :=
  (.next 0x90a14 0x00100593 (.fork 0x90a18 0x00b50863 (.next 0x90a28 0x00058513 (.next 0x90a2c 0x00008067 (.stop none))) (.next 0x90a1c 0xffe50513 (.next 0x90a20 0x00153513 (.next 0x90a24 0x00151593 (.next 0x90a28 0x00058513 (.next 0x90a2c 0x00008067 (.stop none))))))))
end RuntimePadding

namespace QuantizedRestore
def code : Code := ⟨0x8ddec, #[0x00a48023#32, 0x00441503#32, 0x00a49223#32, 0x00041503#32, 0x00a49123#32, 0x00891503#32, 0x00a49623#32, 0x00491503#32, 0x00a49523#32, 0x01491503#32, 0x00a49823#32, 0x01091503#32, 0x00a49723#32, 0x03842503#32, 0x02a4a423#32, 0x03c42503#32, 0x02a4a623#32, 0x01813083#32, 0x01013403#32, 0x00813483#32, 0x00013903#32, 0x02010113#32]⟩
def domain : Dom := [(0x8ddec, 88)]
def cuts : List (Word × Nat) := [(0x8de44, 1)]
def entry : Word := 0x8ddec
def fuel : Nat := 22
def tree : Gen.Replay :=
  (.next 0x8ddec 0x00a48023 (.next 0x8ddf0 0x00441503 (.next 0x8ddf4 0x00a49223 (.next 0x8ddf8 0x00041503 (.next 0x8ddfc 0x00a49123 (.next 0x8de00 0x00891503 (.next 0x8de04 0x00a49623 (.next 0x8de08 0x00491503 (.next 0x8de0c 0x00a49523 (.next 0x8de10 0x01491503 (.next 0x8de14 0x00a49823 (.next 0x8de18 0x01091503 (.next 0x8de1c 0x00a49723 (.next 0x8de20 0x03842503 (.next 0x8de24 0x02a4a423 (.next 0x8de28 0x03c42503 (.next 0x8de2c 0x02a4a623 (.next 0x8de30 0x01813083 (.next 0x8de34 0x01013403 (.next 0x8de38 0x00813483 (.next 0x8de3c 0x00013903 (.next 0x8de40 0x02010113 (.stop (some 0x8de44))))))))))))))))))))))))
end QuantizedRestore

namespace ShapeEnter
def code : Code := ⟨0x909c8, #[0xff010113#32, 0x00113423#32, 0x02058a63#32, 0x0085b583#32, 0x02058663#32, 0x0005a603#32, 0x00458593#32, 0x00c52023#32, 0x00450513#32, 0x00261613#32, 0x00039097#32, 0x038080e7#32, 0x00813083#32, 0x01010113#32, 0x00008067#32, 0x00052023#32, 0x00813083#32, 0x01010113#32, 0x00008067#32]⟩
def domain : Dom := [(0x909c8, 44), (0x90a04, 12)]
def cuts : List (Word × Nat) := [(0x909f4, 1), (0x90a10, 1)]
def entry : Word := 0x909c8
def fuel : Nat := 13
def tree : Gen.Replay :=
  (.next 0x909c8 0xff010113 (.next 0x909cc 0x00113423 (.fork 0x909d0 0x02058a63 (.next 0x90a04 0x00052023 (.next 0x90a08 0x00813083 (.next 0x90a0c 0x01010113 (.stop (some 0x90a10))))) (.next 0x909d4 0x0085b583 (.fork 0x909d8 0x02058663 (.next 0x90a04 0x00052023 (.next 0x90a08 0x00813083 (.next 0x90a0c 0x01010113 (.stop (some 0x90a10))))) (.next 0x909dc 0x0005a603 (.next 0x909e0 0x00458593 (.next 0x909e4 0x00c52023 (.next 0x909e8 0x00450513 (.next 0x909ec 0x00261613 (.next 0x909f0 0x00039097 (.stop (some 0x909f4)))))))))))))
end ShapeEnter

namespace ShapeRestore
def code : Code := ⟨0x909f8, #[0x00813083#32, 0x01010113#32]⟩
def domain : Dom := [(0x909f8, 8)]
def cuts : List (Word × Nat) := [(0x90a00, 1)]
def entry : Word := 0x909f8
def fuel : Nat := 2
def tree : Gen.Replay :=
  (.next 0x909f8 0x00813083 (.next 0x909fc 0x01010113 (.stop (some 0x90a00))))
end ShapeRestore

/-- Straight-line argument setup immediately before ConvEval invokes either
shape lookup or quantized parameters. Source bytes are rechecked by Lean. -/
structure HelperCall where
  code : Code
  target : Word
  outputOffset : Nat

def helperCalls : List HelperCall :=
  [
    ⟨⟨0x8b9e0, #[0x0a010513#32, 0x00098593#32, 0x00005097#32, 0xfe0080e7#32]⟩, 0x909c8, 160⟩,
    ⟨⟨0x8b9f4, #[0x08010513#32, 0x00090593#32, 0x00005097#32, 0xfcc080e7#32]⟩, 0x909c8, 128⟩,
    ⟨⟨0x8ba08, #[0x06010513#32, 0x00048593#32, 0x00005097#32, 0xfb8080e7#32]⟩, 0x909c8, 96⟩,
    ⟨⟨0x8ba20, #[0x04010513#32, 0x00040593#32, 0x00005097#32, 0xfa0080e7#32]⟩, 0x909c8, 64⟩,
    ⟨⟨0x8ba9c, #[0x0c010513#32, 0x00090593#32, 0x00005097#32, 0xf24080e7#32]⟩, 0x909c8, 192⟩,
    ⟨⟨0x8bb3c, #[0x0c010513#32, 0x000a8593#32, 0x000a0613#32, 0x00002097#32, 0x244080e7#32]⟩, 0x8dd8c, 192⟩,
    ⟨⟨0x8bb58, #[0x0a010513#32, 0x00098593#32, 0x00005097#32, 0xe68080e7#32]⟩, 0x909c8, 160⟩,
    ⟨⟨0x8bb6c, #[0x08010513#32, 0x00090593#32, 0x00005097#32, 0xe54080e7#32]⟩, 0x909c8, 128⟩,
    ⟨⟨0x8bb80, #[0x06010513#32, 0x00048593#32, 0x00005097#32, 0xe40080e7#32]⟩, 0x909c8, 96⟩,
    ⟨⟨0x8bb98, #[0x04010513#32, 0x04010b13#32, 0x00040593#32, 0x00005097#32, 0xe24080e7#32]⟩, 0x909c8, 64⟩,
    ⟨⟨0x8bbe8, #[0x0c010513#32, 0x000a8593#32, 0x000a0613#32, 0x00002097#32, 0x198080e7#32]⟩, 0x8dd8c, 192⟩,
    ⟨⟨0x8bc04, #[0x0a010513#32, 0x00098593#32, 0x00005097#32, 0xdbc080e7#32]⟩, 0x909c8, 160⟩,
    ⟨⟨0x8bc18, #[0x08010513#32, 0x00090593#32, 0x00005097#32, 0xda8080e7#32]⟩, 0x909c8, 128⟩,
    ⟨⟨0x8bc2c, #[0x06010513#32, 0x00048593#32, 0x00005097#32, 0xd94080e7#32]⟩, 0x909c8, 96⟩,
    ⟨⟨0x8bc44, #[0x04010513#32, 0x04010b13#32, 0x00040593#32, 0x00005097#32, 0xd78080e7#32]⟩, 0x909c8, 64⟩,
    ⟨⟨0x8bc94, #[0x0c010513#32, 0x000a8593#32, 0x000a0613#32, 0x00002097#32, 0x0ec080e7#32]⟩, 0x8dd8c, 192⟩,
    ⟨⟨0x8bcb0, #[0x0a010513#32, 0x00098593#32, 0x00005097#32, 0xd10080e7#32]⟩, 0x909c8, 160⟩,
    ⟨⟨0x8bcc4, #[0x08010513#32, 0x00090593#32, 0x00005097#32, 0xcfc080e7#32]⟩, 0x909c8, 128⟩,
    ⟨⟨0x8bcd8, #[0x06010513#32, 0x00048593#32, 0x00005097#32, 0xce8080e7#32]⟩, 0x909c8, 96⟩,
    ⟨⟨0x8bcf0, #[0x04010513#32, 0x04010b13#32, 0x00040593#32, 0x00005097#32, 0xccc080e7#32]⟩, 0x909c8, 64⟩,
    ⟨⟨0x8bd74, #[0x0c010513#32, 0x000a8593#32, 0x000a0613#32, 0x00002097#32, 0x00c080e7#32]⟩, 0x8dd8c, 192⟩,
    ⟨⟨0x8bd90, #[0x0a010513#32, 0x00098593#32, 0x00005097#32, 0xc30080e7#32]⟩, 0x909c8, 160⟩,
    ⟨⟨0x8bda4, #[0x08010513#32, 0x00090593#32, 0x00005097#32, 0xc1c080e7#32]⟩, 0x909c8, 128⟩,
    ⟨⟨0x8bdb4, #[0x06010513#32, 0x00048593#32, 0x00005097#32, 0xc0c080e7#32]⟩, 0x909c8, 96⟩,
    ⟨⟨0x8bdcc, #[0x04010513#32, 0x04010913#32, 0x00040593#32, 0x00005097#32, 0xbf0080e7#32]⟩, 0x909c8, 64⟩
  ]

def HelperCall.domain (call : HelperCall) : Dom := [(call.code.base, 4 * call.code.words.size)]

def HelperCall.cuts (call : HelperCall) : List (Word × Nat) := [(call.target, 1)]

def HelperCall.tree (call : HelperCall) : Gen.Replay :=
  (List.range call.code.words.size).foldr (fun idx rest =>
    .next (call.code.base + BitVec.ofNat 64 (4 * idx)) (call.code.words[idx]!.setWidth 64) rest)
      (.stop (some call.target))

namespace ContextCtor
def code : Code := ⟨0x895f8, #[0x02053423#32, 0x02053023#32, 0x00053c23#32, 0x00053823#32, 0x00053423#32, 0x00061737#32, 0xd7870713#32, 0x00e53023#32, 0x02b53823#32, 0x02d53c23#32, 0x04c53023#32, 0x04052423#32, 0x04053823#32, 0x04053c23#32, 0x06053023#32, 0x00008067#32]⟩
def domain : Dom := [(0x895f8, 64)]
def cuts : List (Word × Nat) := []
def entry : Word := 0x895f8
def fuel : Nat := 16
def tree : Gen.Replay :=
  (.next 0x895f8 0x02053423 (.next 0x895fc 0x02053023 (.next 0x89600 0x00053c23 (.next 0x89604 0x00053823 (.next 0x89608 0x00053423 (.next 0x8960c 0x00061737 (.next 0x89610 0xd7870713 (.next 0x89614 0x00e53023 (.next 0x89618 0x02b53823 (.next 0x8961c 0x02d53c23 (.next 0x89620 0x04c53023 (.next 0x89624 0x04052423 (.next 0x89628 0x04053823 (.next 0x8962c 0x04053c23 (.next 0x89630 0x06053023 (.next 0x89634 0x00008067 (.stop none)))))))))))))))))
end ContextCtor

namespace ContextInit
def code : Code := ⟨0x895f0, #[0x00a5b023#32, 0x00008067#32]⟩
def domain : Dom := [(0x895f0, 8)]
def cuts : List (Word × Nat) := []
def entry : Word := 0x895f0
def fuel : Nat := 2
def tree : Gen.Replay :=
  (.next 0x895f0 0x00a5b023 (.next 0x895f4 0x00008067 (.stop none)))
end ContextInit

structure ContextStub where
  entry : Word
  offset : Word
  lookupWord : BitVec 32

def contextStubs : List ContextStub :=
  [⟨0x88070, 32, 0x02063303⟩, ⟨0x88080, 72, 0x04863303⟩]

def ContextStub.code (stub : ContextStub) : Code :=
  ⟨stub.entry, #[0x00053503, 0x00053603, stub.lookupWord]⟩

def ContextStub.domain (stub : ContextStub) : Dom := [(stub.entry, 12)]

def ContextStub.cuts (stub : ContextStub) : List (Word × Nat) := [(stub.entry + 12, 1)]

def ContextStub.tree (stub : ContextStub) : Gen.Replay :=
  .next stub.entry 0x00053503 (.next (stub.entry + 4) 0x00053603
    (.next (stub.entry + 8) (stub.lookupWord.setWidth 64) (.stop (some (stub.entry + 12)))))

end PersonScan.CallerPlans
