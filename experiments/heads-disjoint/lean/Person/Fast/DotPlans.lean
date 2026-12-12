import Person.Conv.FastPath.Prelude.ReplayEndpoints

/-! Replay schedules exported from the final candidate ELF. -/

namespace DotEntry
open NoCompiler NoCompiler.Rel

def code : Code := ⟨0x10e558, #[0x00000693#32]⟩
def domain : Dom := [(0x10e558, 4)]
def cuts : List (Word × Nat) := [(0x10e55c, 1)]
def entry : Word := 0x10e558
def fuel : Nat := 1
def tree : Gen.Replay :=
  (.next 0x10e558 0x00000693 (.stop (some 0x10e55c)))
def seed : Path := factsPath []
end DotEntry

namespace DotChunk
open NoCompiler NoCompiler.Rel

def code : Code := ⟨0x10e55c, #[0x00050703#32, 0x0005b783#32, 0x08070713#32, 0x02e787b3#32, 0x00f686b3#32, 0x00150703#32, 0x0085b783#32, 0x08070713#32, 0x02e787b3#32, 0x00f686b3#32, 0x00250703#32, 0x0105b783#32, 0x08070713#32, 0x02e787b3#32, 0x00f686b3#32, 0x00350703#32, 0x0185b783#32, 0x08070713#32, 0x02e787b3#32, 0x00f686b3#32, 0x00450703#32, 0x0205b783#32, 0x08070713#32, 0x02e787b3#32, 0x00f686b3#32, 0x00550703#32, 0x0285b783#32, 0x08070713#32, 0x02e787b3#32, 0x00f686b3#32, 0x00650703#32, 0x0305b783#32, 0x08070713#32, 0x02e787b3#32, 0x00f686b3#32, 0x00750703#32, 0x0385b783#32, 0x08070713#32, 0x02e787b3#32, 0x00f686b3#32, 0x00850513#32, 0x04058593#32, 0xfff60613#32, 0xf4061ae3#32]⟩
def domain : Dom := [(0x10e55c, 176)]
def cuts : List (Word × Nat) := [(0x10e55c, 1), (0x10e60c, 1)]
def entry : Word := 0x10e55c
def fuel : Nat := 44
def tree : Gen.Replay :=
  (.next 0x10e55c 0x00050703 (.next 0x10e560 0x0005b783 (.next 0x10e564 0x08070713 (.next 0x10e568 0x02e787b3 (.next 0x10e56c 0x00f686b3 (.next 0x10e570 0x00150703 (.next 0x10e574 0x0085b783 (.next 0x10e578 0x08070713 (.next 0x10e57c 0x02e787b3 (.next 0x10e580 0x00f686b3 (.next 0x10e584 0x00250703 (.next 0x10e588 0x0105b783 (.next 0x10e58c 0x08070713 (.next 0x10e590 0x02e787b3 (.next 0x10e594 0x00f686b3 (.next 0x10e598 0x00350703 (.next 0x10e59c 0x0185b783 (.next 0x10e5a0 0x08070713 (.next 0x10e5a4 0x02e787b3 (.next 0x10e5a8 0x00f686b3 (.next 0x10e5ac 0x00450703 (.next 0x10e5b0 0x0205b783 (.next 0x10e5b4 0x08070713 (.next 0x10e5b8 0x02e787b3 (.next 0x10e5bc 0x00f686b3 (.next 0x10e5c0 0x00550703 (.next 0x10e5c4 0x0285b783 (.next 0x10e5c8 0x08070713 (.next 0x10e5cc 0x02e787b3 (.next 0x10e5d0 0x00f686b3 (.next 0x10e5d4 0x00650703 (.next 0x10e5d8 0x0305b783 (.next 0x10e5dc 0x08070713 (.next 0x10e5e0 0x02e787b3 (.next 0x10e5e4 0x00f686b3 (.next 0x10e5e8 0x00750703 (.next 0x10e5ec 0x0385b783 (.next 0x10e5f0 0x08070713 (.next 0x10e5f4 0x02e787b3 (.next 0x10e5f8 0x00f686b3 (.next 0x10e5fc 0x00850513 (.next 0x10e600 0x04058593 (.next 0x10e604 0xfff60613 (.fork 0x10e608 0xf4061ae3 (.stop (some 0x10e55c)) (.stop (some 0x10e60c))))))))))))))))))))))))))))))))))))))))))))))
def seed : Path := factsPath []
end DotChunk

namespace DotReturn
open NoCompiler NoCompiler.Rel

def code : Code := ⟨0x10e60c, #[0x00068513#32, 0x00008067#32]⟩
def domain : Dom := [(0x10e60c, 8)]
def cuts : List (Word × Nat) := []
def entry : Word := 0x10e60c
def fuel : Nat := 2
def tree : Gen.Replay :=
  (.next 0x10e60c 0x00068513 (.next 0x10e610 0x00008067 (.stop none)))
def seed : Path := factsPath []
end DotReturn

namespace DotCall
open NoCompiler NoCompiler.Rel

def code : Code := ⟨0x10e4a4, #[0x08810593#32, 0x000a8513#32, 0x07013603#32, 0x00000097#32, 0x0a8080e7#32]⟩
def cuts : List (Word × Nat) := [(0x10e558, 1)]
def entry : Word := 0x10e4a4
def fuel : Nat := 5
def tree : Gen.Replay :=
  .next 0x10e4a4 0x08810593 (.next 0x10e4a8 0x000a8513 (.next 0x10e4ac 0x07013603
    (.next 0x10e4b0 0x00000097 (.next 0x10e4b4 0x0a8080e7 (.stop (some 0x10e558))))))
end DotCall
