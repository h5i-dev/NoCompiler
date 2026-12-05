import RelTests.DeploymentFixtures
/-!
The two linked executables of the ELF walk toy (`deployment-fixtures/build-walk.sh`): `main` at
0x11104 calls `f` (0x11120, 28 bytes) twice and exits; the candidate replaces `f` by `f′` (stack
slot and scratch register changed), nothing else. Same layout: one `R E` `PT_LOAD` at 0x11000.
-/
namespace RelTests.WalkElfToy
open NoCompiler NoCompiler.Deployment

def origBytes : ByteArray := deployment_elf "walk-toy-orig.elf"
def candBytes : ByteArray := deployment_elf "walk-toy-cand.elf"
def orig : Elf := (parseElf 243 origBytes).getD ⟨ByteArray.empty, linux4K, 0, 0, 0, 0, []⟩
def cand : Elf := (parseElf 243 candBytes).getD ⟨ByteArray.empty, linux4K, 0, 0, 0, 0, []⟩

theorem orig_parses : (parseElf 243 origBytes).isSome = true := by decide +kernel
theorem cand_parses : (parseElf 243 candBytes).isSome = true := by decide +kernel

end RelTests.WalkElfToy
