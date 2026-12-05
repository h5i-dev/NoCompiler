import RelTests.DeploymentFixtures
/-!
The two executables of the Linux-entry walk toy (`deployment-fixtures/build-walk.sh`, `-DSTART`):
as `walk-toy-*.elf`, plus `_start` at 0x1113c (`mv a0, sp; li ra, 0; j main`), the ELF entry.
-/
namespace RelTests.WalkStartToy
open NoCompiler NoCompiler.Deployment

def origBytes : ByteArray := deployment_elf "walk-start-orig.elf"
def candBytes : ByteArray := deployment_elf "walk-start-cand.elf"
def orig : Elf := (parseElf 243 origBytes).getD ⟨ByteArray.empty, linux4K, 0, 0, 0, 0, []⟩
def cand : Elf := (parseElf 243 candBytes).getD ⟨ByteArray.empty, linux4K, 0, 0, 0, 0, []⟩

theorem orig_parses : (parseElf 243 origBytes).isSome = true := by decide +kernel
theorem cand_parses : (parseElf 243 candBytes).isSome = true := by decide +kernel

end RelTests.WalkStartToy
