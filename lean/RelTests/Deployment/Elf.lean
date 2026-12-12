import Lean

open Lean Elab Term

/-- The nearest enclosing directory of `d` that holds `deployment-fixtures` (lean/RelTests/), so a
fixture user may sit at any depth under RelTests/. -/
def deploymentFixtures (d : System.FilePath) : Nat → IO System.FilePath
  | 0 => throw <| IO.userError "deployment-fixtures not found"
  | n + 1 => do
    if ← (d / "deployment-fixtures").isDir then return d / "deployment-fixtures"
    match d.parent with
    | some p => deploymentFixtures p n
    | none => throw <| IO.userError "deployment-fixtures not found"

-- Read the linked fixture during elaboration. The proof kernel subsequently
-- checks its embedded raw bytes and does not trust the filesystem reader.
elab "deployment_elf " file:str : term => do
  let start := (System.FilePath.mk (← getFileName)).parent.getD "."
  let fixtures ← deploymentFixtures start 8
  let bytes ← IO.FS.readBinFile (fixtures / file.getString)
  let literals : Array (TSyntax `term) := bytes.data.map fun b =>
    ⟨Syntax.mkNumLit (toString b.toNat)⟩
  elabTerm (← `(ByteArray.mk #[$[$literals],*])) none
