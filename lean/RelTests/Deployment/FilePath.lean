import NoCompiler.Deployment.L2

/-! `repo:` paths resolve from the repository root, bare relative ones from the Lean file. -/
open NoCompiler.Deployment.Image

example : (elf_file "repo:examples/deployment/rv64-add3_l.elf").size =
    (elf_file "../../../examples/deployment/rv64-add3_l.elf").size := rfl
