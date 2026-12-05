import RelTests.WalkElfToy.Conn0
/-! Negative tests for the ELF binding: each image's changed segment fails `codeCheck` against the
other executable, so neither `orig_image` nor `cand_image` can be proved for the wrong ELF. -/
namespace RelTests.WalkElfToy.Neg
open NoCompiler NoCompiler.Deployment

/-- The original `f` is not what the candidate ELF loads. -/
example : codeCheck RelTests.WalkElfToy.cand RelTests.WalkElfToy.seg1.code = false := by decide +kernel
/-- The candidate `f′` is not what the original ELF loads. -/
example : codeCheck RelTests.WalkElfToy.orig RelTests.WalkZoneToy.Cand.seg'.code = false := by decide +kernel
/-- The unchanged segment is in both. -/
example : codeCheck RelTests.WalkElfToy.cand RelTests.WalkElfToy.seg0.code = true := by decide +kernel
/-- A segment moved by one word is not. -/
example : codeCheck RelTests.WalkElfToy.orig
    { RelTests.WalkElfToy.seg0 with base := 0x11108#64 }.code = false := by decide +kernel

end RelTests.WalkElfToy.Neg
