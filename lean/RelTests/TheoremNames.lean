import NoCompiler.Rel.Replacement.Composition.L3
import NoCompiler.Deployment.RV64.InPlace
import NoCompiler.Deployment.LinuxReplacementA64

/-! The descriptive theorem names are the L-level results, with the same statements. -/
open NoCompiler

example : type_of% @NoCompiler.Rel.Replacement.Safe.contextualReplacement =
    type_of% @NoCompiler.Rel.Replacement.Safe.replaces_of_relSim := rfl
example : type_of% @NoCompiler.Rel.Replacement.Safe.contextualReplacement_of_ctx =
    type_of% @NoCompiler.Rel.Replacement.Safe.replaces_of_ctx := rfl
example : type_of% @NoCompiler.Deployment.RV64.wholeProgramRefinement =
    type_of% @NoCompiler.Deployment.RV64.refineMR := rfl
example : type_of% @NoCompiler.Deployment.RV64.wholeProgramRefinement_noFp =
    type_of% @NoCompiler.Deployment.RV64.refineM := rfl
example : type_of% @Deployment.LinuxA64.ReplacementCertificate.processRefinement =
    type_of% @Deployment.LinuxA64.ReplacementCertificate.sound := rfl
