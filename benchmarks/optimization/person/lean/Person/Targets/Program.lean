import Person.Program.Equiv
import Person.Program.Replacement.FastPath
import Person.Program.Linux.Final
import Person.Program.Startup.TLSBoot.Refutes

/-! # Target `Program`: the whole ELF (`lake build Person.Targets.Program`)

The one-shot conv + requant image (`conv_rq_final`, and `hfast_final`, which proves its `hfast`
hypothesis), the Linux process derivations (`person_e2e_of_rules`, `person_goal_of_rules`) and the
refutation of the complete startup goal (`TLSBoot.no_complete_goal`). It includes the kernel's scans
(`Person.Targets.Scans` without `Parsed` and `Addr`): `conv_rq_final` uses the scanned call sites, CFI and
dead map. -/
