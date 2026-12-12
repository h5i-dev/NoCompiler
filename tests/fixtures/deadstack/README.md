`person-hotpatch-scans.lean`: the person hot patch's scans as the generator wrote them before
8ce1c58c (formerly `Person/Generated/HotPatch/Scans.lean`), kept as input of the dead-stack
scan check's test (`deployment::analysis::dead_stack::tests::person_scans_rejected`): their
stack map drops the window at `ConvEval`'s `ret` (`0x8be48`), so H-deadstack (jumps) is false
there. Image: `benchmarks/optimization/person/elf/person-orig.elf`.
