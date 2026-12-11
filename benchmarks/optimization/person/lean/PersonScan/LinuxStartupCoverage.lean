import PersonScan.LinuxTLSBootCandidateTermination
import NoCompiler.Rel.Replacement.Mixed.LPSAnonymousMmap

namespace PersonScan.LinuxFinal
open NoCompiler NoCompiler.Rel.LinuxProcess PersonScan.LinuxFinal.TLSBoot
set_option maxRecDepth 100000
set_option maxHeartbeats 3500000
set_option Elab.async false

theorem candidate_mmap_profile :
    ∃ s, refusalWalk true = some s ∧ LPSAnonymousMmap.Request s.integer := by
  have shape : (refusalWalk true).map (fun s =>
      (s.integer.reg 17, s.integer.reg 11 != 0, s.integer.reg 12, s.integer.reg 13, s.integer.reg 15)) =
      some (222, true, 3, 0x22, 0) := by decide +kernel
  obtain ⟨s, reached, values⟩ := Option.map_eq_some_iff.mp shape
  exact ⟨s, reached, congrArg Prod.fst values,
    bne_iff_ne.mp (congrArg (fun p => p.2.1) values),
    congrArg (fun p => p.2.2.1) values, congrArg (fun p => p.2.2.2.1) values,
    congrArg (fun p => p.2.2.2.2) values⟩

#print axioms candidate_mmap_profile

end PersonScan.LinuxFinal
