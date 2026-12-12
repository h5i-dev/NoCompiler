import Person.Requant.FullKernel
import Person.Generated.Scan.Parsed
import Person.Generated.Scan.Addr

/-! # Target `Scans`: the kernel's scans of person-orig (`lake build Person.Targets.Scans`, ~13 min)

`person_l4_fast_full_kernel` / `person_l4_fast_target_kernel`: the requant theorem with the image scans
(CFI, call sites, region, exits, the dead map; `Generated.Scan.{Cfi,Hyps,Dead,Checks}`) checked by the
kernel instead of the tool. `Generated.Scan.Parsed` checks that the readelf-written `elfL` is what the
ELF parser reads from the file; `Generated.Scan.Addr` is the address-taken scan behind H-call
(`data_free`, with a negative example). -/
