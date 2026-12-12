//! Analyses of a static RV64 executable that do not depend on a replacement's placement: the
//! ELF reader, the fetch of linked text, the dead-register and stack maps from return sites,
//! a function's lockstep mask, the origins of code addresses, and the candidate continuations
//! of register calls. The replacement generator (`l4gen`) seeds them; Lean checks what they
//! produce.

pub(crate) mod addr_origins;
pub(crate) mod continuations;
pub(crate) mod dead;
pub(crate) mod dead_stack;
pub(crate) mod elf;
pub(crate) mod fnmask;
pub(crate) mod rv64;
