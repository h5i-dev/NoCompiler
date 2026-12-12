//! Deployment (Lean `NoCompiler.Deployment`): what binds a proof about code images to linked
//! ELF files.
//! - [`elf`]: the static ELF64 executable reader the scans and generators use;
//! - [`image`]: `equiv prove` on linked ELF files (level 2): the files' bytes bound to the
//!   proved code images (`Deployment.Image`), Linux and bare-metal Thumb;
//! - [`analysis`]: the placement-independent scans of the original executable.
//!
//! The replacement theorem generators are `l4gen` (one region) and `l4multi` (several), also
//! reachable as `replacement::{generate, multi}`.

pub(crate) mod analysis;
pub(crate) mod elf;
pub mod image;
