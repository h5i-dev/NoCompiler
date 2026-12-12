//! RV64 typed assembly (Lean `NoCompiler.ISA.RV64.Typed`): the instruction profile ([`isa`]),
//! the assembly parser ([`asm`]), the checker ([`check`]), the Lean export ([`export`]), the
//! object-file binding ([`object`]) and the candidate callees of register calls ([`indirect`]).

pub mod asm;
pub mod check;
pub mod export;
pub mod indirect;
pub mod isa;
pub mod object;
