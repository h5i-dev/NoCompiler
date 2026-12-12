//! The type language (Lean `NoCompiler.Typed.Language`): the annotation syntax of typed
//! assembly ([`syntax`]) and function signatures with their capabilities ([`sig`]).

pub mod sig;
pub mod syntax;

pub use crate::rv64::isa::Reg;
