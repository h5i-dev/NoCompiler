//! Checker parts shared by the ISA checkers (Lean `NoCompiler.Typed.Checker`): static control
//! flow, stored point types and joins, the ISA-independent transfer of integer expressions,
//! signature preparation, diagnostics, and the rendering of checker certificates for Lean.

pub(crate) mod certificate;
pub mod cfg;
pub mod diagnostic;
pub mod point;
pub(crate) mod program;
pub(crate) mod transfer;
