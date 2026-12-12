//! Analyses of a static RV64 executable that do not depend on a replacement's placement
//! (Lean `NoCompiler.Deployment` analysis: control flow, liveness, addresses): the fetch of
//! linked text, the dead-register and stack maps from return sites, a function's lockstep mask,
//! the origins of code addresses, and the candidate continuations of register calls. The
//! replacement generator (`l4gen`) seeds them; Lean checks what they produce.
//!
//! These are not `nocompiler-analysis` (function discovery, CFG, xrefs for the decompiler):
//! each walk here is the Rust side of one Lean check (`deadOk`, `stackOk`, …) and must produce
//! exactly the table Lean accepts, over the RV64 decoder that mirrors Lean's (`nocompiler-rv`).

pub(crate) mod addr_origins;
pub(crate) mod continuations;
pub(crate) mod dead;
pub(crate) mod dead_stack;
pub(crate) mod fnmask;
pub(crate) mod rv64;
