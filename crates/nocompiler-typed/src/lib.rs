//! Typed assembly (RISC-V, AArch64, Thumb-2), v0: the checker for safe functions.
//!
//! Without `--prove`, "safe" means "accepted by this crate": the checker is trusted.
//!
//! Layout (Lean names): [`language`] (Typed/Language: annotation syntax, signatures),
//! [`checker`] (Typed/Checker: control flow, point types, transfer, signature preparation,
//! diagnostics, certificate rendering), one module per ISA ([`rv64`], [`a64`], [`thumb`]:
//! Lean ISA/<ISA>/Typed), and the drivers (`target`, `toolchain`, `prove`, `safe_prove`,
//! `ledger`, `link`, `cli`). Integer arithmetic is `nocompiler_logic::integer::checked`.
//!
//! Still RV64-flavoured in the shared parts: `language::Reg` is `rv64::isa::Reg` (its names
//! and `Display` are RISC-V ABI names; other ISAs name registers through `target::Target`), and
//! `checker::cfg` walks RV64 `asm::Func` (Thumb uses only its generic `Step`/`check_points`).

pub mod a64;
mod certgen;
pub mod checker;
pub mod cli;
pub mod language;
pub mod ledger;
pub mod link;
pub mod prove;
pub mod rv64;
pub mod safe_prove;
pub mod target;
pub mod thumb;
pub mod toolchain;
