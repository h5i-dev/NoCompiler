//! The typed checker's integer arithmetic: index expressions with `i128` coefficients where
//! every operation is checked (an overflow is `None`, so it can only make the checker reject),
//! quantifier-free Presburger formulas over them, and a decision procedure for entailment
//! (the Omega test). Without `--prove` the typed checker trusts these answers; with `--prove`
//! Lean re-checks each fact through the exact arithmetic of [`super::presburger`] /
//! [`super::certificate`] (Lean `NoCompiler.Logic`).
//!
//! Kept apart from the exact (`BigInt`) side on purpose: that side mirrors Lean definition for
//! definition (its output is compared with Lean's), while this one is a fast solver with budgets.

pub mod formula;
pub mod lin;
pub mod omega;
