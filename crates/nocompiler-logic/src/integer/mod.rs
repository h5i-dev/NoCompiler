//! Integer arithmetic (Lean `NoCompiler.Logic.Integer` and `NoCompiler.Logic.Certificate`).
//!
//! - [`expression`], [`constraint`], [`presburger`]: Lean's `IExpr`, `Constr`, `Lin` and the
//!   branches of a query, with exact coefficients, definition for definition;
//! - [`certificate`]: the search for cutting-plane certificates (`CStep`) that Lean checks;
//! - [`checked`]: the typed checker's own `i128` expressions, formulas and decision procedure.

pub mod certificate;
pub mod checked;
pub mod constraint;
pub mod expression;
pub mod presburger;
