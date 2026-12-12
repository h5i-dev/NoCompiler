//! Lean's `NoCompiler.Rel.Symbolic`, the parts Rust recomputes so Lean need not evaluate them:
//! - [`term`]: `Tm` (Rel/Symbolic/Term.lean), hash-consed, with Lean's `Tm.cmp` order;
//! - [`arithmetic`]: its normaliser and refutation queries (Rel/Symbolic/Arithmetic);
//! - [`decision`]: the queries of decision-table rows, `rowQueries`
//!   (Rel/Symbolic/Decision/Table/Certificate.lean), behind `cert queries`.
//!
//! The integer side of the queries (IExpr, Constr, branches, cutting planes) is
//! `nocompiler_logic::integer`. The explorer's own term type is `certificate::T`.

pub(crate) mod arithmetic;
pub(crate) mod decision;
pub(crate) mod term;
