//! Logic shared by the checkers, named after the Lean library `NoCompiler.Logic`.
//!
//! - [`integer`]: linear integer expressions, Presburger constraints, their cutting-plane
//!   certificates, and the typed checker's checked-arithmetic decision procedure.
//!
//! Bit-vector terms are not here: the relational terms (`Tm`) and their normaliser live in
//! nocompiler-rel (`symbolic`), next to the symbolic executor that builds them.

pub mod integer;
