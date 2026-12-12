//! Lean's Rel/Symbolic/Arithmetic: the normaliser of relational terms ([`norm`], Norm.lean) and
//! the refutation queries of a list of literals ([`decide`], Decide.lean).

pub(crate) mod decide;
pub(crate) mod norm;
