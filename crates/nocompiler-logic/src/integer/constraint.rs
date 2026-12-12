//! Presburger constraints, as Lean's `Constr` (Logic/Integer/Constraint.lean, formerly
//! Typed/Lang.lean): comparisons and divisibility of [`IExpr`]s under ∧, ∨, ¬.

use super::expression::IExpr;
use num_bigint::BigInt;
use std::rc::Rc;

pub type C = Rc<Constr>;

#[derive(Clone, Debug)]
pub enum Constr {
    Tt,
    Ff,
    Le(IExpr, IExpr),
    Dvd(BigInt, IExpr),
    And(C, C),
    Or(C, C),
    Not(C),
}

pub fn le(a: IExpr, b: IExpr) -> C {
    Rc::new(Constr::Le(a, b))
}
pub fn dvd(c: impl Into<BigInt>, e: IExpr) -> C {
    Rc::new(Constr::Dvd(c.into(), e))
}
pub fn and(p: C, q: C) -> C {
    Rc::new(Constr::And(p, q))
}
pub fn or(p: C, q: C) -> C {
    Rc::new(Constr::Or(p, q))
}
pub fn not(p: C) -> C {
    Rc::new(Constr::Not(p))
}
/// `Constr.all`.
pub fn all(ps: &[C]) -> C {
    match ps.split_first() {
        None => Rc::new(Constr::Tt),
        Some((p, r)) => and(p.clone(), all(r)),
    }
}
