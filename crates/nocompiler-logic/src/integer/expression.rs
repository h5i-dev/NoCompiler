//! Linear integer expressions, as Lean's `NoCompiler.Logic` `IExpr` (Logic/Integer/Expression.lean,
//! formerly Typed/Lang.lean): `const + Σ c·x` with exact (unbounded) coefficients.

use super::presburger::Lin;
use num_bigint::BigInt;
use std::collections::BTreeMap;

/// `const + Σ c·x`.
#[derive(Clone, Debug)]
pub struct IExpr {
    pub c: BigInt,
    pub ts: Vec<(BigInt, usize)>,
}

impl IExpr {
    pub fn lit(c: impl Into<BigInt>) -> IExpr {
        IExpr {
            c: c.into(),
            ts: Vec::new(),
        }
    }
    pub fn var(x: usize) -> IExpr {
        IExpr {
            c: BigInt::from(0),
            ts: vec![(BigInt::from(1), x)],
        }
    }
    pub fn add(&self, b: &IExpr) -> IExpr {
        let mut ts = self.ts.clone();
        ts.extend(b.ts.iter().cloned());
        IExpr {
            c: &self.c + &b.c,
            ts,
        }
    }
    pub fn smul(&self, k: &BigInt) -> IExpr {
        IExpr {
            c: k * &self.c,
            ts: self.ts.iter().map(|(a, x)| (k * a, *x)).collect(),
        }
    }
    pub fn sub(&self, b: &IExpr) -> IExpr {
        self.add(&b.smul(&BigInt::from(-1)))
    }
    pub(crate) fn vars(&self) -> impl Iterator<Item = usize> + '_ {
        self.ts.iter().map(|t| t.1)
    }
    /// `IExpr.toLin`: the terms summed per variable, sorted, zeros dropped.
    pub(crate) fn to_lin(&self) -> Lin {
        let mut t: BTreeMap<u64, BigInt> = BTreeMap::new();
        for (a, x) in &self.ts {
            *t.entry(*x as u64).or_default() += a;
        }
        t.retain(|_, a| *a != BigInt::from(0));
        Lin {
            c: self.c.clone(),
            t,
        }
    }
}
