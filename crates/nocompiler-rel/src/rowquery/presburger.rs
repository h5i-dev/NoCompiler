//! Lean's Presburger constraints and their branches (Typed/Lang.lean `IExpr`, `Constr`;
//! Typed/Checker/Lin.lean `Lin`; Typed/Checker/Presburger.lean `dnf`, `dnfSize`, `Lit.lins`,
//! `Query.branches`).

use num_bigint::BigInt;
use std::collections::BTreeMap;
use std::rc::Rc;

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
    fn vars(&self) -> impl Iterator<Item = usize> + '_ {
        self.ts.iter().map(|t| t.1)
    }
    /// `IExpr.toLin`: the terms summed per variable, sorted, zeros dropped.
    fn to_lin(&self) -> Lin {
        let mut t: BTreeMap<usize, BigInt> = BTreeMap::new();
        for (a, x) in &self.ts {
            *t.entry(*x).or_default() += a;
        }
        t.retain(|_, a| *a != BigInt::from(0));
        Lin {
            c: self.c.clone(),
            t: t.into_iter().collect(),
        }
    }
}

/// `0 ≤ c + Σ a·x`.
#[derive(Clone, Debug)]
pub struct Lin {
    pub c: BigInt,
    pub t: Vec<(usize, BigInt)>,
}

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

#[derive(Clone, Debug)]
enum Lit {
    Le(IExpr, IExpr),
    Dvd(BigInt, IExpr),
    Ndvd(BigInt, IExpr),
}

fn cross(a: Vec<Vec<Lit>>, b: &[Vec<Lit>]) -> Vec<Vec<Lit>> {
    let mut out = Vec::new();
    for x in &a {
        for y in b {
            let mut z = x.clone();
            z.extend(y.iter().cloned());
            out.push(z);
        }
    }
    out
}

/// `Constr.dnf`.
fn dnf(pos: bool, p: &Constr) -> Vec<Vec<Lit>> {
    let one = |a: IExpr| a.add(&IExpr::lit(1));
    match (pos, p) {
        (true, Constr::Tt) | (false, Constr::Ff) => vec![vec![]],
        (false, Constr::Tt) | (true, Constr::Ff) => vec![],
        (true, Constr::Le(a, b)) => vec![vec![Lit::Le(a.clone(), b.clone())]],
        (false, Constr::Le(a, b)) => vec![vec![Lit::Le(one(b.clone()), a.clone())]],
        (true, Constr::Dvd(c, e)) => {
            if *c == BigInt::from(0) {
                vec![vec![
                    Lit::Le(e.clone(), IExpr::lit(0)),
                    Lit::Le(IExpr::lit(0), e.clone()),
                ]]
            } else {
                vec![vec![Lit::Dvd(c.clone(), e.clone())]]
            }
        }
        (false, Constr::Dvd(c, e)) => {
            if *c == BigInt::from(0) {
                vec![
                    vec![Lit::Le(IExpr::lit(1), e.clone())],
                    vec![Lit::Le(e.clone(), IExpr::lit(-1))],
                ]
            } else {
                vec![vec![Lit::Ndvd(c.clone(), e.clone())]]
            }
        }
        (true, Constr::And(p, q)) | (false, Constr::Or(p, q)) => cross(dnf(pos, p), &dnf(pos, q)),
        (false, Constr::And(p, q)) | (true, Constr::Or(p, q)) => {
            let mut v = dnf(pos, p);
            v.extend(dnf(pos, q));
            v
        }
        (pos, Constr::Not(p)) => dnf(!pos, p),
    }
}

/// `Constr.dnfSize` (saturating at 1000).
fn dnf_size(pos: bool, p: &Constr) -> u64 {
    match (pos, p) {
        (true, Constr::Tt) | (false, Constr::Ff) => 1,
        (false, Constr::Tt) | (true, Constr::Ff) => 0,
        (_, Constr::Le(..)) => 1,
        (true, Constr::Dvd(..)) => 1,
        (false, Constr::Dvd(c, _)) => {
            if *c == BigInt::from(0) {
                2
            } else {
                1
            }
        }
        (true, Constr::And(p, q)) | (false, Constr::Or(p, q)) => {
            1000.min(dnf_size(pos, p) * dnf_size(pos, q))
        }
        (false, Constr::And(p, q)) | (true, Constr::Or(p, q)) => {
            1000.min(dnf_size(pos, p) + dnf_size(pos, q))
        }
        (pos, Constr::Not(p)) => dnf_size(!pos, p),
    }
}

impl Lit {
    fn vars(&self) -> Vec<usize> {
        match self {
            Lit::Le(a, b) => a.vars().chain(b.vars()).collect(),
            Lit::Dvd(_, e) | Lit::Ndvd(_, e) => e.vars().collect(),
        }
    }
    /// `Lit.lins`: the linear constraints, fresh variables from `n`; the next fresh one.
    fn lins(&self, n: usize) -> (Vec<Lin>, usize) {
        let m1 = BigInt::from(-1);
        match self {
            Lit::Le(a, b) => (vec![b.sub(a).to_lin()], n),
            Lit::Dvd(c, e) => {
                let d = e.sub(&IExpr::var(n).smul(c));
                (vec![d.to_lin(), d.smul(&m1).to_lin()], n + 1)
            }
            Lit::Ndvd(c, e) => {
                if *c == BigInt::from(0) {
                    return (vec![], n);
                }
                let d = e.sub(&IExpr::var(n).smul(c)).sub(&IExpr::var(n + 1));
                (
                    vec![
                        d.to_lin(),
                        d.smul(&m1).to_lin(),
                        IExpr::var(n + 1).sub(&IExpr::lit(1)).to_lin(),
                        IExpr::lit(c - 1).sub(&IExpr::var(n + 1)).to_lin(),
                    ],
                    n + 2,
                )
            }
        }
    }
}

/// `Query.branches` of `⟨hyps, ff⟩`, or `None` past `cap` branches (`rowQueries`' `capped`).
pub fn branches(hyps: &[C], cap: u64) -> Option<Vec<Vec<Lin>>> {
    let q = and(all(hyps), not(Rc::new(Constr::Ff)));
    if dnf_size(true, &q) > cap {
        return None;
    }
    Some(
        dnf(true, &q)
            .into_iter()
            .map(|b| {
                let mut n = b
                    .iter()
                    .flat_map(Lit::vars)
                    .map(|x| x + 1)
                    .max()
                    .unwrap_or(0);
                let mut out = Vec::new();
                for l in &b {
                    let (ls, n2) = l.lins(n);
                    out.extend(ls);
                    n = n2;
                }
                out
            })
            .collect(),
    )
}

/// `linLine`: `c x:a x:a …`.
pub fn lin_line(l: &Lin) -> String {
    let mut s = l.c.to_string();
    for (x, a) in &l.t {
        s.push_str(&format!(" {x}:{a}"));
    }
    s
}
