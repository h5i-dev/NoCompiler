//! Presburger queries and their branches (Lean Logic/Integer/Presburger.lean, formerly
//! Typed/Checker/{Lin,Presburger}.lean: `Lin`, `dnf`, `dnfSize`, `Lit.lins`, `Query.branches`).
//! Each branch is a conjunction of [`Lin`]s; [`super::certificate`] refutes it.

use super::constraint::{C, Constr, all, and, not};
use super::expression::IExpr;
use num_bigint::BigInt;
use std::collections::BTreeMap;
use std::rc::Rc;

/// `0 ≤ c + Σ a·x` (Lean `Lin`), the terms sorted by variable, no zero coefficient.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Lin {
    pub c: BigInt,
    pub t: BTreeMap<u64, BigInt>,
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

impl Lin {
    /// The inverse of [`lin_line`] (zero coefficients dropped).
    pub fn parse_line(line: &str) -> Result<Lin, String> {
        let mut parts = line.split_whitespace();
        let c: BigInt = parts
            .next()
            .ok_or("empty constraint")?
            .parse()
            .map_err(|e| format!("{e}"))?;
        let mut t = BTreeMap::new();
        for p in parts {
            let (x, a) = p.split_once(':').ok_or_else(|| format!("bad term {p}"))?;
            let a: BigInt = a.parse().map_err(|e| format!("{e}"))?;
            if a != BigInt::from(0) {
                t.insert(x.parse::<u64>().map_err(|e| format!("{e}"))?, a);
            }
        }
        Ok(Lin { c, t })
    }
}
