//! Cutting-plane certificates of infeasibility, found here and checked by Lean
//! (`NoCompiler.Typed.Cert.check`, through `NoCompiler.Rel.certRowsOk`).
//!
//! Each table row's query (the row's premises and negated claim as linear constraints
//! `0 ≤ c + Σ a·x`, one block per branch) is Lean's `rowQueries`, computed in Rust by
//! [`crate::rowquery`] (`cert queries`); this module refutes every branch by
//! Fourier–Motzkin elimination with rounding (as `NoCompiler/Typed/Checker/Search.lean` does) and
//! writes the certificate steps. The search is not trusted: Lean checks each step.

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeMap;
use std::fmt::Write as _;

/// `0 ≤ c + Σ a·x`, terms without zero coefficients.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Lin {
    c: BigInt,
    t: BTreeMap<u64, BigInt>,
}

/// A certificate step, as `NoCompiler.Typed.CStep`.
#[derive(Clone, Debug)]
enum Step {
    Hyp(usize),
    Comb(usize, BigInt, usize, BigInt),
    Tight(usize),
}

/// Coefficients past this many bits end the search (a blow-up, not a refutation).
const BITS: u64 = 4096;

impl Lin {
    fn coef(&self, x: u64) -> BigInt {
        self.t.get(&x).cloned().unwrap_or_default()
    }

    fn combine(&self, k: &BigInt, o: &Lin, ko: &BigInt) -> Option<Lin> {
        let mut t: BTreeMap<u64, BigInt> = self.t.iter().map(|(&x, a)| (x, a * k)).collect();
        for (&x, a) in o.t.iter() {
            let v = t.get(&x).cloned().unwrap_or_default() + a * ko;
            if v.is_zero() {
                t.remove(&x);
            } else {
                t.insert(x, v);
            }
        }
        let c = &self.c * k + &o.c * ko;
        if c.bits() > BITS || t.values().any(|a| a.bits() > BITS) {
            return None;
        }
        Some(Lin { c, t })
    }

    /// Divide by the gcd of the coefficients, the constant rounded down (`Lin.tighten`).
    fn tighten(&self) -> Lin {
        let g = self.t.values().fold(BigInt::zero(), |g, a| g.gcd(a));
        if g <= BigInt::one() {
            return self.clone();
        }
        Lin {
            c: self.c.div_floor(&g),
            t: self.t.iter().map(|(&x, a)| (x, a / &g)).collect(),
        }
    }

    fn contra(&self) -> bool {
        self.t.is_empty() && self.c.is_negative()
    }
}

#[derive(Clone)]
struct Item {
    lin: Lin,
    idx: usize,
}

#[derive(Clone, Default)]
struct St {
    steps: Vec<Step>,
    items: Vec<Item>,
}

impl St {
    fn push(&mut self, s: Step) -> usize {
        self.steps.push(s);
        self.steps.len() - 1
    }

    /// Add `0 ≤ l` derived by step `s`, rounded.
    fn add(&mut self, s: Step, l: Lin) {
        let i = self.push(s);
        let t = l.tighten();
        if t == l {
            self.items.push(Item { lin: l, idx: i });
        } else {
            let j = self.push(Step::Tight(i));
            self.items.push(Item { lin: t, idx: j });
        }
    }

    /// One constraint per coefficient vector, the strongest.
    fn dedupe(&mut self) {
        let mut best: BTreeMap<Vec<(u64, BigInt)>, Item> = BTreeMap::new();
        for it in self.items.drain(..) {
            let key: Vec<_> = it.lin.t.iter().map(|(&x, a)| (x, a.clone())).collect();
            match best.get(&key) {
                Some(o) if o.lin.c <= it.lin.c => {}
                _ => {
                    best.insert(key, it);
                }
            }
        }
        self.items = best.into_values().collect();
    }

    fn found(&self) -> Option<usize> {
        self.items
            .iter()
            .find(|it| it.lin.contra())
            .map(|it| it.idx)
    }
}

fn vars(items: &[Item]) -> Vec<u64> {
    let mut v: Vec<u64> = items
        .iter()
        .flat_map(|it| it.lin.t.keys().copied())
        .collect();
    v.sort_unstable();
    v.dedup();
    v
}

/// The elimination's size; an inexact one (no side with all coefficients ±1) as a last resort.
fn cost(items: &[Item], x: u64) -> usize {
    let ps: Vec<_> = items
        .iter()
        .filter(|it| it.lin.coef(x).is_positive())
        .collect();
    let ns: Vec<_> = items
        .iter()
        .filter(|it| it.lin.coef(x).is_negative())
        .collect();
    let exact = ps.iter().all(|it| it.lin.coef(x).is_one())
        || ns.iter().all(|it| (-it.lin.coef(x)).is_one());
    ps.len() * ns.len() + if exact { 0 } else { 1_000_000 }
}

/// An equality (`0 ≤ l` and `0 ≤ −l`) with a coefficient `+1` on some variable.
fn unit_eq(items: &[Item]) -> Option<(Item, Item, u64)> {
    for it in items {
        let neg: BTreeMap<u64, BigInt> = it.lin.t.iter().map(|(&x, a)| (x, -a)).collect();
        if let Some(o) = items
            .iter()
            .find(|o| o.lin.t == neg && o.lin.c == -&it.lin.c)
        {
            if let Some((&x, _)) = it.lin.t.iter().find(|(_, a)| a.is_one()) {
                return Some((it.clone(), o.clone(), x));
            }
        }
    }
    None
}

fn elim_eq(st: &mut St, pos: &Item, neg: &Item, x: u64) -> Option<()> {
    let rest: Vec<Item> = st
        .items
        .iter()
        .filter(|it| it.idx != pos.idx && it.idx != neg.idx)
        .cloned()
        .collect();
    st.items = rest
        .iter()
        .filter(|it| it.lin.coef(x).is_zero())
        .cloned()
        .collect();
    let one = BigInt::one();
    for it in rest.iter().filter(|it| !it.lin.coef(x).is_zero()) {
        let a = it.lin.coef(x);
        if a.is_positive() {
            let l = it.lin.combine(&one, &neg.lin, &a)?;
            st.add(Step::Comb(it.idx, one.clone(), neg.idx, a), l);
        } else {
            let a = -a;
            let l = it.lin.combine(&one, &pos.lin, &a)?;
            st.add(Step::Comb(it.idx, one.clone(), pos.idx, a), l);
        }
    }
    st.dedupe();
    Some(())
}

fn elim_var(st: &mut St, x: u64, limit: usize) -> Option<()> {
    let pos: Vec<Item> = st
        .items
        .iter()
        .filter(|it| it.lin.coef(x).is_positive())
        .cloned()
        .collect();
    let neg: Vec<Item> = st
        .items
        .iter()
        .filter(|it| it.lin.coef(x).is_negative())
        .cloned()
        .collect();
    let rest: Vec<Item> = st
        .items
        .iter()
        .filter(|it| it.lin.coef(x).is_zero())
        .cloned()
        .collect();
    if pos.len() * neg.len() + rest.len() > limit {
        return None;
    }
    st.items = rest;
    for p in &pos {
        for n in &neg {
            let a = p.lin.coef(x);
            let b = -n.lin.coef(x);
            let g = a.gcd(&b);
            let (kp, kn) = (&b / &g, &a / &g);
            let l = p.lin.combine(&kp, &n.lin, &kn)?;
            st.add(Step::Comb(p.idx, kp, n.idx, kn), l);
        }
    }
    st.dedupe();
    Some(())
}

/// A certificate refuting `0 ≤ h` for all `h ∈ hs`, if the search finds one.
fn refute(hs: &[Lin], fuel: usize, limit: usize) -> Option<Vec<Step>> {
    let mut st = St::default();
    for (i, h) in hs.iter().enumerate() {
        st.add(Step::Hyp(i), h.clone());
    }
    st.dedupe();
    for _ in 0..fuel {
        if st.found().is_some() {
            return Some(st.steps);
        }
        if let Some((p, n, x)) = unit_eq(&st.items) {
            elim_eq(&mut st, &p, &n, x)?;
            continue;
        }
        let vs = vars(&st.items);
        let x = *vs.iter().min_by_key(|&&y| cost(&st.items, y))?;
        elim_var(&mut st, x, limit)?;
    }
    None
}

fn refute_branch(b: &[Lin]) -> Option<Vec<Step>> {
    refute(b, 40, 400).or_else(|| refute(b, 200, 4000))
}

fn parse_lin(line: &str) -> Result<Lin, String> {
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
        if !a.is_zero() {
            t.insert(x.parse::<u64>().map_err(|e| format!("{e}"))?, a);
        }
    }
    Ok(Lin { c, t })
}

fn lean_cert(steps: &[Step]) -> String {
    let s: Vec<String> = steps
        .iter()
        .map(|s| match s {
            Step::Hyp(i) => format!(".hyp {i}"),
            Step::Comb(i, ki, j, kj) => format!(".comb {i} {ki} {j} {kj}"),
            Step::Tight(i) => format!(".tight {i}"),
        })
        .collect();
    format!("[{}]", s.join(", "))
}

/// Certificates for the rows of `rowQueries` output: per row, the plain query if every branch
/// is refuted, else the extended one. Returns the Lean list of `Option RowCert` (`none` for a
/// row neither query refutes) and the indices of such rows.
pub fn certify(queries: &str) -> Result<(String, Vec<usize>), String> {
    // row index → per kind (plain, extended): its branches, if the query was given
    let mut rows: BTreeMap<usize, [Option<Vec<Vec<Lin>>>; 2]> = BTreeMap::new();
    let mut cur: Option<(usize, usize)> = None;
    let mut lines = queries.lines().peekable();
    while let Some(line) = lines.next() {
        let w: Vec<&str> = line.split_whitespace().collect();
        match w.as_slice() {
            ["row", i, x, n] => {
                let i: usize = i.parse().map_err(|e| format!("{e}"))?;
                let x = usize::from(*x == "1");
                let kinds = rows.entry(i).or_default();
                // `capped`: too many branches, no query
                if *n != "capped" {
                    kinds[x] = Some(Vec::new());
                }
                cur = Some((i, x));
            }
            ["branch", n] => {
                let n: usize = n.parse().map_err(|e| format!("{e}"))?;
                let (i, x) = cur.ok_or("branch before row")?;
                let mut b = Vec::with_capacity(n);
                for _ in 0..n {
                    b.push(parse_lin(lines.next().ok_or("missing constraint")?)?);
                }
                rows.get_mut(&i)
                    .and_then(|k| k[x].as_mut())
                    .ok_or("branch of a capped query")?
                    .push(b);
            }
            [] => {}
            _ => return Err(format!("unexpected line: {line}")),
        }
    }
    let mut out = Vec::new();
    let mut failed = Vec::new();
    for (i, kinds) in &rows {
        let found = (0..2).find_map(|x| {
            let cs: Option<Vec<_>> = kinds[x]
                .as_ref()?
                .iter()
                .map(|b| refute_branch(b))
                .collect();
            cs.map(|cs| (x, cs))
        });
        match found {
            Some((x, cs)) => {
                let cs: Vec<String> = cs.iter().map(|c| lean_cert(c)).collect();
                let _ = write!(out_buf(&mut out), "some ({}, [{}])", x == 1, cs.join(", "));
            }
            None => {
                failed.push(*i);
                out.push("none".into());
            }
        }
    }
    Ok((format!("[{}]", out.join(",\n  ")), failed))
}

/// The next element of `out`, written in place.
fn out_buf(out: &mut Vec<String>) -> &mut String {
    out.push(String::new());
    out.last_mut().expect("just pushed")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn refutes_simple() {
        // 0 ≤ x - 1, 0 ≤ -x  (x ≥ 1, x ≤ 0)
        let q = "row 0 0 1\nbranch 2\n-1 5:1\n0 5:-1\n";
        let (lean, failed) = certify(q).unwrap();
        assert!(failed.is_empty());
        assert!(lean.contains(".comb"));
    }

    #[test]
    fn rounding() {
        // 2x ≥ 1 and 2x ≤ 1: needs rounding over the integers
        let q = "row 0 0 1\nbranch 2\n-1 3:2\n1 3:-2\nrow 1 0 capped\n";
        let (_, failed) = certify(q).unwrap();
        assert_eq!(failed, vec![1]);
    }
}
