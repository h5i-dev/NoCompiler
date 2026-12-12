//! Terms over the head state: cell addresses and values, index polynomials, merges.

use super::*;

/// A cell's address (over the head's registers and memory `M0`) at the head state.
/// `t` with the 32-bit `addw`/`mulw` read as exact (exploration only: the Lean check proves
/// them exact from the path's bounds, `decWx`).
pub(super) fn w_exact(t: &T) -> T {
    match t {
        T::Rwop(o, a, c) if o == "addw" => T::Rop("add".into(), b(w_exact(a)), b(w_exact(c))),
        T::Rwop(o, a, c) if o == "mulw" => T::Rop("mul".into(), b(w_exact(a)), b(w_exact(c))),
        T::Rwop(o, a, c) => T::Rwop(o.clone(), b(w_exact(a)), b(w_exact(c))),
        T::Rop(o, a, c) => T::Rop(o.clone(), b(w_exact(a)), b(w_exact(c))),
        t => t.clone(),
    }
}

/// `t` with `(x + k1) + k2` folded to `x + (k1 + k2)` everywhere (addresses as the facts state
/// them).
pub(super) fn fold_k(t: &T) -> T {
    match t {
        T::Rop(o, a, c) if o == "add" => {
            let a = fold_k(a);
            let c = fold_k(c);
            if let (T::Rop(o2, x, y), T::Lit(k2)) = (&a, &c) {
                if o2 == "add" {
                    if let T::Lit(k1) = &**y {
                        return T::Rop("add".into(), x.clone(), b(lit(k1.wrapping_add(*k2))));
                    }
                }
            }
            T::Rop("add".into(), b(a), b(c))
        }
        T::Rop(o, a, c) => T::Rop(o.clone(), b(fold_k(a)), b(fold_k(c))),
        T::Rwop(o, a, c) => T::Rwop(o.clone(), b(fold_k(a)), b(fold_k(c))),
        T::Br(o, a, c) => T::Br(o.clone(), b(fold_k(a)), b(fold_k(c))),
        T::Uop(o, a) => T::Uop(o.clone(), b(fold_k(a))),
        T::Sh(o, a, n) => T::Sh(o.clone(), b(fold_k(a)), *n),
        T::Shw(o, a, n) => T::Shw(o.clone(), b(fold_k(a)), *n),
        T::Ld(o, m, a) => T::Ld(o.clone(), b(fold_k(m)), b(fold_k(a))),
        T::B2w(a) => T::B2w(b(fold_k(a))),
        T::Bnot(a) => T::Bnot(b(fold_k(a))),
        T::Ite(c, x, y) => T::Ite(b(fold_k(c)), b(fold_k(x)), b(fold_k(y))),
        T::Uf(k, c, x, y) => T::Uf(*k, b(fold_k(c)), b(fold_k(x)), b(fold_k(y))),
        T::St(w, m, a, v) => T::St(*w, b(fold_k(m)), b(fold_k(a)), b(fold_k(v))),
        t => t.clone(),
    }
}

/// The byte at cell `a` of `mem` under the path facts `pf`: a byte store whose address equals
/// `a` (after the facts and exact 32-bit operations) gives its value; stack stores are passed.
pub(super) fn cell_val(mem: &T, a: &T, pf: &[T]) -> T {
    let mut cur = mem;
    while let T::St(sw, m2, sa, sv) = cur {
        if *sw == 1 {
            let x = w_exact(&rw_facts(&fold_k(sa), pf));
            let y = w_exact(&rw_facts(&fold_k(a), pf));
            if x == y || poly(&x) == poly(&y) {
                return T::Rop("and".into(), b(rw_facts(&fold_k(sv), pf)), b(lit(0xff)));
            }
        }
        let (sb, _) = split(sa);
        if sb == T::Var(2) && !mentions_sp(&split(a).0) {
            cur = m2;
            continue;
        }
        break;
    }
    load("lbu", mem, a)
}

pub(super) fn cell_at(t: &T, h: &St8) -> T {
    match t {
        T::Var(r) if *r < 32 => h.regs[*r as usize].clone(),
        T::Mvar(_) => h.mem.clone(),
        T::Rop(o, a, c) => T::Rop(o.clone(), b(cell_at(a, h)), b(cell_at(c, h))),
        T::Rwop(o, a, c) => T::Rwop(o.clone(), b(cell_at(a, h)), b(cell_at(c, h))),
        T::Ld(o, m, a) => {
            let a2 = cell_at(a, h);
            load(o, &cell_at(m, h), &a2)
        }
        T::Sh(o, a, n) => T::Sh(o.clone(), b(cell_at(a, h)), *n),
        T::Uf(k, a, c, d) => T::Uf(*k, b(cell_at(a, h)), b(cell_at(c, h)), b(cell_at(d, h))),
        t => t.clone(),
    }
}

/// `t` at state `h`: registers and memory from `h`, cut variables from `val`.
pub(super) fn at(t: &T, h: &St8, val: &BTreeMap<u64, T>) -> T {
    at_(t, h, val, false)
}

/// A cut term (registers name the entry values) at state `h`.
pub(super) fn atc(t: &T, h: &St8, val: &BTreeMap<u64, T>) -> T {
    at_(t, h, val, true)
}

pub(super) fn at_(t: &T, h: &St8, val: &BTreeMap<u64, T>, entry: bool) -> T {
    let at = |t: &T, h: &St8, val: &BTreeMap<u64, T>| at_(t, h, val, entry);
    match t {
        T::Var(r) if *r < 32 && entry => t.clone(),
        T::Var(r) if *r < 32 => h.regs[*r as usize].clone(),
        T::Var(v) => val.get(v).cloned().unwrap_or_else(|| t.clone()),
        T::Mvar(_) => h.mem.clone(),
        T::Rop(o, a, c) => T::Rop(o.clone(), b(at(a, h, val)), b(at(c, h, val))),
        T::Rwop(o, a, c) => T::Rwop(o.clone(), b(at(a, h, val)), b(at(c, h, val))),
        T::Br(o, a, c) => T::Br(o.clone(), b(at(a, h, val)), b(at(c, h, val))),
        T::Ld(o, m, a) => {
            let a2 = at(a, h, val);
            load(o, &at(m, h, val), &a2)
        }
        T::Sh(o, a, n) => T::Sh(o.clone(), b(at(a, h, val)), *n),
        T::Shw(o, a, n) => T::Shw(o.clone(), b(at(a, h, val)), *n),
        T::Uop(o, a) => T::Uop(o.clone(), b(at(a, h, val))),
        T::B2w(c) => T::B2w(b(at(c, h, val))),
        T::Bnot(c) => T::Bnot(b(at(c, h, val))),
        T::Ite(c, x, y) => T::Ite(b(at(c, h, val)), b(at(x, h, val)), b(at(y, h, val))),
        T::Uf(k, c, x, y) => T::Uf(*k, b(at(c, h, val)), b(at(x, h, val)), b(at(y, h, val))),
        t => t.clone(),
    }
}

pub(super) fn unpinned(t: &T, val: &BTreeMap<u64, T>, out: &mut Vec<u64>) {
    match t {
        T::Var(v) if *v >= 32 && !val.contains_key(v) => {
            if !out.contains(v) {
                out.push(*v)
            }
        }
        T::Rop(_, a, c) | T::Rwop(_, a, c) | T::Br(_, a, c) | T::Ld(_, a, c) => {
            unpinned(a, val, out);
            unpinned(c, val, out)
        }
        T::Sh(_, a, _) | T::Shw(_, a, _) | T::Uop(_, a) | T::B2w(a) | T::Bnot(a) => {
            unpinned(a, val, out)
        }
        T::Uf(_, a, c, d) => {
            unpinned(a, val, out);
            unpinned(c, val, out);
            unpinned(d, val, out)
        }
        _ => {}
    }
}

/// Solve `e = k` for its one unpinned variable `v` (sums, differences, power-of-two scalings).
pub(super) fn solve_for(e: &T, v: u64, k: T, val: &BTreeMap<u64, T>, h: &St8) -> Option<T> {
    let has = |t: &T| {
        let mut o = Vec::new();
        unpinned(t, val, &mut o);
        o.contains(&v)
    };
    match e {
        T::Var(w) if *w == v => Some(k),
        T::Rop(o, x, y) if o == "add" => {
            if has(x) {
                solve_for(x, v, T::Rop("sub".into(), b(k), b(atc(y, h, val))), val, h)
            } else {
                solve_for(y, v, T::Rop("sub".into(), b(k), b(atc(x, h, val))), val, h)
            }
        }
        T::Rop(o, x, y) if o == "sub" => {
            if has(x) {
                solve_for(x, v, T::Rop("add".into(), b(k), b(atc(y, h, val))), val, h)
            } else {
                solve_for(y, v, T::Rop("sub".into(), b(atc(x, h, val)), b(k)), val, h)
            }
        }
        T::Rop(o, x, y) if o == "mul" => {
            let (c, z) = match (&**x, &**y) {
                (T::Lit(c), z) | (z, T::Lit(c)) => (*c, z),
                _ => return None,
            };
            if !c.is_power_of_two() {
                return None;
            }
            // exact division when every coefficient is a multiple of `c`
            let pk = poly(&k);
            let k2 = if pk.values().all(|x| x % c == 0) {
                unpoly(&pk.iter().map(|(m, x)| (m.clone(), x / c)).collect())
            } else {
                T::Sh("srli".into(), b(k), c.trailing_zeros() as u64)
            };
            solve_for(z, v, k2, val, h)
        }
        _ => None,
    }
}

/// The cut variables at a head-end state `st`, solved from the registers and slots.
pub(super) fn pin(
    ro_regs: &[(u64, T)],
    ro_slots: &[(T, u64, T)],
    st: &St8,
    pf: &[T],
) -> BTreeMap<u64, T> {
    let mut val: BTreeMap<u64, T> = BTreeMap::new();
    for _ in 0..4 {
        for (r, e) in ro_regs {
            let mut o = Vec::new();
            unpinned(e, &val, &mut o);
            if o.len() == 1 {
                if let Some(x) = solve_for(e, o[0], rw_facts(&st.regs[*r as usize], pf), &val, st) {
                    val.insert(o[0], x);
                }
            }
        }
        for (a, w, e) in ro_slots {
            let mut oa = Vec::new();
            unpinned(a, &val, &mut oa);
            if !oa.is_empty() {
                continue;
            }
            let mut o = Vec::new();
            unpinned(e, &val, &mut o);
            if o.len() == 1 {
                let op = if *w == 8 { "ld" } else { "lwu" };
                let k = rw_facts(&load(op, &st.mem, &atc(a, st, &val)), pf);
                if let Some(x) = solve_for(e, o[0], k, &val, st) {
                    val.insert(o[0], x);
                }
            }
        }
    }
    val
}

pub(super) type Poly = BTreeMap<Vec<String>, u64>;

/// `t` as a polynomial over its non-arithmetic subterms (mod 2^64).
pub(super) fn poly(t: &T) -> Poly {
    poly_with(t, true)
}

pub(super) fn poly_with(t: &T, heuristics: bool) -> Poly {
    let poly = |u| poly_with(u, heuristics);
    let mut p = Poly::new();
    match t {
        T::Lit(k) => {
            if *k != 0 {
                p.insert(Vec::new(), *k);
            }
        }
        T::Rop(o, x, y) if o == "add" || o == "sub" || o == "mul" => {
            let (a, c) = (poly(x), poly(y));
            if o == "mul" {
                for (ma, ka) in &a {
                    for (mc, kc) in &c {
                        let mut m = ma.clone();
                        m.extend(mc.iter().cloned());
                        m.sort();
                        let e = p.entry(m).or_insert(0);
                        *e = e.wrapping_add(ka.wrapping_mul(*kc));
                    }
                }
            } else {
                p = a;
                for (mc, kc) in c {
                    let k = if o == "add" { kc } else { kc.wrapping_neg() };
                    let e = p.entry(mc).or_insert(0);
                    *e = e.wrapping_add(k);
                }
            }
        }
        T::Sh(o, x, n) if o == "slli" => {
            for (m, k) in poly(x) {
                p.insert(m, k.wrapping_shl(*n as u32));
            }
        }
        // exploration heuristics (no wrap): an exact right shift, an `or` into zero low bits
        T::Sh(o, x, n)
            if heuristics
                && o == "srli"
                && poly(x).values().all(|k| k.trailing_zeros() >= *n as u32) =>
        {
            for (m, k) in poly(x) {
                p.insert(m, k >> n);
            }
        }
        T::Rop(o, x, y)
            if heuristics
                && o == "or"
                && matches!(**y, T::Lit(c) if c.is_power_of_two()
                    && poly(x).values().all(|k| k.trailing_zeros() > c.trailing_zeros())) =>
        {
            p = poly(&T::Rop("add".into(), x.clone(), y.clone()));
        }
        t => {
            let k = format!("{t:?}");
            part::atoms(|a| {
                a.borrow_mut()
                    .entry(k.clone())
                    .or_insert_with(|| t.clone())
                    .clone()
            });
            p.insert(vec![k], 1);
        }
    }
    p.retain(|_, k| *k != 0);
    p
}

/// An index polynomial in the nested row-major shape of `count` = `mul(mul(n0, n1), n2)`: the
/// monomials with the last radix `n2` divided by it form the major index (factored in turn by
/// `mul(n0, n1)`), the rest the digit; `major * n2 + digit` (equal as polynomials, so the replay's
/// facts about it hold by normalization).
pub(super) fn row_major_form(index: &Poly, count: &T) -> T {
    let T::Rop(op, major_count, radix) = count else {
        return unpoly(index);
    };
    let radix_key = format!("{:?}", radix.as_ref());
    if op != "mul" || !matches!(radix.as_ref(), T::Var(_) | T::Ld(..)) {
        return unpoly(index);
    }
    let mut major = Poly::new();
    let mut digit = Poly::new();
    for (monomial, k) in index {
        if let Some(i) = monomial.iter().position(|a| *a == radix_key) {
            let mut rest = monomial.clone();
            rest.remove(i);
            major.insert(rest, *k);
        } else {
            digit.insert(monomial.clone(), *k);
        }
    }
    if major.is_empty() {
        return unpoly(index);
    }
    let major = row_major_form(&major, major_count);
    let product = T::Rop("mul".into(), b(major), radix.clone());
    if digit.is_empty() {
        product
    } else {
        T::Rop("add".into(), b(product), b(unpoly(&digit)))
    }
}

/// A polynomial back as a term.
pub(super) fn unpoly(p: &Poly) -> T {
    let mut acc: Option<T> = None;
    for (m, k) in p {
        let mut t: Option<T> = None;
        for a in m {
            let x = part::atoms(|s| s.borrow().get(a).cloned()).expect("atom");
            t = Some(match t {
                None => x,
                Some(y) => T::Rop("mul".into(), b(y), b(x)),
            });
        }
        let t = match t {
            None => lit(*k),
            Some(t) if *k == 1 => t,
            Some(t) => T::Rop("mul".into(), b(lit(*k)), b(t)),
        };
        acc = Some(match acc {
            None => t,
            Some(a) => T::Rop("add".into(), b(a), b(t)),
        });
    }
    acc.unwrap_or(lit(0))
}

/// The stores of a path end outside the zone `[sp, sp + zh)` (`sp` the head's) and not onto cells.
pub(super) fn bad_writes(st: &St8, head0: &St8, cells: &[T], zh: u64, pf: &[T]) -> Vec<String> {
    // the zone is over the cut's `sp` (the entry variable), as in Lean's `inZoneH`
    let _ = head0;
    let (spb, spk) = split(&T::Var(2));
    let mut bad = Vec::new();
    let mut cur = &st.mem;
    while let T::St(w, m, a, _) = cur {
        let (ab, ak) = split(a);
        let d = ak.wrapping_sub(spk);
        let in_zone = ab == spb && d.checked_add(*w).is_some_and(|e| e <= zh);
        if !in_zone {
            let ok = (0..*w).all(|i| {
                let ai = add(a.as_ref().clone(), i);
                cells.iter().any(|c| {
                    poly(&ai) == poly(c)
                        || (sound() && {
                            // the 32-bit index arithmetic exact (a lemma: no wrap under the
                            // bounds), then the same polynomial as the cell
                            let a2 = rw_facts(a, pf);
                            let ok = poly(&add(w_exact(&a2), i)) == poly(&rw_facts(&fold_k(c), pf));
                            if !ok {
                                eprintln!(
                                    "  write {} vs cell {}",
                                    text(&add(w_exact(&a2), i), &BTreeMap::new(), 0),
                                    text(&rw_facts(&fold_k(c), pf), &BTreeMap::new(), 0)
                                );
                            }
                            if ok {
                                oblige(
                                    "exact",
                                    &T::Br("beq".into(), b(a2.clone()), b(w_exact(&a2))),
                                );
                            }
                            ok
                        })
                        || valid(pf, &T::Br("beq".into(), b(ai.clone()), b(c.clone())))
                            == Some(true)
                })
            });
            if !ok {
                bad.push(format!("store {w} at {}", text(a, &BTreeMap::new(), 0)));
            }
        }
        cur = m;
    }
    bad
}

/// `t` with every fact `l == r` (`l` not a literal) used as a rewrite `l → r`, bottom-up.
pub(super) fn rw_facts(t: &T, facts: &[T]) -> T {
    rw_facts_n(t, facts, 6, true)
}

pub(super) fn rw_facts_n(t: &T, facts: &[T], n: u32, heuristics: bool) -> T {
    let r = |x: &T| b(rw_facts_n(x, facts, n, heuristics));
    let t2 = match t {
        T::Rop(o, x, y) => T::Rop(o.clone(), r(x), r(y)),
        T::Rwop(o, x, y) => T::Rwop(o.clone(), r(x), r(y)),
        T::Br(o, x, y) => T::Br(o.clone(), r(x), r(y)),
        T::Ld(o, m, a) => T::Ld(o.clone(), m.clone(), r(a)),
        T::Uop(o, x) => T::Uop(o.clone(), r(x)),
        T::Ite(c, x, y) => T::Ite(r(c), r(x), r(y)),
        T::Uf(k, c, x, y) => T::Uf(*k, r(c), r(x), r(y)),
        T::Sh(o, x, k) => T::Sh(o.clone(), r(x), *k),
        T::Shw(o, x, k) => T::Shw(o.clone(), r(x), *k),
        T::B2w(x) => T::B2w(r(x)),
        T::Bnot(x) => T::Bnot(r(x)),
        t => t.clone(),
    };
    for f in facts {
        if let T::Br(o, l, rr) = f {
            if o == "beq" && **l == t2 && !matches!(**l, T::Lit(_)) && **rr != t2 {
                return if n == 0 {
                    (**rr).clone()
                } else {
                    rw_facts_n(rr, facts, n - 1, heuristics)
                };
            }
        }
    }
    if !heuristics {
        return t2;
    }
    // folds: ite(c, a, a) = a; divw(a, 1) = a
    match &t2 {
        T::Ite(_, x, y) if x == y => (**x).clone(),
        T::Rwop(o, x, y) if o == "divw" && **y == T::Lit(1) => {
            T::Rwop("addw".into(), x.clone(), b(lit(0)))
        }
        T::Rwop(o, x, y) if o == "divw" && x == y => lit(1),
        T::Rop(o, x, y) if o == "sub" && **y == T::Lit(0) => (**x).clone(),
        _ => t2,
    }
}

/// One term for values reached on paths with their fork literals: `ite` on a fork that tells
/// them apart (a path without that fork goes to both sides).
pub(super) fn merge(ps: &[(T, Vec<T>)], strict: bool) -> Option<T> {
    if ps.is_empty() {
        return (!strict).then(|| lit(0));
    }
    if ps.iter().all(|p| p.0 == ps[0].0) {
        return Some(ps[0].0.clone());
    }
    // a fork literal of some path whose two outcomes both occur: first one the values depend on
    // (different sets of values on its two sides), else any
    let set = |q: &[(T, Vec<T>)]| {
        let mut v: Vec<String> = q.iter().map(|x| format!("{:?}", x.0)).collect();
        v.sort();
        v.dedup();
        v
    };
    for prefer_distinct in [true, false] {
        for (_, fs) in ps {
            for f in fs {
                let c = match f {
                    T::Bnot(c) => (**c).clone(),
                    c => c.clone(),
                };
                let neg = T::Bnot(b(c.clone()));
                let pos: Vec<_> = ps.iter().filter(|p| !p.1.contains(&neg)).cloned().collect();
                let ngs: Vec<_> = ps.iter().filter(|p| !p.1.contains(&c)).cloned().collect();
                if pos.len() < ps.len()
                    && ngs.len() < ps.len()
                    && (!prefer_distinct || set(&pos) != set(&ngs))
                {
                    return Some(T::Ite(
                        b(c),
                        b(merge(&pos, strict)?),
                        b(merge(&ngs, strict)?),
                    ));
                }
            }
        }
    }
    // not told apart by any fork: left as the first (reported)
    eprintln!("merge: {} values not told apart", ps.len());
    (!strict).then(|| ps[0].0.clone())
}

pub(super) fn subst(t: &T, val: &BTreeMap<u64, T>) -> Option<T> {
    Some(match t {
        T::Var(v) => match val.get(v) {
            Some(value) => value.clone(),
            None if *v < 32 => t.clone(),
            None => return None,
        },
        T::Rop(o, a, c) => T::Rop(o.clone(), b(subst(a, val)?), b(subst(c, val)?)),
        T::Rwop(o, a, c) => T::Rwop(o.clone(), b(subst(a, val)?), b(subst(c, val)?)),
        T::Ld(o, m, a) => T::Ld(o.clone(), b(subst(m, val)?), b(subst(a, val)?)),
        T::Sh(o, a, n) => T::Sh(o.clone(), b(subst(a, val)?), *n),
        T::Shw(o, a, n) => T::Shw(o.clone(), b(subst(a, val)?), *n),
        T::Uop(o, a) => T::Uop(o.clone(), b(subst(a, val)?)),
        T::Br(o, a, c) => T::Br(o.clone(), b(subst(a, val)?), b(subst(c, val)?)),
        T::B2w(a) => T::B2w(b(subst(a, val)?)),
        T::Bnot(a) => T::Bnot(b(subst(a, val)?)),
        T::Ite(a, c, d) => T::Ite(b(subst(a, val)?), b(subst(c, val)?), b(subst(d, val)?)),
        T::St(w, a, c, d) => T::St(*w, b(subst(a, val)?), b(subst(c, val)?), b(subst(d, val)?)),
        T::Uf(k, a, c, d) => T::Uf(*k, b(subst(a, val)?), b(subst(c, val)?), b(subst(d, val)?)),
        t => t.clone(),
    })
}
