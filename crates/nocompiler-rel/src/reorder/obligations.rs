//! Decisions by SMT under the path's facts, and the obligations they leave for Lean.

use super::*;

/// The atoms (variables, memories, loads) of a term.
pub(super) fn atoms_of(t: &T, out: &mut Vec<String>) {
    match t {
        T::Var(_) | T::Mvar(_) | T::Hv(..) => out.push(format!("{t:?}")),
        T::Ld(..) => {
            out.push(format!("{t:?}"));
        }
        T::Rop(_, a, c) | T::Rwop(_, a, c) | T::Br(_, a, c) => {
            atoms_of(a, out);
            atoms_of(c, out)
        }
        T::Uop(_, a) | T::Sh(_, a, _) | T::Shw(_, a, _) | T::B2w(a) | T::Bnot(a) => {
            atoms_of(a, out)
        }
        T::Ite(c, a, d) | T::Uf(_, c, a, d) => {
            atoms_of(c, out);
            atoms_of(a, out);
            atoms_of(d, out)
        }
        _ => {}
    }
}

/// The facts connected to `c` through shared atoms.
pub(super) fn relevant(facts: &[T], c: &T) -> Vec<T> {
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut v = Vec::new();
    atoms_of(c, &mut v);
    seen.extend(v);
    let fa: Vec<BTreeSet<String>> = facts
        .iter()
        .map(|f| {
            let mut v = Vec::new();
            atoms_of(f, &mut v);
            v.into_iter().collect()
        })
        .collect();
    let mut used = vec![false; facts.len()];
    loop {
        let mut grew = false;
        for (i, a) in fa.iter().enumerate() {
            if !used[i] && a.iter().any(|x| seen.contains(x)) {
                used[i] = true;
                grew = true;
                seen.extend(a.iter().cloned());
            }
        }
        if !grew {
            break;
        }
    }
    facts
        .iter()
        .zip(used)
        .filter(|(_, u)| *u)
        .map(|(f, _)| f.clone())
        .collect()
}

/// `facts ⊢ c`, by SMT over the relevant facts, memoised.
pub(super) fn holds(facts: &[T], c: &T) -> bool {
    let fs = relevant(facts, c);
    let key = format!("{c:?}|{fs:?}");
    if let Some(r) = part::memo(|m| m.borrow().get(&key).copied()) {
        return r;
    }
    let r = sat(&fs, &T::Bnot(b(c.clone()))) == Some(false);
    part::memo(|m| m.borrow_mut().insert(key, r));
    r
}

pub(super) fn oblige(kind: &str, c: &T) {
    // with its premises: the relevant facts of the path (a Lean table entry `(P, c, true)`)
    let facts = part::facts(|f| f.borrow().clone());
    let mut fs = relevant(&facts, c);
    // the region lemmas the decision used: premises too (entries of their own table)
    fs.extend(part::lemmas(|l| l.borrow().clone()));
    let ps: Vec<String> = fs
        .iter()
        .map(|f| format!("({}, true)", crate::certificate::lean(f)))
        .collect();
    let k = format!(
        "{kind} ([{}], {}, true)",
        ps.join(", "),
        crate::certificate::lean(c)
    );
    part::obligations(|o| *o.borrow_mut().entry(k).or_insert(0) += 1);
}

pub(super) fn head_obligations(
    ro: &Reorder,
    side: usize,
    state: &St8,
    pins: &BTreeMap<u64, T>,
) -> Vec<T> {
    let eq = |a, c| T::Br("beq".into(), b(a), b(c));
    let registers = ro.regs[side]
        .iter()
        .map(|(r, e)| eq(state.regs[*r as usize].clone(), atc(e, state, pins)));
    let slots = ro.slots[side].iter().map(|(addr, width, value)| {
        let op = if *width == 8 { "ld" } else { "lwu" };
        eq(
            load(op, &state.mem, &atc(addr, state, pins)),
            atc(value, state, pins),
        )
    });
    registers
        .chain(slots)
        .chain(ro.facts[side].iter().map(|f| atc(f, state, pins)))
        .collect()
}

/// Whether `c` holds under `facts` (`facts ∧ ¬c` unsat).
pub(super) fn valid(facts: &[T], c: &T) -> Option<bool> {
    if let T::Br(o, x, y) = c {
        if o == "beq" && x == y {
            return Some(true);
        }
    }
    if facts.contains(c) {
        return Some(true);
    }
    if let T::Br(o, x, y) = c {
        if o == "beq" && poly(x) == poly(y) {
            return Some(true);
        }
    }
    if let T::Br(o, x, y) = c {
        if o == "beq" {
            let (x2, y2) = (rw_facts(x, facts), rw_facts(y, facts));
            if poly(&x2) == poly(&y2) {
                return Some(true);
            }
            let c2 = T::Br("beq".into(), b(x2.clone()), b(y2.clone()));
            let c3 = T::Br("beq".into(), b(y2.clone()), b(x2.clone()));
            if facts
                .iter()
                .any(|f| rw_facts(f, facts) == c2 || *f == c2 || *f == c3)
            {
                return Some(true);
            }
            if std::env::var_os("NC_EXPLORE_NOSMT").is_some() {
                eprintln!(
                    "  open: {} == {}",
                    text(&x2, &BTreeMap::new(), 0),
                    text(&y2, &BTreeMap::new(), 0)
                );
            }
        }
    }
    if std::env::var_os("NC_EXPLORE_NOSMT").is_some() {
        return None;
    }
    if sound() {
        // relevant facts; nonlinear subterms opaque, bounded by their region lemmas
        let regs = regions(facts);
        let mut lem = Vec::new();
        let mut addrs = Vec::new();
        collect_addrs(c, &mut addrs);
        for a in &addrs {
            lem.extend(bounds(a, &regs, facts));
        }
        let mut map = BTreeMap::new();
        let mut fs: Vec<T> = facts
            .iter()
            .chain(lem.iter())
            .map(|f| opaque(f, &mut map))
            .collect();
        fs.retain(|f| !matches!(f, T::Var(_)));
        let co = opaque(c, &mut map);
        let r = holds(&fs, &co);
        if r {
            for l in &lem {
                oblige("bound", l);
            }
            with_lems(&lem, || oblige("check", c));
        } else {
            oblige("open", c);
        }
        eprintln!("  check {r:?}");
        return if r { Some(true) } else { None };
    }
    let r = sat(facts, &T::Bnot(b(c.clone()))).map(|x| !x);
    eprintln!("  check {r:?}");
    r
}
