//! The replay certificate: the rows (facts, branch checks, cell values) the Lean check reads
//! instead of searching.

use super::*;

pub(super) fn replay_fact(premises: &[T], goal: &T) -> String {
    format!(
        "({}, {}, true)",
        replay_path(premises),
        crate::certificate::lean(goal)
    )
}

pub(super) fn replay_path(facts: &[T]) -> String {
    let literals = facts
        .iter()
        .map(|p| format!("({}, true)", crate::certificate::lean(p)))
        .collect::<Vec<_>>()
        .join(", ");
    format!("[{literals}]")
}

pub(super) fn replay_entry(depth: usize, pc: u64, state: &St8, facts: &[T]) -> String {
    let regs = state
        .regs
        .iter()
        .map(crate::certificate::lean)
        .collect::<Vec<_>>();
    format!(
        "({depth}, {{ pc := some {pc:#x}#64, regs := fun r => (#[{}] : Array Tm)[r]?.getD (.var r), mem := {} }}, ({} : Path).map normLit)",
        regs.join(", "),
        crate::certificate::lean(&state.mem),
        replay_path(facts)
    )
}

/// A load at `a` (`w` bytes) passing a store at `sa` (`sw` bytes): the literals of the case of
/// Lean's `disjLits` that holds under the path facts, each a table row whose premises are the
/// facts the solver needed (`replay_smt_fact`), checked in Lean by its cutting-plane certificate
/// (`certRowsOk`). False when no case holds: the load then has no certificate to pass the store.
pub(super) fn replay_disjoint(
    facts: &[T],
    (sa, sw): (&T, u64),
    (a, w): (&T, u64),
    entries: &mut BTreeSet<String>,
) -> bool {
    // two addresses on one base (constant offsets apart): first only the facts over the base's
    // own atoms (its range), so the rows and the memo do not depend on the rest of the path
    let (ab, _) = split(a);
    let (sb, _) = split(sa);
    if ab == sb {
        let mut atoms = Vec::new();
        atoms_of(&ab, &mut atoms);
        let narrow: Vec<T> = facts
            .iter()
            .filter(|f| {
                let mut v = Vec::new();
                atoms_of(f, &mut v);
                !v.is_empty() && v.iter().all(|x| atoms.contains(x))
            })
            .cloned()
            .collect();
        if let Some(rows) = disjoint_rows(&narrow, (sa, sw), (a, w)) {
            entries.extend(rows);
            return true;
        }
    }
    let Some(rows) = disjoint_rows(facts, (sa, sw), (a, w)) else {
        // the Lean check will reject this load unless another rule certifies it
        eprintln!("uncertified: load {a:?} w{w} past store {sa:?} w{sw}");
        return false;
    };
    entries.extend(rows);
    true
}

/// The rows of the case of `disjLits` that holds under `facts` (memoised), if any.
pub(super) fn disjoint_rows(
    facts: &[T],
    (sa, sw): (&T, u64),
    (a, w): (&T, u64),
) -> Option<Vec<String>> {
    let key = format!("disjoint {facts:?} {sa:?} {sw} {a:?} {w}");
    let lits = {
        match part::disjoint_memo(|m| m.borrow().get(&key).cloned()) {
            Some(lits) => lits,
            None => {
                let mut map = BTreeMap::new();
                let fs: Vec<T> = facts.iter().map(|f| opaque(f, &mut map)).collect();
                let lits = disj_lits(a, w, sa, sw, &fs, &mut map);
                part::disjoint_memo(|m| m.borrow_mut().insert(key, lits.clone()));
                lits
            }
        }
    };
    if lits.is_empty() {
        return None;
    }
    Some({ lits.iter().map(|l| replay_smt_fact(facts, l)).collect() })
}

pub(super) fn replay_smt_fact(premises: &[T], goal: &T) -> String {
    // the same fact under the same path recurs at every load that passes the same store
    let key = format!("smt-fact {premises:?} {goal:?}");
    if let Some(row) = part::replay_memo(|memo| memo.borrow().get(&key).cloned()) {
        return row;
    }
    let row = replay_smt_fact_uncached(premises, goal);
    part::replay_memo(|memo| memo.borrow_mut().insert(key, row.clone()));
    row
}

pub(super) fn replay_smt_fact_uncached(premises: &[T], goal: &T) -> String {
    let script = smt_script(premises, &T::Bnot(b(goal.clone())), true);
    let core = crate::smt::unsat_core(&script, 1);
    let minimized = core.and_then(|indices| {
        indices
            .into_iter()
            .map(|i| premises.get(i).cloned())
            .collect::<Option<Vec<_>>>()
    });
    replay_fact(minimized.as_deref().unwrap_or(premises), goal)
}

pub(super) fn word_additions(term: &T, out: &mut Vec<T>) {
    match term {
        T::Rwop(op, x, y) if op == "addw" => {
            let claim = T::Br(
                "beq".into(),
                b(term.clone()),
                b(T::Rop("add".into(), x.clone(), y.clone())),
            );
            if !out.contains(&claim) {
                out.push(claim);
            }
        }
        T::Rop(_, a, c) | T::Br(_, a, c) => {
            word_additions(a, out);
            word_additions(c, out);
        }
        _ => {}
    }
}

pub(super) fn replay_hint(lemma: &str, args: &[&T], entry: &str) -> String {
    let args = args
        .iter()
        .map(|t| crate::certificate::lean(t))
        .collect::<Vec<_>>();
    format!(
        "({{ lem := .{lemma}, args := [{}] }}, {entry})",
        args.join(", ")
    )
}

pub(super) fn smt_replay_fact(path: &[T], goal: &T, entries: &mut BTreeSet<String>) -> bool {
    if path.contains(goal) {
        entries.insert(replay_fact(std::slice::from_ref(goal), goal));
        return true;
    }
    let path = relevant(path, goal);
    let key = format!("{goal:?}|{path:?}");
    if let Some(proof) = part::replay_memo(|memo| memo.borrow().get(&key).cloned()) {
        entries.insert(proof);
        return true;
    }
    if !holds(&path, goal) {
        return false;
    }
    let proof = replay_smt_fact(&path, goal);
    part::replay_memo(|memo| memo.borrow_mut().insert(key, proof.clone()));
    entries.insert(proof);
    true
}

pub(super) fn unsigned_le(a: &T, c: &T) -> T {
    T::Br("bgeu".into(), b(c.clone()), b(a.clone()))
}

pub(super) fn summands(t: &T, out: &mut Vec<T>) {
    match t {
        T::Rop(op, a, c) if op == "add" => {
            summands(a, out);
            summands(c, out);
        }
        t => out.push(t.clone()),
    }
}

/// Separate a ranked byte cell and any bytes in a nonwrapping stack slot.
pub(super) fn replay_cell_before(
    path: &[T],
    cell: &T,
    slot: &T,
    width: u64,
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) -> bool {
    let Some(stack) = replay_stack_slot(path, slot, width, hints) else {
        return false;
    };
    let mut address_terms = Vec::new();
    let (address, offset) = split(cell);
    summands(&address, &mut address_terms);
    if offset != 0 {
        address_terms.push(lit(offset));
    }
    let mut rewrites = Vec::new();
    if address_terms.iter().any(|t| matches!(t, T::Rwop(..))) {
        let mut widened = Vec::new();
        for term in address_terms {
            if matches!(term, T::Rwop(..)) {
                let Some((term, _)) =
                    replay_widen_index(path, &term, entries, hints, &mut rewrites, 12)
                else {
                    return false;
                };
                summands(&term, &mut widened);
            } else {
                widened.push(term);
            }
        }
        address_terms = widened;
    }
    for (base, size) in regions(path) {
        let Some(base_pos) = address_terms.iter().position(|t| t == &base) else {
            continue;
        };
        let T::Rop(mul, _, stride) = &size else {
            continue;
        };
        if mul != "mul" {
            continue;
        }
        let Some(major_pos) = address_terms
            .iter()
            .position(|t| matches!(t, T::Rop(op, _, w) if op == "mul" && w == stride))
        else {
            continue;
        };
        let digit = address_terms
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != base_pos && *i != major_pos)
            .map(|(_, t)| t.clone())
            .reduce(|a, c| T::Rop("add".into(), b(a), b(c)))
            .unwrap_or(lit(0));
        let index = T::Rop("add".into(), b(address_terms[major_pos].clone()), b(digit));
        let index_lt = T::Br("bltu".into(), b(index.clone()), b(size.clone()));
        let finish = T::Rop("add".into(), b(base.clone()), b(size.clone()));
        let before = unsigned_le(&finish, &stack);
        let no_wrap = unsigned_le(&base, &finish);
        let reason = if !smt_replay_fact(path, &before, entries) {
            Some("region end before stack")
        } else if !smt_replay_fact(path, &no_wrap, entries) {
            Some("region does not wrap")
        } else if !row_major_bound(path, &[], &index_lt, entries, hints) {
            Some("ranked cell inside region")
        } else {
            None
        };
        if let Some(reason) = reason {
            if std::env::var_os("NC_EXPLORE_STUCK").is_some() {
                eprintln!("ranked cell separation: unresolved {reason}");
            }
            continue;
        }
        let normalized = T::Rop("add".into(), b(base.clone()), b(index.clone()));
        let equal = T::Br("beq".into(), b(cell.clone()), b(normalized));
        entries.insert(replay_fact(&rewrites, &equal));
        let next = add(cell.clone(), 1);
        let limit = replay_slot_limit(&finish, &stack, slot, hints);
        let facts = [equal, index_lt, no_wrap, limit];
        let strict = T::Br("bltu".into(), b(cell.clone()), b(slot.clone()));
        for goal in [unsigned_le(cell, &next), unsigned_le(&next, slot), strict] {
            let entry = replay_fact(&facts, &goal);
            hints.insert(replay_hint(
                "cellBefore",
                &[cell, &base, &index, &size, slot],
                &entry,
            ));
        }
        return true;
    }
    false
}

pub(super) fn strict_cap(path: &[T], term: &T) -> Option<u64> {
    path.iter()
        .filter_map(|fact| match fact {
            T::Br(op, a, c) if op == "bltu" && a.as_ref() == term => match **c {
                T::Lit(cap) => Some(cap),
                _ => None,
            },
            _ => None,
        })
        .min()
}

pub(super) fn signed_word32_bound(goal: &T) -> Option<&T> {
    let (compare, negative) = match goal {
        T::Bnot(compare) => (compare.as_ref(), true),
        term => (term, false),
    };
    let T::Br(op, term, bound) = compare else {
        return None;
    };
    if !((op == "blt" && !negative && **bound == lit(1 << 31))
        || ((op == "bge" && !negative || op == "blt" && negative)
            && **bound == lit((-2147483648i64) as u64)))
    {
        return None;
    }
    let fits = match term.as_ref() {
        T::Rwop(op, _, _) => !matches!(
            op.as_str(),
            "add.uw" | "sh1add.uw" | "sh2add.uw" | "sh3add.uw"
        ),
        T::Ld(op, _, _) => op == "lw",
        T::Sh(op, _, n) => op == "srai" && *n >= 32,
        _ => false,
    };
    fits.then_some(term)
}

/// Compile the checked branch decision when it follows from a counter bound.
pub(super) fn replay_control_fact(
    path: &[T],
    claim: &T,
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) {
    let T::Bnot(compare) = claim else { return };
    let T::Br(op, left, right) = compare.as_ref() else {
        return;
    };
    if op == "beq" && **right == lit(0) {
        for fact in path {
            if let T::Br(op, lower, upper) = fact
                && op == "bltu"
                && upper == left
            {
                let entry = replay_fact(std::slice::from_ref(fact), claim);
                hints.insert(replay_hint("nonzeroUpper", &[lower, upper], &entry));
                return;
            }
        }
    }
    if op == "bge" && **left == lit(0) {
        let lower = path.iter().find_map(|fact| match fact {
            T::Bnot(t) => match t.as_ref() {
                T::Br(op, value, lower)
                    if op == "bltu"
                        && value == right
                        && matches!(lower.as_ref(), T::Lit(n) if *n > 0) =>
                {
                    Some(lower.as_ref())
                }
                _ => None,
            },
            _ => None,
        });
        if let Some(lower) = lower
            && let Some(upper) = rank_cap(path, right, entries, hints).filter(|n| *n < 1 << 63)
        {
            let upper = lit(upper);
            let premises = [unsigned_le(lower, right), unsigned_le(right, &upper)];
            let entry = replay_fact(&premises, claim);
            hints.insert(replay_hint(
                "signedPositive",
                &[right, lower, &upper],
                &entry,
            ));
        }
    }
}

/// A loop starts below its bound when a stronger constant lower bound is on the path.
pub(super) fn replay_constant_lower(path: &[T], claim: &T, hints: &mut BTreeSet<String>) -> bool {
    let T::Br(op, a, c) = claim else { return false };
    if op != "bltu" {
        return false;
    }
    let terms = poly_with(a, false);
    if terms.keys().any(|key| !key.is_empty()) {
        return false;
    }
    let start = *terms.get(&Vec::new()).unwrap_or(&0);
    for fact in path {
        let T::Bnot(compare) = fact else { continue };
        if let T::Br(op, value, lower) = compare.as_ref()
            && op == "bltu"
            && value == c
            && matches!(lower.as_ref(), T::Lit(n) if *n > start)
        {
            let entry = replay_fact(std::slice::from_ref(fact), claim);
            hints.insert(replay_hint(
                "ltOfConstLower",
                &[&lit(start), lower, c],
                &entry,
            ));
            return true;
        }
    }
    false
}

pub(super) fn collect_slt<'a>(term: &'a T, atoms: &mut Vec<&'a T>) {
    match term {
        T::Rop(op, _, _) if op == "slt" => {
            if !atoms.contains(&term) {
                atoms.push(term);
            }
        }
        T::Rop(_, a, c) | T::Br(_, a, c) => {
            collect_slt(a, atoms);
            collect_slt(c, atoms);
        }
        T::Bnot(c) => collect_slt(c, atoms),
        _ => {}
    }
}

/// Replay a branch assembled from set-on-less-than results.
pub(super) fn replay_set_on_less(
    path: &[T],
    claim: &T,
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) {
    let mut atoms = Vec::new();
    collect_slt(claim, &mut atoms);
    let mut decisions = Vec::new();
    for atom in atoms {
        let T::Rop(_, left, right) = atom else {
            continue;
        };
        let mut rewrites = Vec::new();
        let Some((a, a_cap)) = replay_widen_index(path, left, entries, hints, &mut rewrites, 12)
        else {
            continue;
        };
        let Some((c, c_cap)) = replay_widen_index(path, right, entries, hints, &mut rewrites, 12)
        else {
            continue;
        };
        if a_cap >= 1 << 63 || c_cap >= 1 << 63 {
            continue;
        }
        let cmp = T::Br("bltu".into(), b(a), b(c));
        let raw = T::Br("bltu".into(), left.clone(), right.clone());
        let (less, cmp, raw) = if smt_replay_fact(path, &cmp, entries) {
            (true, cmp, raw)
        } else {
            let neg = T::Bnot(b(cmp));
            if !smt_replay_fact(path, &neg, entries) {
                continue;
            }
            (false, neg, T::Bnot(b(raw)))
        };
        if cmp != raw {
            rewrites.push(cmp);
            entries.insert(replay_fact(&rewrites, &raw));
        }
        let left_cap = lit(a_cap);
        let right_cap = lit(c_cap);
        let bit = T::Blit(less);
        let exact = T::Br("beq".into(), b(atom.clone()), b(lit(u64::from(less))));
        let premises = [
            unsigned_le(left, &left_cap),
            unsigned_le(right, &right_cap),
            raw,
        ];
        let entry = replay_fact(&premises, &exact);
        hints.insert(replay_hint(
            "boundedSlt",
            &[left, right, &left_cap, &right_cap, &bit],
            &entry,
        ));
        decisions.push(exact);
    }
    if !decisions.is_empty() {
        entries.insert(replay_fact(&decisions, claim));
    }
}

pub(super) fn replay_pair_end(
    path: &[T],
    index: &T,
    count: &T,
    count_cap: u64,
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) {
    let T::Rop(add_op, offset, doubled) = index else {
        return;
    };
    let T::Rop(mul_op, two, pair) = &**doubled else {
        return;
    };
    if add_op != "add" || **offset != lit(4) || mul_op != "mul" || **two != lit(2) {
        return;
    }
    let next = add((**doubled).clone(), 2);
    let branch = T::Br("blt".into(), b(next), b(count.clone()));
    let even = T::Br(
        "beq".into(),
        b(T::Rop("and".into(), b(count.clone()), b(lit(1)))),
        b(lit(0)),
    );
    for fact in path {
        let T::Br(op, term, cap) = fact else { continue };
        let T::Lit(cap) = **cap else { continue };
        if op != "bltu" || term != pair || cap >= (1 << 62) - 2 || count_cap >= 1 << 63 {
            continue;
        }
        let cap = lit(cap);
        let count_cap = lit(count_cap);
        let premises = [
            fact.clone(),
            unsigned_le(count, &count_cap),
            even.clone(),
            branch.clone(),
        ];
        if premises.iter().all(|p| smt_replay_fact(path, p, entries)) {
            let entry = replay_fact(&premises, &unsigned_le(index, count));
            hints.insert(replay_hint(
                "pairEnd",
                &[pair, count, &cap, &count_cap],
                &entry,
            ));
            for lane in [2, 3] {
                let lane_index = add((**doubled).clone(), lane);
                let goal = T::Br("bltu".into(), b(lane_index), b(count.clone()));
                let entry = replay_fact(&premises, &goal);
                hints.insert(replay_hint(
                    "pairEnd",
                    &[pair, count, &cap, &count_cap],
                    &entry,
                ));
            }
            return;
        }
    }
}

/// The enclosing array end lies below the limit through a known boundary.
pub(super) fn replay_le_chain(path: &[T], start: &T, limit: &T, hints: &mut BTreeSet<String>) {
    let as_le = |fact: &T| match fact {
        T::Bnot(t) => match &**t {
            T::Br(op, upper, lower) if op == "bltu" => Some(((**lower).clone(), (**upper).clone())),
            _ => None,
        },
        _ => None,
    };
    let same = |a: &T, b: &T| a == b || poly_with(a, false) == poly_with(b, false);
    let edges: Vec<_> = path.iter().filter_map(as_le).collect();
    let mut reachable = vec![(start.clone(), Vec::new())];
    let mut head = 0;
    while let Some((middle, witness)) = reachable.get(head).cloned() {
        for (a, c) in &edges {
            if !same(a, &middle) || reachable.iter().any(|(t, _)| same(t, c)) {
                continue;
            }
            let mut witness = witness.clone();
            if head != 0 {
                let premises = [unsigned_le(start, &middle), unsigned_le(&middle, c)];
                let entry = replay_fact(&premises, &unsigned_le(start, c));
                witness.push(replay_hint("leTrans", &[start, &middle, c], &entry));
            }
            if same(c, limit) {
                hints.extend(witness);
                return;
            }
            reachable.push((c.clone(), witness));
        }
        head += 1;
    }
}

/// Factor an address as the start of an array plus a whole number of strides.
pub(super) fn prefix_index(addr: &T, base: &T, stride: &T) -> Option<T> {
    let delta = T::Rop("sub".into(), b(addr.clone()), b(base.clone()));
    let stride_poly = poly_with(stride, false);
    let key = stride_poly.first_key_value()?.0.first()?;
    let mut quotient = Poly::new();
    for (mut factors, coeff) in poly_with(&delta, false) {
        let pos = factors.iter().position(|factor| factor == key)?;
        factors.remove(pos);
        quotient.insert(factors, coeff);
    }
    Some(unpoly(&quotient))
}

pub(super) fn replay_prefix_mono(
    path: &[T],
    goal: &T,
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) {
    let T::Bnot(compare) = goal else { return };
    let T::Br(op, hi, lo) = compare.as_ref() else {
        return;
    };
    if op != "bltu" {
        return;
    }
    let prefix = |base: &T, i: &T, stride: &T| {
        T::Rop(
            "add".into(),
            b(base.clone()),
            b(T::Rop("mul".into(), b(i.clone()), b(stride.clone()))),
        )
    };
    let eq = |a: &T, c| T::Br("beq".into(), b(a.clone()), b(c));
    for (base, length) in regions(path) {
        let T::Rop(mul, n, stride) = &length else {
            continue;
        };
        if mul != "mul" || !matches!(**stride, T::Var(_)) {
            continue;
        }
        let (Some(i), Some(j)) = (
            prefix_index(lo, &base, stride),
            prefix_index(hi, &base, stride),
        ) else {
            continue;
        };
        if i == j {
            continue;
        }
        let Some(n_cap) = rank_cap(path, n, entries, hints) else {
            continue;
        };
        let Some(s_cap) = rank_cap(path, stride, entries, hints) else {
            continue;
        };
        if n_cap.checked_mul(s_cap).is_none() {
            continue;
        }
        let n_bound = lit(n_cap);
        let s_bound = lit(s_cap);
        let premises = [
            eq(lo, prefix(&base, &i, stride)),
            eq(hi, prefix(&base, &j, stride)),
            unsigned_le(&i, &j),
            unsigned_le(&j, n),
            unsigned_le(n, &n_bound),
            unsigned_le(stride, &s_bound),
            unsigned_le(&base, &prefix(&base, n, stride)),
        ];
        if !premises[2..]
            .iter()
            .all(|p| smt_replay_fact(path, p, entries))
        {
            continue;
        }
        entries.extend(premises[..2].iter().map(|p| replay_fact(&[], p)));
        replay_pair_end(path, &j, n, n_cap, entries, hints);
        let constant_part = |term: &T| {
            let mut terms = poly_with(term, false);
            let offset = terms.remove(&Vec::new()).unwrap_or(0);
            (unpoly(&terms), offset)
        };
        let (index, offset) = constant_part(&i);
        let (other, next) = constant_part(&j);
        if index == other
            && offset <= next
            && let Some(cap) = rank_cap(path, &index, entries, hints)
            && cap.checked_add(next).is_some()
        {
            let entry = replay_fact(&[unsigned_le(&index, &lit(cap))], &premises[2]);
            hints.insert(replay_hint(
                "offsetLe",
                &[&index, &lit(offset), &lit(next), &lit(cap)],
                &entry,
            ));
        }
        let entry = replay_fact(&premises, goal);
        hints.insert(replay_hint(
            "prefixMono",
            &[lo, hi, &base, &i, &j, n, stride, &n_bound, &s_bound],
            &entry,
        ));
        return;
    }
}

/// Split a bound on an array prefix into a counter bound and a nonwrapping
/// enclosing interval.
pub(super) fn replay_prefix_end(
    path: &[T],
    goal: &T,
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) -> bool {
    let T::Bnot(compare) = goal else { return false };
    let T::Br(op, limit, addr) = &**compare else {
        return false;
    };
    if op != "bltu" {
        return false;
    }
    let le = unsigned_le;
    for (base, length) in regions(path) {
        let T::Rop(mul, n, stride) = &length else {
            continue;
        };
        let T::Var(_) = &**stride else { continue };
        if mul != "mul" {
            continue;
        }
        let Some(i) = prefix_index(addr, &base, stride) else {
            continue;
        };
        let Some(n_cap) = rank_cap(path, n, entries, hints) else {
            continue;
        };
        let Some(s_cap) = rank_cap(path, stride, entries, hints) else {
            continue;
        };
        if n_cap.checked_mul(s_cap).is_none() {
            continue;
        }
        let count_cap = n_cap;
        let n_cap = lit(n_cap);
        let s_cap = lit(s_cap);
        let finish = T::Rop("add".into(), b(base.clone()), b(length.clone()));
        let prefix = T::Rop(
            "add".into(),
            b(base.clone()),
            b(T::Rop("mul".into(), b(i.clone()), stride.clone())),
        );
        let equal = T::Br("beq".into(), addr.clone(), b(prefix));
        let premises = [
            equal.clone(),
            le(&i, n),
            le(n, &n_cap),
            le(stride, &s_cap),
            le(&base, &finish),
            le(&finish, limit),
        ];
        if !premises[1..]
            .iter()
            .all(|p| smt_replay_fact(path, p, entries))
        {
            continue;
        }
        entries.insert(replay_fact(&[], &equal));
        replay_pair_end(path, &i, n, count_cap, entries, hints);
        replay_le_chain(path, &finish, limit, hints);
        let entry = replay_fact(&premises, &le(addr, limit));
        hints.insert(replay_hint(
            "prefixEnd",
            &[addr, &base, &i, n, stride, limit, &n_cap, &s_cap],
            &entry,
        ));
        return true;
    }
    false
}

/// Match a signed-array invariant instance and check the footprint of every
/// intervening store and packing map. Array preservation is reported separately
/// from TabN, since it requires the quantified entry invariant.
pub(super) fn replay_array_use(
    ranges: &[[T; 4]],
    state: &St8,
    path: &[T],
    goal: &T,
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) -> Option<String> {
    let T::Bnot(compare) = goal else { return None };
    let T::Br(op, l, r) = &**compare else {
        return None;
    };
    if op != "blt" {
        return None;
    }
    let (read, bound, is_lower) = if matches!(**l, T::Ld(..)) {
        (l.as_ref(), r.as_ref(), true)
    } else {
        (r.as_ref(), l.as_ref(), false)
    };
    let T::Ld(op, mem, address) = read else {
        return None;
    };
    if op != "lw" {
        return None;
    }
    let ge = |a: T, c: T| T::Br("bgeu".into(), b(a), b(c));
    for [base, count, lower, upper] in ranges {
        if (is_lower && bound != lower) || (!is_lower && bound != upper) {
            continue;
        }
        let size = T::Rop("mul".into(), b(lit(4)), b(count.clone()));
        let end = T::Rop("add".into(), b(base.clone()), b(size));
        let read_end = add((**address).clone(), 4);
        let offset = T::Rop("sub".into(), address.clone(), b(base.clone()));
        let aligned = T::Rop("and".into(), b(offset.clone()), b(lit(3)));
        let checks = [
            ge((**address).clone(), base.clone()),
            ge(read_end.clone(), (**address).clone()),
            ge(end.clone(), read_end),
            ge(end.clone(), base.clone()),
            ge(lit(u64::MAX / 4), count.clone()),
            T::Br("beq".into(), b(aligned), b(lit(0))),
        ];
        if !checks.iter().all(|c| smt_replay_fact(path, c, entries)) {
            continue;
        }
        let mut quotient = poly_with(&offset, false);
        let index = if quotient.values().all(|c| c % 4 == 0) {
            quotient.values_mut().for_each(|c| *c /= 4);
            unpoly(&quotient)
        } else {
            T::Sh("srli".into(), b(offset), 2)
        };
        let cell = T::Rop(
            "add".into(),
            b(base.clone()),
            b(T::Rop("mul".into(), b(lit(4)), b(index.clone()))),
        );
        let match_address = T::Br("beq".into(), address.clone(), b(cell));
        let in_range = T::Br("bltu".into(), b(index.clone()), b(count.clone()));
        if ![match_address, in_range]
            .iter()
            .all(|p| smt_replay_fact(path, p, entries))
        {
            continue;
        }
        // A conservative whole-array frame is sufficient for all its indices.
        let mut current = mem.as_ref();
        loop {
            let outside = match current {
                T::Mvar(1) => {
                    return Some(format!(
                        "({}, {}, {}, {}, {})",
                        crate::certificate::lean(base),
                        crate::certificate::lean(count),
                        crate::certificate::lean(address),
                        crate::certificate::lean(&index),
                        crate::certificate::lean(goal),
                    ));
                }
                T::Mvar(id) => {
                    let frame = state
                        .map_frames
                        .iter()
                        .rev()
                        .find(|frame| frame.fresh == *id)?;
                    replay_indexed_span(path, (address, 4), (&frame.base, 1), entries, hints);
                    current = &frame.before;
                    (frame.base.clone(), frame.size.clone())
                }
                T::St(width, before, a, _) => {
                    current = before;
                    ((**a).clone(), lit(*width))
                }
                _ => break,
            };
            let before = ge(outside.0.clone(), end.clone());
            let write_end = T::Rop("add".into(), b(outside.0.clone()), b(outside.1));
            let after = ge(base.clone(), write_end.clone());
            let no_wrap = ge(write_end, outside.0);
            if !smt_replay_fact(path, &no_wrap, entries)
                || !(smt_replay_fact(path, &before, entries)
                    || smt_replay_fact(path, &after, entries))
            {
                break;
            }
        }
    }
    None
}

/// The values of the block's cells at the explored ends, and with `Output::Replay` the replay
/// certificate (the rows the Lean check reads) of the exploration in `cx`.
pub(super) fn values(
    cx: Ctx<'_>,
    ro: &Reorder,
    side: usize,
    start: Start,
    output: Output,
) -> Result<String, String> {
    let Start {
        state: start0,
        facts: facts0,
        nstart,
    } = start;
    let fetch = cx.fetch;
    if cx.unproved_contract_pre {
        return Err("cannot emit values with unproved contract preconditions".into());
    }
    if cx.out.is_empty() {
        return Err("no explored visits".into());
    }
    let mut ends = Vec::new();
    for end in &cx.out {
        let (state, facts) = end
            .state
            .as_ref()
            .filter(|_| [ro.head[side], ro.exit[side]].contains(&end.pc))
            .ok_or_else(|| format!("incomplete visit at {:#x}: {}", end.pc, end.end))?;
        ends.push((state, facts));
    }
    part::replay_reads(|replay| {
        let mut replay = replay.borrow_mut();
        if replay.is_none() && matches!(output, Output::Replay) {
            *replay = Some(ReadReplay::default());
        }
    });
    let mut values = Vec::new();
    // the replay's load resolution (`load`, `replay_gap`) reads the path from the context's `facts`
    let replaying = matches!(output, Output::Replay);
    for cell in &ro.cells[side] {
        if sound() || replaying {
            part::facts(|current| current.replace(facts0.clone()));
        }
        let addr = cell_at(cell, &start0);
        let paths: Vec<_> = ends
            .iter()
            .map(|(state, facts)| {
                if sound() || replaying {
                    part::facts(|current| current.replace(facts.to_vec()));
                }
                (cell_val(&state.mem, &addr, facts), facts[nstart..].to_vec())
            })
            .collect();
        let value =
            merge(&paths, true).ok_or("cannot express a single value term for all visit ends")?;
        values.push(crate::certificate::lean(&rw_facts(
            &fold_k(&value),
            &facts0,
        )));
    }
    let values = format!("[{}]", values.join(", "));
    if !matches!(output, Output::Replay) {
        return Ok(format!("{values}\n"));
    }
    let mut entries = cx.replay_facts;
    let mut array_uses = BTreeSet::new();
    let mut rank_checks = cx.replay_hints;
    let rank = ro.rank[side].as_ref().ok_or("missing rank")?;
    let count = ro.count[side].as_ref().ok_or("missing count")?;
    let empty = BTreeMap::new();
    part::facts(|current| current.replace(facts0.clone()));
    let next_rank = add(at(rank, &start0, &empty), 1);
    let initial_count = at(count, &start0, &empty);
    let cells: Vec<T> = ro.cells[side]
        .iter()
        .map(|cell| cell_at(cell, &start0))
        .collect();
    let mut end_checks = Vec::with_capacity(ends.len());
    for (end, (state, path)) in cx.out.iter().zip(&ends) {
        part::facts(|current| current.replace(path.to_vec()));
        let (rank_goals, cut_goals) = if end.pc == ro.exit[side] {
            (
                vec![T::Br(
                    "beq".into(),
                    b(next_rank.clone()),
                    b(initial_count.clone()),
                )],
                Vec::new(),
            )
        } else {
            let pins = pin(&ro.regs[side], &ro.slots[side], state, path);
            let new_rank = at(rank, state, &pins);
            (
                vec![
                    T::Br("beq".into(), b(new_rank.clone()), b(next_rank.clone())),
                    T::Br("bltu".into(), b(new_rank), b(initial_count.clone())),
                    T::Br(
                        "beq".into(),
                        b(at(count, state, &pins)),
                        b(initial_count.clone()),
                    ),
                ],
                head_obligations(ro, side, state, &pins),
            )
        };
        let (below, above) = ro.wzone[side].unwrap_or((0, ro.zone_hi));
        let mut stores = Vec::new();
        let mut mem = &state.mem;
        while let T::St(width, previous, addr, _) = mem {
            let (base, offset) = split(addr);
            let in_zone = base == T::Var(2)
                && below.checked_add(above).is_some_and(|size| {
                    offset
                        .wrapping_add(below)
                        .checked_add(*width)
                        .is_some_and(|end| end <= size)
                });
            if !in_zone {
                for byte in 0..*width {
                    let address = add(addr.as_ref().clone(), byte);
                    let mut equalities = cells
                        .iter()
                        .map(|cell| T::Br("beq".into(), b(address.clone()), b(cell.clone())));
                    if let Some(equality) = equalities.find(|goal| {
                        replay_address_eq(path, goal, &mut entries, &mut rank_checks)
                            || smt_replay_fact(path, goal, &mut entries)
                    }) {
                        stores.push(equality);
                    } else {
                        eprintln!(
                            "{:#x}: unresolved terminal store: {}",
                            end.pc,
                            show(&address, &cx.names)
                        );
                    }
                }
            }
            mem = previous;
        }
        for frame in &state.map_frames {
            if let Some(bound) = replay_map_zone(path, frame, above, &mut entries, &mut rank_checks)
            {
                stores.push(bound);
            } else {
                eprintln!("{:#x}: unresolved terminal map zone", end.pc);
            }
        }
        let end_goals = |goals: &[T]| {
            goals
                .iter()
                .map(crate::certificate::lean)
                .collect::<Vec<_>>()
                .join(", ")
        };
        end_checks.push(format!(
            "({:#x}#64, {}, [{}], [{}], [{}])",
            end.pc,
            replay_path(path),
            end_goals(&rank_goals),
            end_goals(&cut_goals),
            end_goals(&stores),
        ));
        for (is_rank, goal) in rank_goals
            .into_iter()
            .map(|g| (true, g))
            .chain(cut_goals.into_iter().map(|g| (false, g)))
        {
            let premises = relevant(path, &goal);
            // a nonlinear rank goal: the structural rules first (the solver times out on
            // these and they are what certifies them then)
            if is_rank && nonlinear(&goal) {
                if let Some(array_use) = replay_array_use(
                    &ro.signed_word_ranges[side],
                    state,
                    path,
                    &goal,
                    &mut entries,
                    &mut rank_checks,
                ) {
                    array_uses.insert(array_use);
                    continue;
                }
                if replay_rank_facts(&premises, &goal, &mut entries, &mut rank_checks)
                    || replay_rank_bound(&premises, &goal, &mut entries, &mut rank_checks)
                {
                    continue;
                }
            }
            let result = sat(&premises, &T::Bnot(b(goal.clone())));
            if let result @ (Some(true) | None) = result {
                if let Some(array_use) = replay_array_use(
                    &ro.signed_word_ranges[side],
                    state,
                    path,
                    &goal,
                    &mut entries,
                    &mut rank_checks,
                ) {
                    array_uses.insert(array_use);
                    continue;
                }
                if result.is_none()
                    && (replay_rank_facts(&premises, &goal, &mut entries, &mut rank_checks)
                        || replay_rank_bound(&premises, &goal, &mut entries, &mut rank_checks))
                {
                    continue;
                }
                let reason = if result == Some(true) {
                    "satisfiable negation"
                } else {
                    "SMT returned unknown"
                };
                return Err(format!(
                    "unproved replay fact at {:#x} ({reason}): {}",
                    end.pc,
                    text(&goal, &cx.names, 0)
                ));
            }
            replay_difference(&premises, &goal, &mut rank_checks);
            if !is_rank && matches!(&goal, T::Br(op, _, _) if op == "beq") {
                replay_address_eq(path, &goal, &mut entries, &mut rank_checks);
            }
            entries.insert(replay_smt_fact(&premises, &goal));
            if is_rank {
                match &goal {
                    T::Br(op, a, c)
                        if op == "beq" && poly_with(a, false) != poly_with(c, false) =>
                    {
                        replay_rank_facts(&premises, &goal, &mut entries, &mut rank_checks);
                    }
                    T::Br(op, _, _) if op == "bltu" => {
                        replay_rank_bound(&premises, &goal, &mut entries, &mut rank_checks);
                    }
                    _ => {}
                }
            }
        }
    }
    let exits = cx
        .out
        .iter()
        .map(|end| format!("{:#x}#64", end.pc))
        .collect::<Vec<_>>();
    if let Some(reads) = part::replay_reads(|replay| replay.take()) {
        entries.extend(reads.facts);
        rank_checks.extend(reads.hints);
    }
    let mut sums = Vec::new();
    let mut maps = Vec::new();
    let mut map_checks = Vec::new();
    let mut transitions = Vec::new();
    for sum in &cx.sums {
        let (facts, step) = loop_update_facts(fetch, sum)
            .map_err(|reason| format!("inner loop at {:#x}: {reason}", sum.head))?;
        let updates = if sum.map { &mut maps } else { &mut sums };
        updates.push(format!("({:#x}#64, [{}])", sum.head, facts.join(", ")));
        if sum.map {
            let reads = map_read_checks(sum)
                .map_err(|reason| format!("map at {:#x}: {reason}", sum.head))?;
            map_checks.push(format!("({:#x}#64, [{}])", sum.head, reads.join(", ")));
        }
        transitions.push(format!("({:#x}#64, [{}])", sum.head, step.join(", ")));
    }
    Ok(format!(
        "def replayExits : List Word := [{}]\ndef replayEndGroups : List (Word × Path × List Tm × List Tm × List Tm) := [{}]\ndef replayEndChecks : List (Word × Path × List Tm) := replayEndGroups.map fun (pc, path, ranks, cut, stores) => (pc, path, ranks ++ cut ++ stores)\ndef replayBranchChecks : List (Word × Path × Tm) := [{}]\ndef replayFacts : TabN := [{}]\ndef replayArrayUses : List (Tm × Tm × Tm × Tm × Tm) := [{}]\ndef replayRankChecks : List (Hint × (Path × Tm × Bool)) := [{}]\ndef replaySumUpdates : List (Word × TabN) := [{}]\ndef replayMapUpdates : List (Word × TabN) := [{}]\ndef replayMapChecks : List (Word × TabN) := [{}]\ndef replaySumTransitions : List (Word × TabN) := [{}]\ndef replayWord32 : List Tm := [{}]\ndef replayCalls : List (Word × Path × Tm × Tm × Tm) := [{}]\ndef replayCallEntries : List (Nat × NoCompiler.Rel.Side × Path) := [{}]\ndef replayJumpEntries : List (Nat × NoCompiler.Rel.Side × Path) := [{}]\ndef replayValues : List Tm := {values}\ndef replayGapRows : List GapRow := [{}]\n",
        exits.join(", "),
        end_checks.join(", "),
        cx.replay_branches
            .into_iter()
            .collect::<Vec<_>>()
            .join(", "),
        entries.into_iter().collect::<Vec<_>>().join(", "),
        array_uses.into_iter().collect::<Vec<_>>().join(", "),
        rank_checks.into_iter().collect::<Vec<_>>().join(", "),
        sums.join(", "),
        maps.join(", "),
        map_checks.join(", "),
        transitions.join(", "),
        cx.replay_word32.into_iter().collect::<Vec<_>>().join(", "),
        cx.replay_calls.into_iter().collect::<Vec<_>>().join(", "),
        cx.replay_call_entries
            .into_iter()
            .collect::<Vec<_>>()
            .join(", "),
        cx.replay_jump_entries
            .into_iter()
            .collect::<Vec<_>>()
            .join(", "),
        part::replay_gaps(|g| g.take())
            .into_iter()
            .collect::<Vec<_>>()
            .join(", ")
    ))
}
