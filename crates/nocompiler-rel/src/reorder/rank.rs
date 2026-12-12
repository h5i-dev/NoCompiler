//! Replay rows for the rank and index bounds of the block's cells.

use super::*;

/// Prove the counter boundary equalities before expanding a mixed-radix rank.
/// The resulting table still needs an independent Lean check for each entry.
pub(super) fn replay_rank_facts(
    path: &[T],
    goal: &T,
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) -> bool {
    let T::Br(eq, lhs, rhs) = goal else {
        return false;
    };
    if eq != "beq" {
        return false;
    }
    let linear: Vec<T> = path
        .iter()
        .filter(|term| {
            let mut loads = Vec::new();
            collect_addrs(term, &mut loads);
            loads.is_empty() && !nonlinear(term)
        })
        .cloned()
        .collect();
    let mut candidates = Vec::new();
    word_additions(goal, &mut candidates);
    let mut rhs_atoms = Vec::new();
    atoms_of(rhs, &mut rhs_atoms);
    for fact in &linear {
        let (sum, bound) = match fact {
            T::Br(op, sum, bound) if matches!(op.as_str(), "beq" | "bge" | "bgeu") => (sum, bound),
            T::Bnot(t) => match &**t {
                T::Br(op, sum, bound) if op == "blt" || op == "bltu" => (sum, bound),
                _ => continue,
            },
            _ => continue,
        };
        let ring = poly_with(sum, false);
        for (atom, coeff) in &ring {
            let [key] = atom.as_slice() else {
                continue;
            };
            let Some(var @ T::Var(_)) = part::atoms(|a| a.borrow().get(key).cloned()) else {
                continue;
            };
            if rhs_atoms.contains(key) {
                continue;
            }
            let target = match (fact, *coeff) {
                (T::Br(op, _, _), 1 | u64::MAX) if op == "beq" => {
                    let mut rest = ring.clone();
                    rest.remove(atom);
                    let other = b(unpoly(&rest));
                    let (a, c) = if *coeff == 1 {
                        (bound.clone(), other)
                    } else {
                        (other, bound.clone())
                    };
                    T::Rop("sub".into(), a, c)
                }
                (_, 2) if ring.len() == 2 && ring.get(&Vec::new()) == Some(&2) => {
                    let half = T::Rwop("srlw".into(), bound.clone(), b(lit(1)));
                    T::Rop("sub".into(), b(half), b(lit(1)))
                }
                _ => continue,
            };
            candidates.push(T::Br("beq".into(), b(var), b(target)));
        }
        let (counter, step) = match &**sum {
            T::Rop(op, counter, step) if op == "add" => (counter, step),
            T::Rwop(op, counter, step) if op == "addw" => (counter, step),
            _ => continue,
        };
        if !matches!(**counter, T::Var(_)) || **step != lit(1) {
            continue;
        }
        let claim = T::Br(
            "beq".into(),
            counter.clone(),
            b(T::Rop("sub".into(), bound.clone(), step.clone())),
        );
        if !candidates.contains(&claim) {
            candidates.push(claim);
        }
    }
    let mut rewrites = Vec::new();
    for claim in candidates {
        if let T::Br(_, word, _) = &claim
            && matches!(word.as_ref(), T::Rwop(..))
            && replay_widen_index(path, word, entries, hints, &mut rewrites, 12).is_some()
        {
            continue;
        }
        let premises = relevant(&linear, &claim);
        if sat(&premises, &T::Bnot(b(claim.clone()))) == Some(false) {
            entries.insert(replay_smt_fact(&premises, &claim));
            replay_difference(&premises, &claim, hints);
            replay_last_word_index(path, &claim, entries, hints);
            replay_last_pair(path, &claim, entries, hints);
            rewrites.push(claim);
        }
    }
    // Constant bindings and the checked boundary equations suffice for the
    // ring identity, with every other operation treated as an opaque word.
    rewrites.extend(linear.into_iter().filter(
        |t| matches!(t, T::Br(op, l, r) if op == "beq" && matches!(**l,T::Var(_)) && matches!(**r,T::Lit(_))),
    ));
    if poly_with(&rw_facts_n(lhs, &rewrites, 6, false), false)
        != poly_with(&rw_facts_n(rhs, &rewrites, 6, false), false)
    {
        return false;
    }
    entries.insert(replay_fact(&rewrites, goal));
    true
}

pub(super) fn replay_last_word_index(
    path: &[T],
    claim: &T,
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) {
    let T::Br(eq, index, right) = claim else {
        return;
    };
    let T::Rop(sub, count, one) = right.as_ref() else {
        return;
    };
    if eq != "beq" || sub != "sub" || **one != lit(1) {
        return;
    }
    let inside = T::Br("bltu".into(), index.clone(), count.clone());
    let step = T::Rwop("addw".into(), index.clone(), one.clone());
    let ended = T::Br("bge".into(), b(step), count.clone());
    if !path.contains(&inside) || !path.contains(&ended) {
        return;
    }
    if let Some(cap) = rank_cap(path, count, entries, hints)
        && cap < 1 << 31
    {
        let cap = lit(cap);
        let entry = replay_fact(&[inside, unsigned_le(count, &cap), ended], claim);
        hints.insert(replay_hint("lastWordIndex", &[index, count, &cap], &entry));
    }
}

pub(super) fn replay_last_pair(
    path: &[T],
    claim: &T,
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) {
    let T::Br(eq, index, right) = claim else {
        return;
    };
    let T::Rop(sub, half, one) = right.as_ref() else {
        return;
    };
    let T::Rwop(shift, count, amount) = half.as_ref() else {
        return;
    };
    if eq != "beq" || sub != "sub" || shift != "srlw" || **one != lit(1) || **amount != lit(1) {
        return;
    }
    let Some(index_cap) = strict_cap(path, index) else {
        return;
    };
    let Some(count_cap) = rank_cap(path, count, entries, hints) else {
        return;
    };
    if index_cap >= (1 << 62) - 1 || count_cap >= 1 << 31 {
        return;
    }
    let doubled = T::Rop("mul".into(), b(lit(2)), index.clone());
    let index_cap = lit(index_cap);
    let count_cap = lit(count_cap);
    let premises = [
        T::Br("bltu".into(), index.clone(), b(index_cap.clone())),
        unsigned_le(count, &count_cap),
        T::Br(
            "beq".into(),
            b(T::Rop("and".into(), count.clone(), b(lit(1)))),
            b(lit(0)),
        ),
        T::Br("bltu".into(), b(add(doubled.clone(), 1)), count.clone()),
        T::Br("bge".into(), b(add(doubled, 2)), count.clone()),
    ];
    if premises
        .iter()
        .all(|fact| smt_replay_fact(path, fact, entries))
    {
        let entry = replay_fact(&premises, claim);
        hints.insert(replay_hint(
            "pairLast",
            &[index, count, &index_cap, &count_cap],
            &entry,
        ));
    }
}

pub(super) fn replay_difference(path: &[T], claim: &T, hints: &mut BTreeSet<String>) {
    let T::Br(op, left, right) = claim else {
        return;
    };
    if op != "beq" {
        return;
    }
    let difference =
        |a: &T, c: &T| poly_with(&T::Rop("sub".into(), b(a.clone()), b(c.clone())), false);
    let target = difference(left, right);
    for premise in path {
        let T::Br(op, a, c) = premise else { continue };
        if op != "beq" {
            continue;
        }
        let (a, c) = if difference(a, c) == target {
            (a, c)
        } else if difference(c, a) == target {
            (c, a)
        } else {
            continue;
        };
        let equality = T::Br("beq".into(), a.clone(), c.clone());
        let entry = replay_fact(&[equality], claim);
        hints.insert(replay_hint("diffEq", &[a, c, left, right], &entry));
        return;
    }
}

/// Compare row-major indices by checking digit bounds and the product's
/// no-wrap bounds separately, instead of bit-blasting the whole comparison.
pub(super) fn replay_rank_bound(
    path: &[T],
    goal: &T,
    entries: &mut BTreeSet<String>,
    checks: &mut BTreeSet<String>,
) -> bool {
    let T::Br(op, a, n) = goal else {
        return false;
    };
    if op != "bltu" {
        return false;
    }
    let rewrites: Vec<T> = path
        .iter()
        .filter(|f| {
            matches!(f, T::Br(op, l, r) if op == "beq" &&
            matches!(**l, T::Var(_)) &&
            (matches!(**r, T::Lit(_)) || matches!(&**r, T::Rop(product, _, _) if product == "mul")))
        })
        .cloned()
        .collect();
    let index = simplify_rank(rw_facts_n(a, &rewrites, 6, false));
    let count = simplify_rank(rw_facts_n(n, &rewrites, 6, false));
    let simplified = T::Br("bltu".into(), b(index), b(count));
    let linear: Vec<T> = path
        .iter()
        .filter(|f| {
            let mut reads = Vec::new();
            collect_addrs(f, &mut reads);
            reads.is_empty() && !nonlinear(f)
        })
        .cloned()
        .collect();
    if !row_major_bound(&linear, &rewrites, &simplified, entries, checks) {
        return false;
    }
    let mut rewrite = rewrites;
    rewrite.push(simplified);
    entries.insert(replay_fact(&rewrite, goal));
    true
}

pub(super) fn simplify_rank(term: T) -> T {
    let T::Rop(op, a, c) = term else { return term };
    let (a, c) = (simplify_rank(*a), simplify_rank(*c));
    match (op.as_str(), &a, &c) {
        ("mul", T::Lit(0), _) | ("mul", _, T::Lit(0)) => lit(0),
        ("add", T::Lit(0), _) => c,
        ("add" | "sub", _, T::Lit(0)) => a,
        ("sub", T::Rop(add, x, y), z) if add == "add" => {
            let delta = T::Rop("sub".into(), y.clone(), b(z.clone()));
            let digit = unpoly(&poly_with(&delta, false));
            if digit == lit(0) {
                (**x).clone()
            } else {
                T::Rop("add".into(), x.clone(), b(digit))
            }
        }
        _ => T::Rop(op, b(a), b(c)),
    }
}

pub(super) fn row_major_bound(
    path: &[T],
    aliases: &[T],
    goal: &T,
    entries: &mut BTreeSet<String>,
    checks: &mut BTreeSet<String>,
) -> bool {
    let T::Br(_, index, count) = goal else {
        return false;
    };
    if let T::Rop(mul, major_count, radix) = &**count
        && mul == "mul"
    {
        let zero = lit(0);
        let (product, digit) = match &**index {
            T::Rop(op, product, digit) if op == "add" => (&**product, &**digit),
            product => (product, &zero),
        };
        if let T::Rop(op, major, width) = product
            && op == "mul"
            && width == radix
        {
            let major_lt = T::Br("bltu".into(), major.clone(), major_count.clone());
            let digit_lt = T::Br("bltu".into(), b(digit.clone()), radix.clone());
            let Some(major_cap) = rank_cap(path, major_count, entries, checks) else {
                return false;
            };
            let Some(radix_cap) = rank_cap(path, radix, entries, checks) else {
                return false;
            };
            if major_cap.checked_mul(radix_cap).is_none()
                || !row_major_bound(path, aliases, &major_lt, entries, checks)
                || !(replay_doubled_bound(path, digit, radix, checks)
                    || replay_digit_lt(path, &digit_lt, entries, checks)
                    || rank_bound_fact(path, aliases, &digit_lt, entries, checks))
            {
                return false;
            }
            let major_cap = lit(major_cap);
            let radix_cap = lit(radix_cap);
            let major_bound = T::Br("bgeu".into(), b(major_cap.clone()), major_count.clone());
            let radix_bound = T::Br("bgeu".into(), b(radix_cap.clone()), radix.clone());
            let entry = replay_fact(&[major_lt, digit_lt, major_bound, radix_bound], goal);
            checks.insert(replay_hint(
                "rowMajor",
                &[major, major_count, digit, radix, &major_cap, &radix_cap],
                &entry,
            ));
            entries.insert(entry);
            return true;
        }
    }
    if let T::Br(op, left, right) = goal
        && op == "bltu"
    {
        for fact in path {
            let T::Br(op, a, middle) = fact else {
                continue;
            };
            if op != "bltu" || a != left || middle == right {
                continue;
            }
            let equal = T::Br("beq".into(), middle.clone(), right.clone());
            if path.iter().any(|e| {
                matches!(e, T::Br(op, x, y) if op == "beq" &&
                    ((x == middle && y == right) || (x == right && y == middle)))
            }) {
                let entry = replay_fact(&[fact.clone(), equal], goal);
                checks.insert(replay_hint("ltRightEq", &[left, middle, right], &entry));
                entries.insert(entry);
                return true;
            }
        }
    }
    replay_digit_lt(path, goal, entries, checks)
        || rank_bound_fact(path, aliases, goal, entries, checks)
}

pub(super) fn replay_digit_lt(
    path: &[T],
    goal: &T,
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) -> bool {
    let T::Br(op, a, c) = goal else { return false };
    if op != "bltu" {
        return false;
    }
    if matches!(a.as_ref(), T::Lit(_)) && replay_constant_lower(path, goal, hints) {
        return true;
    }
    if **a == lit(0)
        && let Some((index, inside)) = path.iter().find_map(|fact| match fact {
            T::Br(op, index, count) if op == "bltu" && count == c => Some((index, fact)),
            _ => None,
        })
    {
        let entry = replay_fact(std::slice::from_ref(inside), goal);
        hints.insert(replay_hint("zeroLtUpper", &[index, c], &entry));
        return true;
    }
    if let T::Rwop(shift, count, amount) = c.as_ref()
        && shift == "srlw"
        && **amount == lit(1)
        && replay_half_index(path, a, count, goal, entries, hints)
    {
        return true;
    }
    if let T::Rop(add, x, y) = a.as_ref()
        && add == "add"
        && (**x == lit(1) || **y == lit(1))
    {
        let index = if **x == lit(1) { y } else { x };
        let inside = T::Br("bltu".into(), index.clone(), c.clone());
        let apart = T::Bnot(b(T::Br("beq".into(), a.clone(), c.clone())));
        let difference = |lhs: &T, rhs: &T| {
            poly_with(&T::Rop("sub".into(), b(lhs.clone()), b(rhs.clone())), false)
        };
        let forward = difference(a, c);
        let backward = difference(c, a);
        let witness = path.iter().find(|fact| {
            let T::Bnot(test) = fact else { return false };
            let T::Br(op, lhs, rhs) = test.as_ref() else {
                return false;
            };
            if op != "beq" {
                return false;
            }
            let actual = difference(lhs, rhs);
            actual == forward || actual == backward
        });
        if path.contains(&inside)
            && let Some(witness) = witness
        {
            if witness != &apart {
                entries.insert(replay_fact(std::slice::from_ref(witness), &apart));
            }
            let entry = replay_fact(&[inside, apart], goal);
            hints.insert(replay_hint("nextIndexLt", &[index, c], &entry));
            return true;
        }
    }
    let signed = T::Br("blt".into(), a.clone(), c.clone());
    let negated_ge = T::Bnot(b(T::Br("bge".into(), a.clone(), c.clone())));
    if !path.contains(&signed) && !path.contains(&negated_ge) {
        return false;
    }
    let Some((_, a_cap)) = replay_widen_index(path, a, entries, hints, &mut Vec::new(), 8) else {
        return false;
    };
    let Some(c_cap) = rank_cap(path, c, entries, hints) else {
        return false;
    };
    if a_cap >= 1 << 63 || c_cap >= 1 << 63 {
        return false;
    }
    let a_cap = lit(a_cap);
    let c_cap = lit(c_cap);
    let entry = replay_fact(
        &[unsigned_le(a, &a_cap), unsigned_le(c, &c_cap), signed],
        goal,
    );
    hints.insert(replay_hint(
        "signedLtToUnsigned",
        &[a, c, &a_cap, &c_cap],
        &entry,
    ));
    true
}

/// Check the pair index against the logical word shift of its channel count.
pub(super) fn replay_half_index(
    path: &[T],
    digit: &T,
    count: &T,
    goal: &T,
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) -> bool {
    let (index, step) = match digit {
        T::Rop(op, a, c) if op == "add" && **a == lit(1) => (c.as_ref(), 1),
        T::Rop(op, a, c) if op == "add" && **c == lit(1) => (a.as_ref(), 1),
        _ => (digit, 0),
    };
    let Some(index_cap) = strict_cap(path, index).filter(|cap| *cap <= (u64::MAX - 3) / 2) else {
        return false;
    };
    let Some(count_cap) = rank_cap(path, count, entries, hints).filter(|cap| *cap < 1 << 31) else {
        return false;
    };
    let doubled = T::Rop("mul".into(), b(lit(2)), b(index.clone()));
    let odd = T::Br(
        "bltu".into(),
        b(add(doubled.clone(), 2 * step + 1)),
        b(count.clone()),
    );
    if !smt_replay_fact(path, &odd, entries) {
        return false;
    }
    if step == 1 {
        replay_pair_end(path, &add(doubled, 4), count, count_cap, entries, hints);
    }
    let index_cap = lit(index_cap);
    let count_cap = lit(count_cap);
    let premises = [
        T::Br("bltu".into(), b(index.clone()), b(index_cap.clone())),
        unsigned_le(count, &count_cap),
        odd,
    ];
    let entry = replay_fact(&premises, goal);
    hints.insert(replay_hint(
        "halfIndex",
        &[index, count, &index_cap, &count_cap, &lit(step)],
        &entry,
    ));
    true
}

pub(super) fn replay_doubled_bound(
    path: &[T],
    digit: &T,
    limit: &T,
    checks: &mut BTreeSet<String>,
) -> bool {
    let T::Rop(mul, scale, index) = digit else {
        return false;
    };
    if mul != "mul" || **scale != lit(2) {
        return false;
    }
    let Some(cap) = strict_cap(path, index).filter(|cap| *cap <= 1 << 63) else {
        return false;
    };
    let cap = lit(cap);
    let less = |left: T, right: &T| T::Br("bltu".into(), b(left), b(right.clone()));
    let odd = less(add(digit.clone(), 1), limit);
    if !path.contains(&odd) {
        return false;
    }
    let entry = replay_fact(
        &[less(*index.clone(), &cap), odd],
        &less(digit.clone(), limit),
    );
    checks.insert(replay_hint("doubleLt", &[index, limit, &cap], &entry));
    true
}

pub(super) fn rank_bound_fact(
    path: &[T],
    aliases: &[T],
    goal: &T,
    entries: &mut BTreeSet<String>,
    checks: &mut BTreeSet<String>,
) -> bool {
    let reverse: Vec<T> = aliases
        .iter()
        .filter_map(|alias| match alias {
            T::Br(op, a, c) if !matches!(**c, T::Lit(_)) => {
                Some(T::Br(op.clone(), c.clone(), a.clone()))
            }
            _ => None,
        })
        .collect();
    let simplified = rw_facts_n(goal, &reverse, 6, false);
    if !replay_digit_lt(path, &simplified, entries, checks)
        && !smt_replay_fact(path, &simplified, entries)
    {
        eprintln!(
            "rank comparison after boundary normalization: {}",
            text(&simplified, &BTreeMap::new(), 0)
        );
        return false;
    }
    if simplified != *goal {
        let mut premises = aliases.to_vec();
        premises.push(simplified);
        entries.insert(replay_fact(&premises, goal));
    }
    true
}

pub(super) fn rank_cap(
    path: &[T],
    term: &T,
    entries: &mut BTreeSet<String>,
    checks: &mut BTreeSet<String>,
) -> Option<u64> {
    match term {
        T::Rwop(op, count, shift) if op == "srlw" && **shift == lit(1) => {
            let bound = rank_cap(path, count, entries, checks)?;
            if bound >= 1 << 31 {
                return None;
            }
            let cap = lit(bound);
            let entry = replay_fact(
                &[unsigned_le(count, &cap)],
                &unsigned_le(term, &lit(bound / 2)),
            );
            checks.insert(replay_hint("halfUpper", &[count, &cap], &entry));
            Some(bound / 2)
        }
        T::Rop(op, a, c) if op == "mul" => {
            let a_cap = rank_cap(path, a, entries, checks)?;
            let c_cap = rank_cap(path, c, entries, checks)?;
            let cap = a_cap.checked_mul(c_cap)?;
            let premises = [
                T::Br("bgeu".into(), b(lit(a_cap)), a.clone()),
                T::Br("bgeu".into(), b(lit(c_cap)), c.clone()),
            ];
            let goal = T::Br("bgeu".into(), b(lit(cap)), b(term.clone()));
            let entry = replay_fact(&premises, &goal);
            checks.insert(replay_hint(
                "mulBound",
                &[a, c, &lit(a_cap), &lit(c_cap)],
                &entry,
            ));
            entries.insert(entry);
            Some(cap)
        }
        T::Lit(value) => {
            let goal = T::Br("bgeu".into(), b(lit(*value)), b(term.clone()));
            entries.insert(replay_fact(&[], &goal));
            Some(*value)
        }
        _ => {
            let cap = path
                .iter()
                .filter_map(|fact| match fact {
                    T::Bnot(t) => match t.as_ref() {
                        T::Br(op, a, c) if op == "bltu" && c.as_ref() == term => match a.as_ref() {
                            T::Lit(n) => Some(*n),
                            _ => None,
                        },
                        _ => None,
                    },
                    T::Br(op, a, c) if op == "bgeu" && c.as_ref() == term => match a.as_ref() {
                        T::Lit(n) => Some(*n),
                        _ => None,
                    },
                    T::Br(op, a, c) if op == "bltu" && a.as_ref() == term => match c.as_ref() {
                        T::Lit(n) => Some(*n),
                        _ => None,
                    },
                    _ => None,
                })
                .min()
                .unwrap_or(65536);
            let goal = T::Br("bgeu".into(), b(lit(cap)), b(term.clone()));
            let upper = lit(cap);
            let strict = T::Br("bltu".into(), b(term.clone()), b(upper.clone()));
            if path.contains(&strict) {
                let reflexive = unsigned_le(&upper, &upper);
                entries.insert(replay_fact(&[], &reflexive));
                let entry = replay_fact(&[strict, reflexive], &goal);
                checks.insert(replay_hint("ltLeBound", &[term, &upper, &upper], &entry));
                return Some(cap);
            }
            smt_replay_fact(path, &goal, entries).then_some(cap)
        }
    }
}
