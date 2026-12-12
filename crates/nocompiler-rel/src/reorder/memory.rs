//! Memory: loads through stores, disjointness, stack slots, arrays, and modular gaps.

use super::*;

pub(super) fn replay_stack_access(
    path: &[T],
    (store, store_width): (&T, u64),
    (read, read_width): (&T, u64),
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) -> bool {
    let found = match (mentions_sp(store), mentions_sp(read)) {
        (false, true) => {
            (store_width == 1 && replay_cell_before(path, store, read, read_width, entries, hints))
                || (replay_indexed_span(
                    path,
                    (store, store_width),
                    (read, read_width),
                    entries,
                    hints,
                ))
        }
        (true, false) => {
            (read_width == 1 && replay_cell_before(path, read, store, store_width, entries, hints))
                || (replay_indexed_span(
                    path,
                    (read, read_width),
                    (store, store_width),
                    entries,
                    hints,
                ))
        }
        (false, false) => {
            (replay_indexed_span(
                path,
                (store, store_width),
                (read, read_width),
                entries,
                hints,
            ) || replay_indexed_span(
                path,
                (read, read_width),
                (store, store_width),
                entries,
                hints,
            )) || (replay_array_before(
                path,
                (read, read_width),
                (store, store_width),
                entries,
                hints,
            ) || replay_array_before(
                path,
                (store, store_width),
                (read, read_width),
                entries,
                hints,
            ))
        }
        _ => false,
    };
    found || {
        replay_gap(
            path,
            (store, store_width),
            (read, read_width),
            entries,
            hints,
        )
    }
}

/// Two indexed accesses in separate arrays, `lo`'s array ending at or before the base of `hi`'s
/// (a one-byte `hi`): `lo`'s span ends at that base (`indexedSpan`, the base as the limit), the
/// base is at or below `hi` (`prefixMono` from index 0), and the two chain (`leTrans`).
pub(super) fn replay_array_before(
    path: &[T],
    (lo, lo_width): (&T, u64),
    (hi, hi_width): (&T, u64),
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) -> bool {
    if hi_width != 1 {
        return false;
    }
    let mut hi_terms = Vec::new();
    summands(hi, &mut hi_terms);
    let mut rewrites = Vec::new();
    if hi_terms.iter().any(|t| matches!(t, T::Rwop(..))) {
        let mut widened = Vec::new();
        for term in hi_terms {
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
        hi_terms = widened;
    }
    let wide = hi_terms
        .iter()
        .cloned()
        .reduce(|a, c| T::Rop("add".into(), b(a), b(c)))
        .unwrap_or(lit(0));
    for (base, size) in regions(path) {
        if !hi_terms.contains(&base) || mentions(lo, &base) {
            continue;
        }
        let T::Rop(op, a, c) = &size else {
            continue;
        };
        if op != "mul" {
            continue;
        }
        let (stride, count) = match (a.as_ref(), c.as_ref()) {
            (T::Lit(stride), count) | (count, T::Lit(stride)) if *stride != 0 => {
                (*stride, count.clone())
            }
            _ => (1, size.clone()),
        };
        let mut index_poly = poly_with(
            &T::Rop("sub".into(), b(wide.clone()), b(base.clone())),
            false,
        );
        if index_poly.values().any(|k| k % stride != 0) {
            continue;
        }
        for k in index_poly.values_mut() {
            *k /= stride;
        }
        let index = row_major_form(&index_poly, &count);
        let Some(cap) = rank_cap(path, &count, entries, hints) else {
            continue;
        };
        if cap.checked_mul(stride).is_none() {
            continue;
        }
        let inside = T::Br("bltu".into(), b(index.clone()), b(count.clone()));
        let stride_t = lit(stride);
        let finish = T::Rop(
            "add".into(),
            b(base.clone()),
            b(T::Rop("mul".into(), b(count.clone()), b(stride_t.clone()))),
        );
        let le_count = unsigned_le(&index, &count);
        if !(replay_doubled_bound(path, &index, &count, hints)
            || row_major_bound(path, &[], &inside, entries, hints))
            || !smt_replay_fact(path, &unsigned_le(&base, &finish), entries)
            || !replay_indexed_span(path, (lo, lo_width), (&base, 1), entries, hints)
        {
            continue;
        }
        entries.insert(replay_fact(std::slice::from_ref(&inside), &le_count));
        let zero = lit(0);
        let at = |i: &T| {
            T::Rop(
                "add".into(),
                b(base.clone()),
                b(T::Rop("mul".into(), b(i.clone()), b(stride_t.clone()))),
            )
        };
        let eq_base = T::Br("beq".into(), b(base.clone()), b(at(&zero)));
        let eq_hi = T::Br("beq".into(), b(hi.clone()), b(at(&index)));
        entries.insert(replay_fact(&[], &eq_base));
        entries.insert(replay_fact(&rewrites, &eq_hi));
        entries.insert(replay_fact(&[], &unsigned_le(&zero, &index)));
        entries.insert(replay_fact(&[], &unsigned_le(&stride_t, &stride_t)));
        let cap_t = lit(cap);
        let premises = [
            eq_base,
            eq_hi,
            unsigned_le(&zero, &index),
            le_count,
            unsigned_le(&count, &cap_t),
            unsigned_le(&stride_t, &stride_t),
            unsigned_le(&base, &finish),
        ];
        let mono = replay_fact(&premises, &unsigned_le(&base, hi));
        hints.insert(replay_hint(
            "prefixMono",
            &[
                &base, hi, &base, &zero, &index, &count, &stride_t, &cap_t, &stride_t,
            ],
            &mono,
        ));
        let next = add(lo.clone(), lo_width);
        let chain = replay_fact(
            &[unsigned_le(&next, &base), unsigned_le(&base, hi)],
            &unsigned_le(&next, hi),
        );
        hints.insert(replay_hint("leTrans", &[&next, &base, hi], &chain));
        return true;
    }
    false
}

/// Widen a bounded index while recording the exact word operations and their bounds.
pub(super) fn replay_widen_index(
    path: &[T],
    term: &T,
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
    rewrites: &mut Vec<T>,
    fuel: usize,
) -> Option<(T, u64)> {
    let remaining = fuel.checked_sub(1)?;
    if let T::Rwop(op, left, right) = term
        && matches!(op.as_str(), "addw" | "mulw")
    {
        if op == "mulw" && (**left == lit(0) || **right == lit(0)) {
            let zero = lit(0);
            let exact = T::Br("beq".into(), b(term.clone()), b(zero.clone()));
            rewrites.push(exact.clone());
            entries.insert(replay_fact(&[], &exact));
            entries.insert(replay_fact(&[], &unsigned_le(term, &zero)));
            return Some((zero, 0));
        }
        let mut inner = Vec::new();
        let (a, a_cap) = replay_widen_index(path, left, entries, hints, &mut inner, remaining)?;
        let (c, c_cap) = replay_widen_index(path, right, entries, hints, &mut inner, remaining)?;
        let (wide, hint, cap) = if op == "addw" {
            ("add", "addwExact", a_cap.checked_add(c_cap)?)
        } else {
            ("mul", "mulwExact", a_cap.checked_mul(c_cap)?)
        };
        if cap >= 1 << 31 {
            return None;
        }
        let a_cap = lit(a_cap);
        let c_cap = lit(c_cap);
        let exact = T::Br(
            "beq".into(),
            b(term.clone()),
            b(T::Rop(wide.into(), left.clone(), right.clone())),
        );
        let premises = [unsigned_le(left, &a_cap), unsigned_le(right, &c_cap)];
        for claim in [&exact, &unsigned_le(term, &lit(cap))] {
            let entry = replay_fact(&premises, claim);
            hints.insert(replay_hint(hint, &[left, right, &a_cap, &c_cap], &entry));
        }
        rewrites.push(exact);
        rewrites.extend(inner);
        let widened = match (&a, &c, wide) {
            (T::Lit(0), _, "add") | (T::Lit(1), _, "mul") => c,
            (_, T::Lit(0), "add") | (_, T::Lit(1), "mul") => a,
            (T::Lit(0), _, "mul") | (_, T::Lit(0), "mul") => lit(0),
            _ => T::Rop(wide.into(), b(a), b(c)),
        };
        return Some((widened, cap));
    }
    for fact in path {
        let T::Br(op, left, right) = fact else {
            continue;
        };
        if left.as_ref() != term || right.as_ref() == term {
            continue;
        }
        let hint = match (op.as_str(), term, right.as_ref()) {
            ("beq", T::Ld(..), T::Var(_) | T::Lit(_)) | ("beq", T::Var(_), T::Lit(_)) => "leLeftEq",
            ("bltu", T::Var(_), T::Var(_) | T::Lit(_)) => "ltLeBound",
            _ => continue,
        };
        let Some(cap) = rank_cap(path, right, entries, hints) else {
            continue;
        };
        let limit = lit(cap);
        let entry = replay_fact(
            &[fact.clone(), unsigned_le(right, &limit)],
            &unsigned_le(term, &limit),
        );
        hints.insert(replay_hint(hint, &[term, right, &limit], &entry));
        if op == "beq" {
            rewrites.push(fact.clone());
            return Some((*right.clone(), cap));
        }
        return Some((term.clone(), cap));
    }
    rank_cap(path, term, entries, hints).map(|cap| (term.clone(), cap))
}

/// Express an address equality using separately checked word-width facts.
pub(super) fn replay_address_eq(
    path: &[T],
    goal: &T,
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) -> bool {
    let T::Br(_, left, right) = goal else {
        return false;
    };
    let mut terms = Vec::new();
    summands(left, &mut terms);
    summands(right, &mut terms);
    let mut rewrites = Vec::new();
    for term in terms.iter().filter(|term| matches!(term, T::Rwop(..))) {
        if replay_widen_index(path, term, entries, hints, &mut rewrites, 12).is_none() {
            return false;
        }
    }
    // Apply each width rewrite before rewriting its operands. Applying all
    // substitutions bottom-up can change an operand of an as-yet unmatched
    // addw or mulw, losing the exact instruction-width rewrite.
    let replay = |term: &T| {
        rewrites.iter().fold(term.clone(), |value, fact| {
            rw_facts_n(&value, std::slice::from_ref(fact), 0, false)
        })
    };
    if rewrites.is_empty() || poly_with(&replay(left), false) != poly_with(&replay(right), false) {
        return false;
    }
    entries.insert(replay_fact(&rewrites, goal));
    true
}

/// The stack slot and its last byte do not wrap.
pub(super) fn replay_stack_slot(
    path: &[T],
    slot: &T,
    width: u64,
    hints: &mut BTreeSet<String>,
) -> Option<T> {
    let (stack, offset) = split(slot);
    let end = offset.checked_add(width.checked_sub(1)?)?;
    let cap = strict_cap(path, &stack)?;
    cap.checked_add(end)?;
    let cap = lit(cap);
    let bound = T::Br("bltu".into(), b(stack.clone()), b(cap.clone()));
    for (from, to) in [(0, offset), (offset, end)] {
        if from < to {
            let lower = add(stack.clone(), from);
            let upper = add(stack.clone(), to);
            let entry = replay_fact(std::slice::from_ref(&bound), &unsigned_le(&lower, &upper));
            hints.insert(replay_hint(
                "offsetLt",
                &[&stack, &lit(from), &lit(to), &cap],
                &entry,
            ));
        }
    }
    Some(stack)
}

/// A field of a non-stack base (a shape pointer): the path's `base <=u base + c` (no wrap) covers
/// the field's bytes; the field's start and last byte are ordered after the base (`offsetLeSpan`).
pub(super) fn replay_base_slot(
    path: &[T],
    slot: &T,
    width: u64,
    hints: &mut BTreeSet<String>,
) -> Option<T> {
    let (base, offset) = split(slot);
    if mentions_sp(&base) || matches!(base, T::Lit(_)) {
        return None;
    }
    let end = offset.checked_add(width.checked_sub(1)?)?;
    if end == 0 {
        // the base's own first byte: nothing to order
        return Some(base);
    }
    let cap = path.iter().find_map(|fact| {
        let (upper, lower) = match fact {
            T::Bnot(t) => match &**t {
                T::Br(op, upper, lower) if op == "bltu" => (upper, lower),
                _ => return None,
            },
            T::Br(op, upper, lower) if op == "bgeu" => (upper, lower),
            _ => return None,
        };
        if **lower != base {
            return None;
        }
        let (b0, c) = split(upper);
        (b0 == base && c >= end && c < 1 << 32).then_some(c)
    })?;
    let premise = unsigned_le(&base, &add(base.clone(), cap));
    for (from, to) in [(0, offset), (offset, end)] {
        if from < to {
            let entry = replay_fact(
                std::slice::from_ref(&premise),
                &unsigned_le(&add(base.clone(), from), &add(base.clone(), to)),
            );
            hints.insert(replay_hint(
                "offsetLeSpan",
                &[&base, &lit(from), &lit(to), &lit(cap)],
                &entry,
            ));
        }
    }
    Some(base)
}

pub(super) fn replay_slot_limit(
    finish: &T,
    stack: &T,
    slot: &T,
    hints: &mut BTreeSet<String>,
) -> T {
    let limit = unsigned_le(finish, slot);
    if stack != slot {
        let facts = [unsigned_le(finish, stack), unsigned_le(stack, slot)];
        let entry = replay_fact(&facts, &limit);
        hints.insert(replay_hint("leTrans", &[finish, stack, slot], &entry));
    }
    limit
}

/// Separate a fixed-width indexed array access from a stack slot.
pub(super) fn replay_indexed_span(
    path: &[T],
    (addr, width): (&T, u64),
    (slot, slot_width): (&T, u64),
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) -> bool {
    let Some(stack) = replay_stack_slot(path, slot, slot_width, hints)
        .or_else(|| replay_base_slot(path, slot, slot_width, hints))
    else {
        return false;
    };
    let dbg = std::env::var("NC_EXPLORE_STUCK").is_ok() && width == 1;
    let mut address_terms = Vec::new();
    summands(addr, &mut address_terms);
    if dbg {
        eprintln!("span: addr {addr:?} regions {:?}", regions(path));
    }
    // 32-bit index arithmetic (`addw`/`mulw` of loaded dimensions): widened to exact `add`/`mul`
    // of the path's variables, each step a checked width fact (`rewrites`)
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
    let wide_addr = address_terms
        .iter()
        .cloned()
        .reduce(|a, c| T::Rop("add".into(), b(a), b(c)))
        .unwrap_or(lit(0));
    for (base, size) in regions(path) {
        let T::Rop(op, a, c) = &size else {
            continue;
        };
        if op != "mul" || !address_terms.contains(&base) {
            continue;
        }
        let (stride, count) = match (a.as_ref(), c.as_ref()) {
            (T::Lit(stride), count) | (count, T::Lit(stride))
                if *stride >= width && *stride != 0 =>
            {
                (*stride, count)
            }
            // a byte array: the whole size counts its cells
            _ if width == 1 => (1, &size),
            _ => continue,
        };
        let offset = T::Rop("sub".into(), b(wide_addr.clone()), b(base.clone()));
        let mut index_poly = poly_with(&offset, false);
        if index_poly
            .values()
            .any(|coefficient| coefficient % stride != 0)
        {
            continue;
        }
        for coefficient in index_poly.values_mut() {
            *coefficient /= stride;
        }
        let index = row_major_form(&index_poly, count);
        let Some(cap) = rank_cap(path, count, entries, hints) else {
            if dbg {
                eprintln!("span: no cap for {count:?}");
            }
            continue;
        };
        if cap.checked_mul(stride).is_none() {
            continue;
        }
        let inside = T::Br("bltu".into(), b(index.clone()), b(count.clone()));
        let finish = T::Rop("add".into(), b(base.clone()), b(size.clone()));
        let before = unsigned_le(&finish, &stack);
        let no_wrap = unsigned_le(&base, &finish);
        if !smt_replay_fact(path, &before, entries)
            || !smt_replay_fact(path, &no_wrap, entries)
            || !(replay_doubled_bound(path, &index, count, hints)
                || row_major_bound(path, &[], &inside, entries, hints))
        {
            if dbg {
                eprintln!("span: bound failed index {index:?} count {count:?}");
            }
            continue;
        }
        replay_le_chain(path, &finish, &stack, hints);
        let limit = replay_slot_limit(&finish, &stack, slot, hints);
        let stride = lit(stride);
        let position = T::Rop(
            "add".into(),
            b(base.clone()),
            b(T::Rop("mul".into(), b(index.clone()), b(stride.clone()))),
        );
        let equality = T::Br("beq".into(), b(addr.clone()), b(position));
        entries.insert(replay_fact(&rewrites, &equality));
        let cap = lit(cap);
        let facts = [equality, inside, unsigned_le(count, &cap), no_wrap, limit];
        let next = add(addr.clone(), width);
        let mut goals = vec![unsigned_le(addr, &next), unsigned_le(&next, slot)];
        if slot_width == 1 {
            let last = add(addr.clone(), width - 1);
            goals.extend([
                unsigned_le(addr, &last),
                T::Br("bltu".into(), b(last), b(slot.clone())),
            ]);
        }
        for goal in goals {
            let entry = replay_fact(&facts, &goal);
            hints.insert(replay_hint(
                "indexedSpan",
                &[addr, &base, &index, count, &lit(width), &stride, slot, &cap],
                &entry,
            ));
        }
        return true;
    }
    false
}

pub(super) type GapMemo = BTreeMap<u64, Option<(String, Vec<String>, Vec<String>)>>;

/// One side of a Lean `GapRow` (`NoCompiler.Rel.GapSide`).
pub(super) struct GapSide {
    pub(super) addr: T,
    pub(super) width: u64,
    pub(super) base: T,
    pub(super) ext: T,
    pub(super) idx: String,
    pub(super) nw: String,
    pub(super) alias: Option<T>,
}

impl GapSide {
    pub(super) fn lean(&self) -> String {
        let alias = match &self.alias {
            Some(t) => format!("some ({})", crate::certificate::lean(t)),
            None => "none".into(),
        };
        format!(
            "{{ addr := {}, width := {}, base := {}, ext := {}, idx := {}, nw := {}, alias := {alias} }}",
            crate::certificate::lean(&self.addr),
            self.width,
            crate::certificate::lean(&self.base),
            crate::certificate::lean(&self.ext),
            self.idx,
            self.nw,
        )
    }
}

/// The path's modular gaps: `ext <=u other - base` (Lean `.bnot (.br .bltu (other - base) ext)`),
/// keyed by (base, other).
pub(super) fn gap_facts(path: &[T]) -> Vec<(T, T, T)> {
    path.iter()
        .filter_map(|f| match f {
            T::Bnot(x) => match &**x {
                T::Br(op, d, ext) if op == "bltu" => match &**d {
                    T::Rop(sub, other, base) if sub == "sub" => {
                        Some(((**base).clone(), (**other).clone(), (**ext).clone()))
                    }
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        })
        .collect()
}

/// Why `width` bytes inside `[base, base + ext)` do not wrap: a one-byte access, the path's
/// `base <u K`, or the path's `base <=u U` with `U` the range's last byte.
pub(super) fn gap_no_wrap(path: &[T], base: &T, ext: &T, width: u64) -> Option<String> {
    if width == 1 {
        return Some(".one".into());
    }
    if let T::Lit(e) = ext {
        for f in path {
            if let T::Br(op, z, k) = f
                && op == "bltu"
                && **z == *base
                && let T::Lit(k) = **k
                && (k as u128) + (*e as u128) <= 1u128 << 64
            {
                return Some(format!(".below {k}"));
            }
        }
    }
    for f in path {
        let T::Bnot(x) = f else { continue };
        let T::Br(op, u, z) = &**x else { continue };
        if op != "bltu" || **z != *base {
            continue;
        }
        let last = match (&**u, ext) {
            (u, T::Lit(e)) if *e >= 1 => split(u) == (base.clone(), e - 1),
            (T::Rop(sub, sum, one), _) if sub == "sub" && **one == lit(1) => {
                matches!(&**sum, T::Rop(a, b0, e0) if a == "add" && **b0 == *base && **e0 == *ext)
            }
            _ => false,
        };
        if last {
            return Some(format!(".span ({})", crate::certificate::lean(u)));
        }
    }
    None
}

/// Place an access in the range `[base, base + ext)`: a constant offset, `k * j` (`sh2add`) with the
/// path's `j <u N` (`ext` = `k * N`), or a ranked cell (`base` + a row-major index below `ext`).
#[allow(clippy::too_many_arguments)]
pub(super) fn gap_place(
    path: &[T],
    addr: &T,
    width: u64,
    base: &T,
    ext: &T,
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) -> Option<GapSide> {
    let nw = gap_no_wrap(path, base, ext, width)?;
    let side = |idx: String, alias: Option<T>| GapSide {
        addr: addr.clone(),
        width,
        base: base.clone(),
        ext: ext.clone(),
        idx,
        nw: nw.clone(),
        alias,
    };
    let (b0, c) = split(addr);
    if b0 == *base {
        if let T::Lit(e) = ext
            && (c as u128) + (width as u128) <= *e as u128
        {
            return Some(side(format!(".const {c}"), None));
        }
        return None;
    }
    // `sh2add j base`: offset 4 * j, extent 4 * N
    if let T::Rop(op, j, b1) = addr
        && op == "sh2add"
        && **b1 == *base
        && width <= 4
        && let T::Rop(mul, four, n) = ext
        && mul == "mul"
        && **four == lit(4)
        && path.contains(&T::Br("bltu".into(), j.clone(), n.clone()))
    {
        let cap = path.iter().find_map(|f| match f {
            T::Bnot(x) => match &**x {
                T::Br(op, m, n1) if op == "bltu" && n1 == n => match **m {
                    T::Lit(m) if (m as u128) * 4 < 1u128 << 64 => Some(m),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        })?;
        return Some(side(
            format!(
                ".scaled 4 ({}) ({}) {cap}",
                crate::certificate::lean(j),
                crate::certificate::lean(n)
            ),
            None,
        ));
    }
    // a ranked byte cell: `base` among the address's summands, the rest a row-major index
    if width != 1 {
        return None;
    }
    let mut terms = Vec::new();
    summands(&b0, &mut terms);
    if !terms.contains(base) {
        return None;
    }
    if c != 0 {
        terms.push(lit(c));
    }
    let mut rewrites = Vec::new();
    if terms.iter().any(|t| matches!(t, T::Rwop(..))) {
        let mut widened = Vec::new();
        for term in terms {
            if matches!(term, T::Rwop(..)) {
                let (term, _) = replay_widen_index(path, &term, entries, hints, &mut rewrites, 12)?;
                summands(&term, &mut widened);
            } else {
                widened.push(term);
            }
        }
        terms = widened;
    }
    // the path's `load == value` equalities (the cut's shape facts), so the index uses the
    // extent's own factors; each one used is a premise of the normalized address
    let equalities: Vec<(T, T)> = path
        .iter()
        .filter_map(|f| match f {
            T::Br(op, l, r) if op == "beq" && matches!(**l, T::Ld(..)) => {
                Some(((**l).clone(), (**r).clone()))
            }
            _ => None,
        })
        .collect();
    let mut used = Vec::new();
    let terms: Vec<T> = terms
        .iter()
        .map(|t| gap_rewrite(t, &equalities, &mut used))
        .collect();
    for (l, r) in used {
        let fact = T::Br("beq".into(), b(l), b(r));
        if !rewrites.contains(&fact) {
            rewrites.push(fact);
        }
    }
    let base_pos = terms.iter().position(|t| t == base)?;
    let T::Rop(mul, _, stride) = ext else {
        return None;
    };
    if mul != "mul" {
        return None;
    }
    let major_pos = terms
        .iter()
        .position(|t| matches!(t, T::Rop(op, _, w) if op == "mul" && w == stride))?;
    let digit = terms
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != base_pos && *i != major_pos)
        .map(|(_, t)| t.clone())
        .reduce(|a, c| T::Rop("add".into(), b(a), b(c)))
        .unwrap_or(lit(0));
    let index = T::Rop("add".into(), b(terms[major_pos].clone()), b(digit));
    let index_lt = T::Br("bltu".into(), b(index.clone()), b(ext.clone()));
    if !row_major_bound(path, &[], &index_lt, entries, hints) {
        return None;
    }
    let normalized = T::Rop("add".into(), b(base.clone()), b(index.clone()));
    entries.insert(replay_fact(
        &rewrites,
        &T::Br("beq".into(), b(addr.clone()), b(normalized.clone())),
    ));
    Some(side(
        format!(
            ".scaled 1 ({}) ({}) 0",
            crate::certificate::lean(&index),
            crate::certificate::lean(ext)
        ),
        Some(normalized),
    ))
}

/// `t` with each load the path equates to a value replaced by it (the equalities used recorded).
pub(super) fn gap_rewrite(t: &T, eqs: &[(T, T)], used: &mut Vec<(T, T)>) -> T {
    if let Some((l, r)) = eqs.iter().find(|(l, _)| l == t) {
        if !used.iter().any(|(u, _)| u == l) {
            used.push((l.clone(), r.clone()));
        }
        return r.clone();
    }
    match t {
        T::Rop(o, a, c) => T::Rop(
            o.clone(),
            b(gap_rewrite(a, eqs, used)),
            b(gap_rewrite(c, eqs, used)),
        ),
        T::Rwop(o, a, c) => T::Rwop(
            o.clone(),
            b(gap_rewrite(a, eqs, used)),
            b(gap_rewrite(c, eqs, used)),
        ),
        t => t.clone(),
    }
}

/// A load and a store in two ranges the path separates by modular gaps (`ext <=u other - base`
/// both ways): a Lean `GapRow` (`NoCompiler.Rel.gapRows_ok`), for the load's query
/// `disjT load store`.
pub(super) fn replay_gap(
    path: &[T],
    (store, store_width): (&T, u64),
    (read, read_width): (&T, u64),
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) -> bool {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    format!("{path:?}|{store:?}|{store_width}|{read:?}|{read_width}").hash(&mut h);
    let key = h.finish();
    let memo = part::gap_memo(|m| m.borrow().get(&key).cloned());
    let found = match memo {
        Some(found) => found,
        None => {
            let mut new_entries = BTreeSet::new();
            let mut new_hints = BTreeSet::new();
            let found = gap_row(
                path,
                (store, store_width),
                (read, read_width),
                &mut new_entries,
                &mut new_hints,
            )
            .map(|row| {
                (
                    row,
                    new_entries.into_iter().collect(),
                    new_hints.into_iter().collect(),
                )
            });
            part::gap_memo(|m| m.borrow_mut().insert(key, found.clone()));
            found
        }
    };
    let Some((row, new_entries, new_hints)) = found else {
        return false;
    };
    entries.extend(new_entries);
    hints.extend(new_hints);
    part::replay_gaps(|g| g.borrow_mut().insert(row));
    true
}

pub(super) fn gap_row(
    path: &[T],
    (store, store_width): (&T, u64),
    (read, read_width): (&T, u64),
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) -> Option<String> {
    let gaps = gap_facts(path);
    for (x, y, x_ext) in &gaps {
        let Some((_, _, y_ext)) = gaps.iter().find(|(b0, o, _)| b0 == y && o == x) else {
            continue;
        };
        let Some(a) = gap_place(path, read, read_width, x, x_ext, entries, hints) else {
            continue;
        };
        let Some(bs) = gap_place(path, store, store_width, y, y_ext, entries, hints) else {
            continue;
        };
        return Some(format!("{{ a := {}, b := {} }}", a.lean(), bs.lean()));
    }
    None
}

pub(super) fn load_bytes(term: &T, bytes: &mut Vec<T>) {
    match term {
        T::Ld(op, mem, address) => {
            let (width, _) = ld_width(op);
            bytes.extend((0..width).map(|i| add((**address).clone(), i)));
            load_bytes(mem, bytes);
            load_bytes(address, bytes);
        }
        T::Rop(_, a, c) | T::Rwop(_, a, c) | T::Br(_, a, c) => {
            load_bytes(a, bytes);
            load_bytes(c, bytes);
        }
        T::Uop(_, a) | T::Sh(_, a, _) | T::Shw(_, a, _) | T::Bnot(a) | T::B2w(a) => {
            load_bytes(a, bytes)
        }
        T::Ite(a, c, d) | T::Uf(_, a, c, d) | T::St(_, a, c, d) => {
            load_bytes(a, bytes);
            load_bytes(c, bytes);
            load_bytes(d, bytes);
        }
        _ => {}
    }
}

/// Whether a term multiplies two non-constants (nonlinear: left to a lemma, not to the solver).
pub(super) fn nonlinear(t: &T) -> bool {
    match t {
        T::Rwop(o, a, c) if o == "mulw" => {
            !matches!(**a, T::Lit(_)) && !matches!(**c, T::Lit(_)) || nonlinear(a) || nonlinear(c)
        }
        T::Rop(o, a, c) if o == "mul" => {
            !matches!(**a, T::Lit(_)) && !matches!(**c, T::Lit(_)) || nonlinear(a) || nonlinear(c)
        }
        T::Rop(_, a, c) | T::Rwop(_, a, c) | T::Br(_, a, c) => nonlinear(a) || nonlinear(c),
        T::Uop(_, a) | T::Sh(_, a, _) | T::Shw(_, a, _) | T::B2w(a) | T::Bnot(a) => nonlinear(a),
        T::Ite(c, a, d) | T::Uf(_, c, a, d) => nonlinear(c) || nonlinear(a) || nonlinear(d),
        _ => false,
    }
}

/// `t` with each maximal nonlinear subterm replaced by an opaque variable (the same for equal
/// subterms).
pub(super) fn opaque(t: &T, map: &mut BTreeMap<String, u64>) -> T {
    if nonlinear(t) {
        let ok = match t {
            T::Rop(o, a, c) if o == "add" => Some((a, c)),
            T::Rwop(o, a, c) if o == "addw" => None.or(Some((a, c))).filter(|_| false),
            _ => None,
        };
        if let Some((a, c)) = ok {
            return T::Rop("add".into(), b(opaque(a, map)), b(opaque(c, map)));
        }
        if let T::Br(o, a, c) = t {
            return T::Br(o.clone(), b(opaque(a, map)), b(opaque(c, map)));
        }
        if let T::Bnot(a) = t {
            return T::Bnot(b(opaque(a, map)));
        }
        if let T::Ite(c, a, d) = t {
            return T::Ite(b(opaque(c, map)), b(opaque(a, map)), b(opaque(d, map)));
        }
        let k = format!("{t:?}");
        let n = map.len() as u64;
        let id = *map.entry(k).or_insert(2_000_000 + n);
        return T::Var(id);
    }
    t.clone()
}

/// The load addresses inside a term.
pub(super) fn collect_addrs(t: &T, out: &mut Vec<T>) {
    match t {
        T::Ld(_, m, a) => {
            out.push((**a).clone());
            collect_addrs(m, out);
            collect_addrs(a, out)
        }
        T::St(_, m, a, v) => {
            collect_addrs(m, out);
            collect_addrs(a, out);
            collect_addrs(v, out)
        }
        T::Rop(_, a, c) | T::Rwop(_, a, c) | T::Br(_, a, c) => {
            collect_addrs(a, out);
            collect_addrs(c, out)
        }
        T::Uop(_, a) | T::Sh(_, a, _) | T::Shw(_, a, _) | T::B2w(a) | T::Bnot(a) => {
            collect_addrs(a, out)
        }
        T::Ite(c, a, d) | T::Uf(_, c, a, d) => {
            collect_addrs(c, out);
            collect_addrs(a, out);
            collect_addrs(d, out)
        }
        _ => {}
    }
}

/// The region facts `B + L <= C` among the facts: `(B, L)`.
pub(super) fn regions(facts: &[T]) -> Vec<(T, T)> {
    let mut v = Vec::new();
    for f in facts {
        if let T::Bnot(x) = f {
            if let T::Br(o, _, r) = &**x {
                if o == "bltu" {
                    if let T::Rop(o2, bb, l) = &**r {
                        if o2 == "add" {
                            v.push(((**bb).clone(), (**l).clone()));
                        }
                    }
                }
            }
        }
    }
    v
}

/// For an address `B + X` with `X` nonlinear and a region `B + L <= C`: the lemma `X < L` (a cell
/// of the region; proved by hand in Lean, logged as an obligation).
pub(super) fn bounds(addr: &T, regs: &[(T, T)], facts: &[T]) -> Vec<T> {
    // a summand that is the base, or equal to it by a fact (the base reloaded from its slot)
    let is_base = |x: &T, rb: &T| {
        x == rb
            || facts.iter().any(|f| {
                matches!(f, T::Br(o, l, r) if o == "beq" && ((**l == *x && **r == *rb) || (**l == *rb && **r == *x)))
            })
    };
    let mut v = Vec::new();
    let mut xs = Vec::new();
    summands(addr, &mut xs);
    for (rb, l) in regs {
        if let Some(i) = xs.iter().position(|x| is_base(x, rb)) {
            let rest: Vec<T> = xs
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, x)| x.clone())
                .collect();
            if rest.iter().any(nonlinear) {
                let mut it = rest.into_iter();
                let first = it.next().unwrap();
                let x = it.fold(first, |acc, y| T::Rop("add".into(), b(acc), b(y)));
                v.push(T::Br("bltu".into(), b(x), b(l.clone())));
            }
        }
    }
    v
}

/// Lean's `disjLits a b ow w` (load `a`, `ow` bytes; store `b`, `w` bytes): the conjunction that
/// holds (store wholly below the load, or above), as Lean's `disjP` asks it literal by literal.
pub(super) fn disj_lits(
    a: &T,
    ow: u64,
    sb: &T,
    w: u64,
    fs: &[T],
    map: &mut BTreeMap<String, u64>,
) -> Vec<T> {
    let nb = |x: T| T::Bnot(b(x));
    let lt = |x: T, y: T| T::Br("bltu".into(), b(x), b(y));
    let aw = add(a.clone(), ow);
    let bw = add(sb.clone(), w);
    let al = add(a.clone(), ow - 1);
    let bl = add(sb.clone(), w - 1);
    let c1 = vec![
        nb(lt(bw.clone(), sb.clone())),
        nb(lt(a.clone(), bw)),
        nb(lt(al, a.clone())),
    ];
    let c2 = vec![
        nb(lt(aw.clone(), a.clone())),
        nb(lt(sb.clone(), aw)),
        nb(lt(bl, sb.clone())),
    ];
    for c in [c1, c2] {
        if c.iter().all(|l| holds(fs, &opaque(l, map))) {
            return c;
        }
    }
    Vec::new()
}

/// Sound mode: a store at `sa` (`sw` bytes) and a load at `a` (`w` bytes) apart under the facts.
pub(super) fn apart(sa: &T, sw: u64, a: &T, w: u64) -> bool {
    let facts = part::facts(|f| f.borrow().clone());
    if nonlinear(sa) || nonlinear(a) {
        // the nonlinear offsets as opaque values inside their regions (a lemma each), the rest
        // linear for the solver
        let regs = regions(&facts);
        let mut lem = bounds(sa, &regs, &facts);
        lem.extend(bounds(a, &regs, &facts));
        let o1 = T::Br("bltu".into(), b(sa.clone()), b(add(a.clone(), w)));
        let o2 = T::Br("bltu".into(), b(a.clone()), b(add(sa.clone(), sw)));
        let c = T::Bnot(b(T::Ite(b(o1), b(o2), b(T::Blit(false)))));
        let mut map = BTreeMap::new();
        let mut fs: Vec<T> = facts
            .iter()
            .chain(lem.iter())
            .map(|f| opaque(f, &mut map))
            .collect();
        fs.retain(|f| !matches!(f, T::Var(_)));
        let co = opaque(&c, &mut map);
        if std::env::var("NC_EXPLORE_STUCK").is_ok() {
            eprintln!("apart regs {regs:?}\n  lem {lem:?}");
        }
        if holds(&fs, &co) {
            for l in &lem {
                oblige("bound", l);
            }
            with_lems(&lem, || {
                oblige("apart", &c);
                for l in disj_lits(a, w, sa, sw, &fs, &mut map) {
                    oblige("lit", &l);
                }
            });
            return true;
        }
        return false;
    }
    // overlap: sa < a + w  and  a < sa + sw
    let o1 = T::Br("bltu".into(), b(sa.clone()), b(add(a.clone(), w)));
    let o2 = T::Br("bltu".into(), b(a.clone()), b(add(sa.clone(), sw)));
    let c = T::Bnot(b(T::Ite(b(o1.clone()), b(o2.clone()), b(T::Blit(false)))));
    if holds(&facts, &c) {
        oblige(
            "apart",
            &T::Bnot(b(T::Ite(b(o1), b(o2), b(T::Blit(false))))),
        );
        return true;
    }
    false
}

/// Sound mode: the load's address is the store's under the facts.
pub(super) fn same(sa: &T, a: &T) -> bool {
    let facts = part::facts(|f| f.borrow().clone());
    let c = T::Br("beq".into(), b(a.clone()), b(sa.clone()));
    if holds(&facts, &c) {
        oblige("same", &c);
        return true;
    }
    false
}

pub(super) fn mentions(t: &T, x: &T) -> bool {
    t == x
        || match t {
            T::Rop(_, a, c) | T::Rwop(_, a, c) => mentions(a, x) || mentions(c, x),
            T::Sh(_, a, _) | T::Shw(_, a, _) | T::Uop(_, a) => mentions(a, x),
            _ => false,
        }
}

pub(super) fn mentions_sp(t: &T) -> bool {
    match t {
        T::Var(2) => true,
        T::Rop(_, a, c) | T::Rwop(_, a, c) => mentions_sp(a) || mentions_sp(c),
        T::Sh(_, a, _) | T::Shw(_, a, _) | T::Uop(_, a) => mentions_sp(a),
        _ => false,
    }
}

/// A load through the stores whose addresses are the same base at known offsets: skipped when
/// disjoint, the stored value (extended) when it is the same place and width.
pub(super) fn load(op: &str, m: &T, a: &T) -> T {
    load_with(op, m, a, |store, width| {
        part::replay_reads(|replay| {
            let mut replay = replay.borrow_mut();
            let Some(ReadReplay { facts, hints }) = replay.as_mut() else {
                return false;
            };
            part::facts(|path| {
                let path = path.borrow();
                replay_stack_access(&path, (store, width), (a, ld_width(op).0), facts, hints)
                    // linear addresses: the case of `disjLits` that holds, as solver rows
                    || (!nonlinear(store)
                        && !nonlinear(a)
                        && replay_disjoint(&path, (store, width), (a, ld_width(op).0), facts))
            })
        })
    })
}

pub(super) fn load_with(
    op: &str,
    m: &T,
    a: &T,
    mut replay_apart: impl FnMut(&T, u64) -> bool,
) -> T {
    let (ab, ak) = split(a);
    let (w, signed) = ld_width(op);
    let mut cur = m;
    while let T::St(sw, m2, sa, sv) = cur {
        let (sb, sk) = split(sa);
        if sb != ab && sound() {
            if *sw == w && same(sa, a) {
                let v = (**sv).clone();
                return match (w, signed) {
                    (8, _) => v,
                    (4, true) => T::Rwop("addw".into(), b(v), b(lit(0))),
                    (4, false) => T::Rop("and".into(), b(v), b(lit(0xffff_ffff))),
                    (2, true) => T::Uop("sexth".into(), b(v)),
                    (2, false) => T::Uop("zexth".into(), b(v)),
                    (1, true) => T::Uop("sextb".into(), b(v)),
                    _ => T::Rop("and".into(), b(v), b(lit(0xff))),
                };
            }
            if replay_apart(sa, *sw) {
                cur = m2;
                continue;
            }
            if apart(sa, *sw, a, w) {
                // apart for the solver but without the rows the Lean check needs
                if part::replaying(|r| r.get()) {
                    eprintln!("uncertified apart: load {a:?} w{w} past store {sa:?} w{sw}");
                }
                cur = m2;
                continue;
            }
            oblige("stuck", &T::Br("beq".into(), b(a.clone()), sa.clone()));
            if std::env::var("NC_EXPLORE_STUCK").is_ok() {
                eprintln!("stuck load {a:?} w{w} past store {sa:?} w{sw}");
            }
            break;
        }
        if sb != ab {
            // the stack frame is apart from every address not on the stack, and the output
            // buffer from every address not in it: a guess that steers a diagnostic exploration;
            // when replaying, the load passes the store only with the certificate rows that let
            // the Lean check pass it too (else it stays a load over the store)
            let out = part::out(|o| o.borrow().clone());
            let guess = (sb == T::Var(2) && !mentions_sp(&ab))
                || (ab == T::Var(2) && !mentions_sp(&sb))
                || out.is_some_and(|o| mentions(sa, &o) && !mentions(&ab, &o));
            if guess {
                let certified = replay_apart(sa, *sw);
                if certified || !part::replaying(|r| r.get()) {
                    cur = m2;
                    continue;
                }
                eprintln!("uncertified guess: load {a:?} w{w} past store {sa:?} w{sw}");
            }
            break;
        }
        let d = ak.wrapping_sub(sk);
        if d == 0 && *sw == w {
            let v = (**sv).clone();
            return match (w, signed) {
                (8, _) => v,
                (4, true) => T::Rwop("addw".into(), b(v), b(lit(0))),
                (4, false) => T::Rop("and".into(), b(v), b(lit(0xffff_ffff))),
                (2, true) => T::Uop("sexth".into(), b(v)),
                (2, false) => T::Uop("zexth".into(), b(v)),
                (1, true) => T::Uop("sextb".into(), b(v)),
                _ => T::Rop("and".into(), b(v), b(lit(0xff))),
            };
        }
        let disjoint = ak.wrapping_add(w) <= sk.wrapping_add(0) && ak < sk
            || sk.wrapping_add(*sw) <= ak && sk < ak;
        if !disjoint {
            break;
        }
        replay_apart(sa, *sw);
        cur = m2;
    }
    T::Ld(op.into(), b(cur.clone()), b(a.clone()))
}
