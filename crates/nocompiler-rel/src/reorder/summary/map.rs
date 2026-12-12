//! `map` jumps: the reads a map summary checks and the zone it may write.

use crate::reorder::*;

pub(in crate::reorder) fn replay_map_misses(
    path: &[T],
    mut memory: &T,
    base: &T,
    end: &T,
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) -> bool {
    let (anchor, bound) = split(base);
    let cap = strict_cap(path, &anchor);
    while let T::St(width, previous, address, _) = memory {
        if *width > 8 {
            return false;
        }
        let (store_anchor, offset) = split(address);
        if *width > 1
            && store_anchor == anchor
            && let Some(last) = offset.checked_add(width - 1)
            && let Some(cap) = cap.filter(|cap| cap.checked_add(last).is_some())
        {
            let premise = T::Br("bltu".into(), b(anchor.clone()), b(lit(cap)));
            let end = add((**address).clone(), width - 1);
            let entry = replay_fact(&[premise], &unsigned_le(address, &end));
            hints.insert(replay_hint(
                "offsetLt",
                &[&anchor, &lit(offset), &lit(last), &lit(cap)],
                &entry,
            ));
        }
        for byte in 0..*width {
            let cell = add((**address).clone(), byte);
            let below = T::Br("bltu".into(), b(cell.clone()), b(base.clone()));
            let pos = offset.wrapping_add(byte);
            if store_anchor == anchor
                && pos < bound
                && let Some(cap) = cap.filter(|cap| cap.checked_add(bound).is_some())
            {
                let (pos, bound, cap) = (lit(pos), lit(bound), lit(cap));
                let premise = T::Br("bltu".into(), b(anchor.clone()), b(cap.clone()));
                let entry = replay_fact(&[premise], &below);
                hints.insert(replay_hint(
                    "offsetLt",
                    &[&anchor, &pos, &bound, &cap],
                    &entry,
                ));
            } else if !(store_anchor != anchor
                && *width == 1
                && replay_cell_before(path, &cell, base, 1, entries, hints))
                && !smt_replay_fact(path, &below, entries)
                && !smt_replay_fact(path, &unsigned_le(end, &cell), entries)
            {
                return false;
            }
        }
        memory = previous;
    }
    true
}

/// The stack interval reserved for a map includes every produced byte.
pub(in crate::reorder) fn replay_map_zone(
    path: &[T],
    frame: &MapFrame,
    above: u64,
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) -> Option<T> {
    let (stack, offset) = split(&frame.base);
    if stack != T::Var(2) {
        return None;
    }
    let limit = lit(above.checked_sub(offset)?);
    let goal = unsigned_le(&frame.size, &limit);
    if !smt_replay_fact(path, &goal, entries) {
        return None;
    }
    let simplify = |t: &T| unpoly(&poly_with(t, false));
    let size = match &frame.size {
        T::Rop(op, stride, count) if op == "mul" => {
            T::Rop(op.clone(), b(simplify(stride)), b(simplify(count)))
        }
        _ => return Some(goal),
    };
    if let Some(cap) = rank_cap(path, &size, entries, hints)
        && matches!(limit, T::Lit(n) if cap <= n)
    {
        let cap = lit(cap);
        let bound = unsigned_le(&size, &limit);
        let slack = unsigned_le(&cap, &limit);
        entries.insert(replay_fact(&[], &slack));
        let entry = replay_fact(&[unsigned_le(&size, &cap), slack], &bound);
        hints.insert(replay_hint("leTrans", &[&size, &cap, &limit], &entry));
        let equality = T::Br("beq".into(), b(frame.size.clone()), b(size.clone()));
        entries.insert(replay_fact(&[], &equality));
        let entry = replay_fact(&[equality, bound], &goal);
        hints.insert(replay_hint(
            "leLeftEq",
            &[&frame.size, &size, &limit],
            &entry,
        ));
    }
    Some(goal)
}

pub(in crate::reorder) fn map_read_checks(spec: &SumBlock) -> Result<Vec<String>, String> {
    let start = spec.start.clone().ok_or("missing map start")?;
    let base = spec.base.clone().ok_or("missing map base")?;
    let bound = spec.bound.clone().ok_or("missing map bound")?;
    let index = T::Var(spec.counter.ok_or("missing map counter")?);
    let term = spec.store.as_ref().ok_or("missing map value")?;
    let sub = |a, c| T::Rop("sub".into(), b(a), b(c));
    let lt = |a, c| T::Br("bltu".into(), b(a), b(c));
    let size = sub(bound.clone(), start.clone());
    let bytes = T::Rop("mul".into(), b(lit(8)), b(size.clone()));
    let end = T::Rop("add".into(), b(base.clone()), b(bytes));
    let mut facts = BTreeSet::new();
    let static_goals = [
        T::Bnot(b(lt(index.clone(), start))),
        lt(index, bound),
        lt(size, lit(u64::MAX / 8)),
        lt(base.clone(), end.clone()),
    ];
    for goal in static_goals {
        if !smt_replay_fact(&spec.facts, &goal, &mut facts) {
            return Err(format!(
                "unproved map bound: {}",
                text(&goal, &BTreeMap::new(), 0)
            ));
        }
    }
    let mut bytes_read = Vec::new();
    load_bytes(term, &mut bytes_read);
    for byte in bytes_read {
        let before = lt(byte.clone(), base.clone());
        let after = T::Br("bgeu".into(), b(byte.clone()), b(end.clone()));
        if !smt_replay_fact(&spec.facts, &before, &mut facts)
            && !smt_replay_fact(&spec.facts, &after, &mut facts)
        {
            return Err(format!(
                "unproved map read footprint: {}",
                text(&byte, &BTreeMap::new(), 0)
            ));
        }
    }
    Ok(facts.into_iter().collect())
}
