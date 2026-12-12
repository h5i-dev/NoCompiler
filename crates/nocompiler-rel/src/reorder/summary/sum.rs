//! `sum` jumps: a summarized inner loop's effect and its update facts.

use crate::reorder::*;

impl Ctx<'_> {
    /// A sum jump at its head: the sum's variables from the head equations, the exit state.
    pub(in crate::reorder) fn jump(
        &mut self,
        sb: &SumBlock,
        s: &St8,
        facts: &[T],
    ) -> Option<(St8, u64)> {
        if sound() {
            part::facts(|current| *current.borrow_mut() = facts.to_vec());
        }
        let mut val: BTreeMap<u64, T> = BTreeMap::new();
        for _ in 0..4 {
            for (r, e) in &sb.regs[0] {
                let x = s.regs[*r as usize].clone();
                match e {
                    T::Var(v) if !val.contains_key(v) => {
                        val.insert(*v, x);
                    }
                    T::Rop(op, a, c) if op == "add" || op == "sub" => {
                        let known = |t: &T, val: &BTreeMap<u64, T>| {
                            let mut missing = Vec::new();
                            unpinned(t, val, &mut missing);
                            missing.is_empty().then(|| atc(t, s, val))
                        };
                        match (&**a, &**c) {
                            (T::Var(v), k) if !val.contains_key(v) => {
                                if let Some(k) = known(k, &val) {
                                    let o = if op == "add" { "sub" } else { "add" };
                                    val.insert(*v, T::Rop(o.into(), b(x), b(k)));
                                }
                            }
                            (k, T::Var(v)) if !val.contains_key(v) => {
                                if let Some(k) = known(k, &val) {
                                    let t = if op == "add" {
                                        T::Rop("sub".into(), b(x), b(k))
                                    } else {
                                        T::Rop("sub".into(), b(k), b(x))
                                    };
                                    val.insert(*v, t);
                                }
                            }
                            _ => {}
                        }
                    }
                    _ => {}
                }
            }
        }
        if std::env::var("NC_EXPLORE_PINS").is_ok() {
            for (v, t) in &val {
                eprintln!("pin {:#x} v{v} = {}", sb.head, show(t, &self.names));
            }
            eprintln!("pin {:#x} mem = {}", sb.head, show(&s.mem, &self.names));
        }
        if self.emit_replay {
            let counter = T::Var(sb.counter?);
            let bound = sb.bound.as_ref()?;
            let mut goals = sb.facts.clone();
            for (reg, expected) in &sb.regs[0] {
                let mut missing = Vec::new();
                unpinned(expected, &val, &mut missing);
                let expected = atc(expected, s, &val);
                let actual = &s.regs[*reg as usize];
                if missing.is_empty() && *actual == expected {
                    continue;
                }
                let equal = T::Br("beq".into(), b(actual.clone()), b(expected));
                if !missing.is_empty() || !smt_replay_fact(facts, &equal, &mut self.replay_facts) {
                    eprintln!(
                        "{:#x}: unresolved jump register x{reg}: {}",
                        sb.head,
                        show(&equal, &self.names)
                    );
                }
            }
            let start = sb.start.as_ref().unwrap_or(&counter);
            let nonempty = T::Br("bltu".into(), b(start.clone()), b(bound.clone()));
            if !goals.contains(&nonempty) {
                goals.push(nonempty);
            }
            if sb.map {
                goals.push(T::Br("beq".into(), b(counter.clone()), b(start.clone())));
            }
            for goal in goals {
                let mut missing = Vec::new();
                unpinned(&goal, &val, &mut missing);
                let goal = atc(&goal, s, &val);
                if !missing.is_empty()
                    || !(smt_replay_fact(facts, &goal, &mut self.replay_facts)
                        || replay_prefix_end(
                            facts,
                            &goal,
                            &mut self.replay_facts,
                            &mut self.replay_hints,
                        ))
                {
                    eprintln!(
                        "{:#x}: unresolved jump entry: {}",
                        sb.head,
                        show(&goal, &self.names)
                    );
                } else {
                    replay_constant_lower(facts, &goal, &mut self.replay_hints);
                    if sb.map {
                        replay_prefix_mono(
                            facts,
                            &goal,
                            &mut self.replay_facts,
                            &mut self.replay_hints,
                        );
                    }
                }
            }
            if sb.map {
                let base = atc(sb.base.as_ref()?, s, &val);
                let start = atc(sb.start.as_ref()?, s, &val);
                let count = T::Rop("sub".into(), b(atc(bound, s, &val)), b(start));
                let end = T::Rop(
                    "add".into(),
                    b(base.clone()),
                    b(T::Rop("mul".into(), b(lit(8)), b(count))),
                );
                if !replay_map_misses(
                    facts,
                    &s.mem,
                    &base,
                    &end,
                    &mut self.replay_facts,
                    &mut self.replay_hints,
                ) {
                    eprintln!("{:#x}: unresolved map entry store frame", sb.head);
                }
            }
        }
        if self.emit_values {
            // The result and memory slots are numbered as in Lean's Jmp.cont.
            let fresh = (1 << 20) * self.depth as u64;
            val.retain(|v, _| sb.fixed.contains(v));
            if let Some(result) = sb.result {
                val.insert(result, T::Var(fresh));
            }
            let mut regs = vec![lit(0); 32];
            for (r, reg) in regs.iter_mut().enumerate().skip(1) {
                let r = r as u64;
                *reg = if let Some((_, term)) = sb.regs[1].iter().find(|(dst, _)| *dst == r) {
                    subst(term, &val)?
                } else if sb.others_free || sb.free[1].contains(&r) {
                    T::Var(fresh + 1 + r)
                } else {
                    T::Var(r)
                };
            }
            let mut map_frames = s.map_frames.clone();
            let mem = if sb.map {
                let base = subst(sb.base.as_ref()?, &val)?;
                let bound = subst(sb.bound.as_ref()?, &val)?;
                let start = subst(sb.start.as_ref()?, &val)?;
                let iterations = T::Rop("sub".into(), b(bound), b(start));
                map_frames.push(MapFrame {
                    fresh,
                    before: s.mem.clone(),
                    base,
                    size: T::Rop("mul".into(), b(lit(8)), b(iterations)),
                });
                rebase_mem(&s.mem, fresh)
            } else {
                s.mem.clone()
            };
            return Some((
                St8 {
                    regs,
                    mem,
                    map_frames,
                },
                sb.exit,
            ));
        }
        let mut regs = s.regs.clone();
        let listed: Vec<u64> = sb.regs[1].iter().map(|q| q.0).collect();
        for (r, e) in &sb.regs[1] {
            let mut v2 = val.clone();
            for v in &sb.vars {
                if !v2.contains_key(v) {
                    let t = self.fresh(&format!("sum{:x}.v{v}", sb.head));
                    v2.insert(*v, t);
                }
            }
            regs[*r as usize] = subst(e, &v2).unwrap_or_else(|| self.fresh("sum.unknown"));
        }
        if sb.others_free {
            for r in 1..32u64 {
                if !listed.contains(&r) && r != 2 {
                    regs[r as usize] = self.fresh(&format!("sum{:x}.x{r}", sb.head));
                }
            }
        }
        Some((
            St8 {
                regs,
                mem: s.mem.clone(),
                map_frames: s.map_frames.clone(),
            },
            sb.exit,
        ))
    }
}

/// Check the data update and counter transition in one visit to an inner loop.
pub(in crate::reorder) fn loop_update_facts(
    fetch: &dyn Fn(u64) -> Option<Instr>,
    sum: &SumBlock,
) -> Result<(Vec<String>, Vec<String>), String> {
    let mut regs: Vec<T> = (0..32)
        .map(|r| if r == 0 { lit(0) } else { T::Hv(false, r) })
        .collect();
    for (r, term) in &sum.regs[0] {
        regs[*r as usize] = term.clone();
    }
    let initial = St8 {
        regs,
        mem: T::Mvar(1),
        map_frames: Vec::new(),
    };
    let names = sum
        .names
        .iter()
        .map(|(name, reg)| (*reg, name.clone()))
        .collect();
    let mut explore = Ctx {
        fetch,
        calls: &[],
        ccs: Vec::new(),
        contract_pre: Vec::new(),
        stops: vec![sum.head, sum.exit],
        sums: Vec::new(),
        names,
        fresh: 0,
        tags: BTreeMap::new(),
        budget: (sum.fuel as usize).saturating_mul(8),
        out: Vec::new(),
        depth: 0,
        emit_values: true,
        emit_replay: false,
        unproved_contract_pre: false,
        replay_facts: BTreeSet::new(),
        replay_branches: BTreeSet::new(),
        replay_hints: BTreeSet::new(),
        replay_word32: BTreeSet::new(),
        replay_calls: BTreeSet::new(),
        replay_call_entries: BTreeSet::new(),
        replay_jump_entries: BTreeSet::new(),
    };
    explore.run(
        initial.clone(),
        sum.head,
        sum.facts.clone(),
        Vec::new(),
        Vec::new(),
        true,
    );
    let counter = sum.counter.ok_or("missing sum counter")?;
    let bound = sum.bound.clone().ok_or("missing sum bound")?;
    if explore.out.is_empty() {
        return Err("no completed sum visit".into());
    }
    let mut facts = Vec::new();
    let mut transitions = Vec::new();
    for end in explore.out {
        let (state, path) = end.state.ok_or(end.end)?;
        let cut = &sum.regs[usize::from(end.pc != sum.head)];
        let pins = pin(cut, &[], &state, &path);
        for goal in inner_effect(sum, counter, &initial, &state, &pins, end.pc)? {
            if !holds(&path, &goal) {
                return Err(format!(
                    "unproved update at {:#x}: {}",
                    end.pc,
                    show(&goal, &explore.names)
                ));
            }
            facts.push(replay_smt_fact(&relevant(&path, &goal), &goal));
        }
        let next = add(T::Var(counter), 1);
        let mut obligations = Vec::new();
        if end.pc == sum.head {
            let pinned = pins.get(&counter).ok_or("cannot pin the counter")?;
            obligations.push(T::Br("beq".into(), b(pinned.clone()), b(next.clone())));
            obligations.push(T::Br("bltu".into(), b(next), b(bound.clone())));
            for &fixed in &sum.fixed {
                let pinned = pins.get(&fixed).ok_or("cannot pin a fixed variable")?;
                obligations.push(T::Br("beq".into(), b(pinned.clone()), b(T::Var(fixed))));
            }
        } else {
            obligations.push(T::Br("beq".into(), b(next), b(bound.clone())));
        }
        for goal in obligations {
            if !holds(&path, &goal) {
                return Err(format!(
                    "unproved transition at {:#x}: {}",
                    end.pc,
                    show(&goal, &explore.names)
                ));
            }
            transitions.push(replay_smt_fact(&relevant(&path, &goal), &goal));
        }
    }
    Ok((facts, transitions))
}

pub(in crate::reorder) fn inner_effect(
    spec: &SumBlock,
    counter: u64,
    initial: &St8,
    end: &St8,
    pins: &BTreeMap<u64, T>,
    pc: u64,
) -> Result<Vec<T>, String> {
    let eq = |x, y| T::Br("beq".into(), b(x), b(y));
    if spec.map {
        let T::St(8, old, address, value) = &end.mem else {
            return Err("map visit must store one eight-byte word".into());
        };
        if **old != initial.mem {
            return Err("map visit has another write".into());
        }
        let base = spec.base.clone().ok_or("missing map base")?;
        let start = spec.start.clone().ok_or("missing map start")?;
        let offset = T::Rop("sub".into(), b(T::Var(counter)), b(start));
        let distance = T::Rop("mul".into(), b(lit(8)), b(offset));
        let expected = T::Rop("add".into(), b(base), b(distance));
        let store = spec.store.clone().ok_or("missing map value")?;
        return Ok(vec![
            eq((**address).clone(), expected),
            eq((**value).clone(), store),
        ]);
    }
    if end.mem != initial.mem {
        return Err("sum visit has a write".into());
    }
    let acc = spec.acc.ok_or("missing sum accumulator")?;
    let result = if pc == spec.head {
        acc
    } else {
        spec.result.ok_or("missing sum result")?
    };
    let step = spec.term.clone().ok_or("missing sum term")?;
    let sum = T::Rop("add".into(), b(T::Var(acc)), b(step));
    let expected = if spec.w32 {
        T::Rwop("addw".into(), b(sum), b(lit(0)))
    } else {
        sum
    };
    let actual = pins.get(&result).ok_or("cannot pin the accumulator")?;
    Ok(vec![eq(actual.clone(), expected)])
}
