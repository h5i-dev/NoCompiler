//! The diagnosis output of an exploration (`cert explore` without `--emit`).

use super::*;

/// The diagnosis of the exploration in `cx`: per path, its end, branches and head-cut failures
/// (printed as they are found), then each cell's value merged over the head ends, and in sound
/// mode the obligations.
pub(super) fn diagnostics(
    cx: Ctx<'_>,
    ix: usize,
    ro: &Reorder,
    side: usize,
    start: Start,
    exit_cut: Option<&SubCut>,
) -> Result<String, String> {
    let Start {
        state: start0,
        facts: facts0,
        nstart,
    } = start;
    let mut s = format!(
        "reorder block {ix}, side {}: {} path(s) from {:#x}\n",
        ["L", "R"][side],
        cx.out.len(),
        ro.head[side]
    );
    let head0 = start0;
    let mut flushed = 0usize;
    for (k, p) in cx.out.iter().enumerate() {
        s += &format!("path {k}: {} at {:#x}\n", p.end, p.pc);
        for x in &p.branches {
            s += &format!("    {x}\n");
        }
        // the path's forks as `pc:dir` (T/F: one way only, t/f: both ways, this one taken),
        // for Lean's replay (tools/GenObl*.lean)
        let tr: Vec<String> = p
            .branches
            .iter()
            .filter_map(|x| {
                let pc = x.split_whitespace().next()?;
                let d = if x.ends_with("true (SMT)") {
                    "T"
                } else if x.ends_with("false (SMT)") {
                    "F"
                } else if x.ends_with("→ taken") {
                    "t"
                } else if x.ends_with("→ not taken") {
                    "f"
                } else {
                    return None;
                };
                Some(format!("{pc}:{d}"))
            })
            .collect();
        s += &format!("trace {k} {:#x} {}\n", p.pc, tr.join(" "));
        let Some((st, pf)) = &p.state else { continue };
        if sound() {
            part::facts(|f| *f.borrow_mut() = pf.clone());
        }
        if p.pc == ro.exit[side] || exit_cut.is_some_and(|e| e.pc == p.pc) {
            // at the exit: the last iteration (rank + 1 = count) and the exit cut
            let mut bad: Vec<String> = Vec::new();
            let chk = |what: String, c: T, bad: &mut Vec<String>| match valid(pf, &c) {
                Some(true) => {}
                r => bad.push(format!("{what}: {r:?}")),
            };
            if let (Some(rk), Some(n)) = (&ro.rank[side], &ro.count[side]) {
                let r0 = add(at(rk, &head0, &BTreeMap::new()), 1);
                let n0 = at(n, &head0, &BTreeMap::new());
                chk(
                    "rank + 1 = count".into(),
                    T::Br("beq".into(), b(r0), b(n0)),
                    &mut bad,
                );
            }
            let cells: Vec<T> = ro.cells[side].iter().map(|c| cell_at(c, &head0)).collect();
            for w in bad_writes(st, &head0, &cells, ro.zone_hi, pf) {
                bad.push(w);
            }
            if let Some(ec) = exit_cut.or(ro.exitc[side].as_ref()) {
                let val = pin(&ec.regs, &ec.slots, st, pf);
                for (r, e) in &ec.regs {
                    let c = T::Br(
                        "beq".into(),
                        b(st.regs[*r as usize].clone()),
                        b(atc(e, st, &val)),
                    );
                    chk(
                        format!("exit reg x{r} = {}", show(e, &cx.names)),
                        c,
                        &mut bad,
                    );
                }
                for (a, w, v) in &ec.slots {
                    let op = if *w == 8 { "ld" } else { "lwu" };
                    let a2 = atc(a, st, &val);
                    let c = T::Br("beq".into(), b(load(op, &st.mem, &a2)), b(atc(v, st, &val)));
                    chk(
                        format!(
                            "exit slot {} = {} (holds {})",
                            show(a, &cx.names),
                            show(v, &cx.names),
                            show(&load(op, &st.mem, &a2), &cx.names)
                        ),
                        c,
                        &mut bad,
                    );
                }
                for f in &ec.facts {
                    chk(
                        format!("exit fact {}", show(f, &cx.names)),
                        atc(f, st, &val),
                        &mut bad,
                    );
                }
            }
            if bad.is_empty() {
                s += "    exit: ok\n";
            }
            for x in bad {
                s += &format!("    FAILS {x}\n");
            }
            print!("{}", &s[flushed..]);
            flushed = s.len();
            continue;
        }
        if p.pc != ro.head[side] {
            continue;
        }
        // back at the head: the cut's variables pinned by the registers (`r = v`) and the slots
        // (`slot a w = v`), then every register, slot, fact and the rank checked
        let val = pin(&ro.regs[side], &ro.slots[side], st, pf);
        let mut bad: Vec<String> = Vec::new();
        let chk = |what: String, c: T, bad: &mut Vec<String>| match valid(pf, &c) {
            Some(true) => {}
            r => {
                eprintln!("  FAILS {what}: {r:?}");
                bad.push(format!("{what}: {r:?}"))
            }
        };
        for (r, e) in &ro.regs[side] {
            let c = T::Br(
                "beq".into(),
                b(st.regs[*r as usize].clone()),
                b(atc(e, st, &val)),
            );
            chk(format!("reg x{r} = {}", show(e, &cx.names)), c, &mut bad);
        }
        for (a, w, v) in &ro.slots[side] {
            let op = if *w == 8 { "ld" } else { "lwu" };
            let a2 = atc(a, st, &val);
            let c = T::Br("beq".into(), b(load(op, &st.mem, &a2)), b(atc(v, st, &val)));
            chk(
                format!("slot {} = {}", show(a, &cx.names), show(v, &cx.names)),
                c,
                &mut bad,
            );
        }
        for f in &ro.facts[side] {
            chk(
                format!("fact {}", show(f, &cx.names)),
                atc(f, st, &val),
                &mut bad,
            );
        }
        if let Some(rk) = &ro.rank[side] {
            let r1 = at(rk, st, &val);
            let r0 = add(at(rk, &head0, &BTreeMap::new()), 1);
            chk(
                "rank + 1".into(),
                T::Br("beq".into(), b(r1), b(r0)),
                &mut bad,
            );
        }
        if let (Some(rk), Some(n)) = (&ro.rank[side], &ro.count[side]) {
            let c = T::Br(
                "bltu".into(),
                b(at(rk, st, &val)),
                b(at(n, &head0, &BTreeMap::new())),
            );
            chk("rank < count".into(), c, &mut bad);
        }
        let cells: Vec<T> = ro.cells[side].iter().map(|c| cell_at(c, &head0)).collect();
        for w in bad_writes(st, &head0, &cells, ro.zone_hi, pf) {
            bad.push(w);
        }
        if let Some(n) = &ro.count[side] {
            let n1 = at(n, st, &val);
            let n0 = at(n, &head0, &BTreeMap::new());
            chk(
                "count kept".into(),
                T::Br("beq".into(), b(n1), b(n0)),
                &mut bad,
            );
        }
        for (ci, c) in ro.cells[side].iter().enumerate() {
            let a = cell_at(c, &head0);
            let v = cell_val(&st.mem, &a, pf);
            s += &format!("    cell {ci} := {}\n", text(&v, &cx.names, 0));
        }
        if bad.is_empty() {
            s += "    head cut: ok\n";
        }
        for x in bad {
            s += &format!("    FAILS {x}\n");
        }
        print!("{}", &s[flushed..]);
        flushed = s.len();
    }
    // each cell's value over the head-end paths, merged into one term by the paths' forks
    let ends: Vec<(Vec<T>, Vec<T>)> = cx
        .out
        .iter()
        .filter(|p| p.pc == ro.head[side])
        .filter_map(|p| p.state.as_ref())
        .map(|(st, pf)| {
            let vals = ro.cells[side]
                .iter()
                .map(|c| cell_val(&st.mem, &cell_at(c, &head0), pf))
                .collect();
            (vals, pf[nstart.min(pf.len())..].to_vec())
        })
        .collect();
    for ci in 0..ro.cells[side].len() {
        let ps: Vec<(T, Vec<T>)> = ends
            .iter()
            .map(|(v, f)| (v[ci].clone(), f.clone()))
            .collect();
        let m = rw_facts(
            &fold_k(&merge(&ps, false).unwrap_or_else(|| lit(0))),
            &facts0,
        );
        s += &format!("cell {ci} merged: {}\n", text(&m, &cx.names, 0));
        s += &format!("cell {ci} lean: {}\n", crate::certificate::lean(&m));
    }
    if sound() {
        part::obligations(|o| {
            for (k, n) in o.borrow().iter() {
                s += &format!("obl {n} {k}\n");
            }
        });
    }
    Ok(s[flushed..].to_string())
}
