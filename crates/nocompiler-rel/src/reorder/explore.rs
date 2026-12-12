//! The exploration: the symbolic run of one side from the loop head to its stops (`Ctx::run`)
//! and the entry point `explore`.

use super::*;

impl Ctx<'_> {
    /// A fresh variable named by its tag and the jump depth (as Lean's `fb d`), so that paths
    /// that jump alike share it.
    pub(super) fn fresh(&mut self, tag: &str) -> T {
        let key = format!("{tag}@{}", self.depth);
        if let Some(i) = self.tags.get(&key) {
            return T::Var(*i);
        }
        self.fresh += 1;
        let i = 1000 + self.fresh;
        self.names.insert(i, key.clone());
        self.tags.insert(key, i);
        T::Var(i)
    }

    /// Runs from `pc` until a stop, a return or a failure.
    pub(super) fn run(
        &mut self,
        mut s: St8,
        mut pc: u64,
        mut facts: Vec<T>,
        mut br: Vec<String>,
        mut seen: Vec<u64>,
        first: bool,
    ) {
        let mut first = first;
        loop {
            if !first && self.stops.contains(&pc) {
                if let Some(sb) = self.sums.iter().find(|sb| sb.head == pc).copied() {
                    if self.depth < 4 {
                        if self.emit_replay {
                            self.replay_jump_entries
                                .insert(replay_entry(self.depth, pc, &s, &facts));
                        }
                        self.depth += 1;
                        br.push(format!("jump sum@{pc:#x}"));
                        if let Some((s2, p2)) = self.jump(sb, &s, &facts) {
                            self.run(s2, p2, facts, br, Vec::new(), true);
                        } else {
                            self.out.push(PathEnd {
                                end: "cannot bind jump exit variables".into(),
                                pc,
                                branches: br,
                                state: None,
                            });
                        }
                        self.depth -= 1;
                        return;
                    }
                }
                self.out.push(PathEnd {
                    end: "stop".into(),
                    pc,
                    branches: br,
                    state: Some((s, facts)),
                });
                return;
            }
            first = false;
            if let Some((_, outs)) = self.ccs.iter().find(|c| c.0 == pc).cloned() {
                // a contract (Gen `CallC.post`): results as functions of a0..a2, the rest kept
                let T::Lit(r) = s.regs[1].clone() else {
                    self.out.push(PathEnd {
                        end: "contract call without a literal return address".into(),
                        pc,
                        branches: br,
                        state: None,
                    });
                    return;
                };
                let (a0, a1, a2) = (s.regs[10].clone(), s.regs[11].clone(), s.regs[12].clone());
                if self.emit_replay {
                    self.replay_calls.insert(format!(
                        "({pc:#x}#64, {}, {}, {}, {})",
                        replay_path(&facts),
                        crate::certificate::lean(&a0),
                        crate::certificate::lean(&a1),
                        crate::certificate::lean(&a2)
                    ));
                    self.replay_call_entries
                        .insert(replay_entry(self.depth, pc, &s, &facts));
                }
                for (_, condition) in self.contract_pre.iter().filter(|(entry, _)| *entry == pc) {
                    let args =
                        BTreeMap::from([(10, a0.clone()), (11, a1.clone()), (12, a2.clone())]);
                    let Some(goal) = subst(condition, &args) else {
                        eprintln!("{pc:#x}: cannot instantiate contract precondition");
                        self.unproved_contract_pre = true;
                        continue;
                    };
                    let status = match sat(&facts, &T::Bnot(b(goal.clone()))) {
                        Some(false) => {
                            if self.emit_replay {
                                self.replay_facts.insert(replay_smt_fact(&facts, &goal));
                                if let Some(term) = signed_word32_bound(&goal) {
                                    self.replay_word32.insert(crate::certificate::lean(term));
                                }
                            }
                            "entailed"
                        }
                        Some(true) => {
                            self.unproved_contract_pre = true;
                            "counterexample"
                        }
                        None => {
                            self.unproved_contract_pre = true;
                            "unknown"
                        }
                    };
                    eprintln!(
                        "{pc:#x} (return {r:#x}): contract precondition {status}: {}",
                        show(&goal, &self.names)
                    );
                }
                eprintln!(
                    "{pc:#x} contract args {} / {} / {}",
                    show(&a0, &self.names),
                    show(&a1, &self.names),
                    show(&a2, &self.names)
                );
                for (rr, k) in &outs {
                    s.regs[*rr as usize] = T::Uf(*k, b(a0.clone()), b(a1.clone()), b(a2.clone()));
                }
                pc = r;
                continue;
            }
            if self.calls.contains(&pc) && std::env::var_os("NC_EXPLORE_INLINE").is_some() {
                // explored into (as Lean's exploration does): its own pcs counted afresh
                seen.clear();
            } else if self.calls.contains(&pc) {
                if self.emit_values {
                    self.out.push(PathEnd {
                        end: "callee has no symbolic result contract".into(),
                        pc,
                        branches: br,
                        state: None,
                    });
                    return;
                }
                // a summarized call: the caller-saved registers become unknown, back at `ra`
                let ra = s.regs[1].clone();
                let T::Lit(r) = ra else {
                    self.out.push(PathEnd {
                        end: "call without a literal return address".into(),
                        pc,
                        branches: br,
                        state: None,
                    });
                    return;
                };
                for rr in [5usize, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31] {
                    s.regs[rr] = self.fresh(&format!("call{pc:x}.r{r:x}.x{rr}"));
                }
                pc = r;
                continue;
            }
            if seen.contains(&pc) {
                self.out.push(PathEnd {
                    end: "LOOP (pc revisited within the segment)".into(),
                    pc,
                    branches: br,
                    state: None,
                });
                return;
            }
            seen.push(pc);
            if self.budget == 0 {
                self.out.push(PathEnd {
                    end: "out of budget".into(),
                    pc,
                    branches: br,
                    state: None,
                });
                return;
            }
            self.budget -= 1;
            let Some(i) = (self.fetch)(pc) else {
                self.out.push(PathEnd {
                    end: "no instruction (left the code)".into(),
                    pc,
                    branches: br,
                    state: None,
                });
                return;
            };
            let g = |s: &St8, r: nocompiler_rv::isa::Reg| s.regs[r.0 as usize].clone();
            let mut next = pc + 4;
            let mut set: Option<(u8, T)> = None;
            match i {
                Instr::Lui(rd, imm) => {
                    set = Some((rd.0, lit((((imm.value as u64) << 12) as i32) as i64 as u64)))
                }
                Instr::Auipc(rd, imm) => {
                    set = Some((
                        rd.0,
                        lit(pc.wrapping_add((((imm.value as u64) << 12) as i32) as i64 as u64)),
                    ))
                }
                Instr::Jal(rd, imm) => {
                    set = Some((rd.0, lit(pc + 4)));
                    next = pc.wrapping_add(imm.signed() as u64);
                }
                Instr::Jalr(rd, rs1, imm) => {
                    let t = add(g(&s, rs1), imm.signed() as u64);
                    let T::Lit(x) = t else {
                        self.out.push(PathEnd {
                            end: format!("indirect jump to {}", show(&t, &self.names)),
                            pc,
                            branches: br,
                            state: None,
                        });
                        return;
                    };
                    set = Some((rd.0, lit(pc + 4)));
                    next = x & !1;
                }
                Instr::Branch(op, a, c, imm) => {
                    let target = pc.wrapping_add(imm.signed() as u64);
                    let cond = T::Br(op.mnemonic().into(), b(g(&s, a)), b(g(&s, c)));
                    let neg = T::Bnot(b(cond.clone()));
                    let rf = relevant(&facts, &cond);
                    let ct = sat(&rf, &cond);
                    let cf = sat(&rf, &neg);
                    if self.emit_replay {
                        let proved = if ct == Some(false) {
                            Some(&neg)
                        } else if cf == Some(false) {
                            Some(&cond)
                        } else {
                            None
                        };
                        if let Some(goal) = proved {
                            self.replay_branches.insert(format!(
                                "({pc:#x}#64, {}, {})",
                                replay_path(&facts),
                                crate::certificate::lean(goal)
                            ));
                            replay_control_fact(
                                &facts,
                                goal,
                                &mut self.replay_facts,
                                &mut self.replay_hints,
                            );
                            replay_set_on_less(
                                &facts,
                                goal,
                                &mut self.replay_facts,
                                &mut self.replay_hints,
                            );
                            self.replay_facts.insert(replay_smt_fact(&rf, goal));
                        }
                    }
                    let txt = show(&cond, &self.names);
                    eprintln!("{pc:#x} {ct:?}/{cf:?} {}", &txt[..txt.len().min(160)]);
                    if sound() {
                        part::facts(|f| *f.borrow_mut() = facts.clone());
                        match (ct, cf) {
                            (Some(false), _) => oblige("branch", &neg),
                            (_, Some(false)) => oblige("branch", &cond),
                            _ => {}
                        }
                    }
                    match (ct, cf) {
                        (Some(false), _) => {
                            br.push(format!("{pc:#x} {txt}: false (SMT)"));
                            next = pc + 4;
                        }
                        (_, Some(false)) => {
                            br.push(format!("{pc:#x} {txt}: true (SMT)"));
                            next = target;
                        }
                        _ => {
                            let mut f1 = facts.clone();
                            f1.push(cond);
                            let mut b1 = br.clone();
                            b1.push(format!("{pc:#x} {txt}: both ({ct:?}/{cf:?}) → taken"));
                            self.run(s.clone(), target, f1, b1, seen.clone(), false);
                            facts.push(neg);
                            br.push(format!("{pc:#x} {txt}: both → not taken"));
                        }
                    }
                }
                Instr::Load(op, rd, rs1, imm) => {
                    let a = add(g(&s, rs1), imm.signed() as u64);
                    let n = match op {
                        LdOp::Lb => "lb",
                        LdOp::Lh => "lh",
                        LdOp::Lw => "lw",
                        LdOp::Ld => "ld",
                        LdOp::Lbu => "lbu",
                        LdOp::Lhu => "lhu",
                        LdOp::Lwu => "lwu",
                    };
                    if sound() {
                        part::facts(|f| *f.borrow_mut() = facts.clone());
                    }
                    let value = load_with(n, &s.mem, &a, |store, width| {
                        self.emit_replay
                            && (replay_stack_access(
                                &facts,
                                (store, width),
                                (&a, ld_width(n).0),
                                &mut self.replay_facts,
                                &mut self.replay_hints,
                            ) || replay_disjoint(
                                &facts,
                                (store, width),
                                (&a, ld_width(n).0),
                                &mut self.replay_facts,
                            ))
                    });
                    set = Some((rd.0, value));
                }
                Instr::Store(op, rs1, rs2, imm) => {
                    let a = add(g(&s, rs1), imm.signed() as u64);
                    let w = match op {
                        StOp::Sb => 1,
                        StOp::Sh => 2,
                        StOp::Sw => 4,
                        StOp::Sd => 8,
                    };
                    s.mem = T::St(w, b(s.mem.clone()), b(a), b(g(&s, rs2)));
                }
                Instr::IOp(op, rd, rs1, imm) => {
                    let k = imm.signed() as u64;
                    let x = g(&s, rs1);
                    let v = match op {
                        IOp::Addi => add(x, k),
                        IOp::Slti => T::Rop("slt".into(), b(x), b(lit(k))),
                        IOp::Sltiu => T::Rop("sltu".into(), b(x), b(lit(k))),
                        IOp::Xori => T::Rop("xor".into(), b(x), b(lit(k))),
                        IOp::Ori => T::Rop("or".into(), b(x), b(lit(k))),
                        IOp::Andi => T::Rop("and".into(), b(x), b(lit(k))),
                    };
                    set = Some((rd.0, v));
                }
                Instr::Shift(op, rd, rs1, imm) => {
                    let n = match op {
                        ShOp::Slli => "slli",
                        ShOp::Srli => "srli",
                        ShOp::Srai => "srai",
                        ShOp::Rori => "rori",
                        ShOp::Slliuw => "slliuw",
                    };
                    set = Some((
                        rd.0,
                        T::Sh(n.into(), b(g(&s, rs1)), (imm.value & 63) as u64),
                    ));
                }
                Instr::ShiftW(op, rd, rs1, imm) => {
                    let n = match op {
                        ShWOp::Slliw => "slliw",
                        ShWOp::Srliw => "srliw",
                        ShWOp::Sraiw => "sraiw",
                        ShWOp::Roriw => "roriw",
                    };
                    set = Some((
                        rd.0,
                        T::Shw(n.into(), b(g(&s, rs1)), (imm.value & 31) as u64),
                    ));
                }
                Instr::Addiw(rd, rs1, imm) => {
                    set = Some((
                        rd.0,
                        T::Rwop("addw".into(), b(g(&s, rs1)), b(lit(imm.signed() as u64))),
                    ))
                }
                Instr::ROp(op, rd, a, c) => {
                    set = Some((rd.0, T::Rop(op.mnemonic().into(), b(g(&s, a)), b(g(&s, c)))))
                }
                Instr::RWOp(op, rd, a, c) => {
                    set = Some((
                        rd.0,
                        T::Rwop(op.mnemonic().into(), b(g(&s, a)), b(g(&s, c))),
                    ))
                }
                Instr::UOp(op, rd, a) => {
                    set = Some((rd.0, T::Uop(op.mnemonic().into(), b(g(&s, a)))))
                }
                Instr::Ecall | Instr::Unimp => {
                    self.out.push(PathEnd {
                        end: "ecall/unimp".into(),
                        pc,
                        branches: br,
                        state: None,
                    });
                    return;
                }
            }
            if let Some((rd, v)) = set {
                if rd != 0 {
                    s.regs[rd as usize] = v;
                }
            }
            pc = next;
        }
    }
}

/// Explore side `side` (0 = L, 1 = R) of reorder block `ix` of the certificate.
pub(crate) fn explore(
    raw: &Raw,
    ix: usize,
    side: usize,
    fetch: &dyn Fn(u64) -> Option<Instr>,
    budget: usize,
    exit_cut: Option<SubCut>,
    output: Output,
) -> Result<String, String> {
    begin_exploration();
    // collect the certificate rows of the loads passed by a disjointness from the start: the
    // exploration (the cuts' memories included) passes loads over stores the Lean check must pass too
    part::replay_reads(|replay| {
        replay.replace(matches!(output, Output::Replay).then(ReadReplay::default));
    });
    part::replaying(|r| r.set(matches!(output, Output::Replay)));
    let emit_values = !matches!(output, Output::Diagnostics);
    let ro = raw.reorders.get(ix).ok_or("no such reorder block")?;
    if let Some(o) = &ro.out {
        let (ob, _) = split(o);
        part::out(|x| *x.borrow_mut() = Some(ob));
    }
    let mut names: BTreeMap<u64, String> = ro.names.iter().map(|(n, i)| (*i, n.clone())).collect();
    names.insert(1, "M1".into());
    let mem = T::Mvar(1);
    let mut regs: Vec<T> = (0..32u64).map(T::Var).collect();
    regs[0] = lit(0);
    for r in &ro.free[side] {
        regs[*r as usize] = T::Hv(side == 1, *r);
    }
    for (r, e) in &ro.regs[side] {
        regs[*r as usize] = e.clone();
    }
    let mut facts: Vec<T> = ro.facts[side].clone();
    // sound mode: the slots as Lean's cut has them (`cutMem`: stored over `M1`, the first slot
    // outermost), so a slot read is the cut's variable, spelled as Lean's exploration spells it
    let mem = if sound() || emit_values {
        ro.slots[side].iter().rev().fold(mem, |m, (a, w, v)| {
            T::St(*w, b(m), b(a.clone()), b(v.clone()))
        })
    } else {
        mem
    };
    for (a, w, v) in ro.slots[side].iter().filter(|_| !sound() && !emit_values) {
        let op = match w {
            1 => "lbu",
            2 => "lhu",
            4 => "lwu",
            _ => "ld",
        };
        facts.push(T::Br(
            "beq".into(),
            b(T::Ld(op.into(), b(mem.clone()), b(a.clone()))),
            b(v.clone()),
        ));
    }
    let sums: Vec<&SumBlock> = raw.sums.iter().filter(|sb| sb.side == side).collect();
    let mut stops = vec![ro.head[side], ro.exit[side]];
    if let Some(e) = &exit_cut {
        stops.push(e.pc);
    }
    stops.extend(sums.iter().map(|sb| sb.head));
    let mut cx = Ctx {
        fetch,
        calls: &raw.calls,
        ccs: raw
            .contracts
            .iter()
            .filter(|c| c.0 == side)
            .map(|c| (c.1, c.2.clone()))
            .collect(),
        contract_pre: raw
            .contract_pre
            .iter()
            .filter(|(s, _, _)| *s == side)
            .map(|(_, entry, condition)| (*entry, condition.clone()))
            .collect(),
        stops,
        sums,
        names,
        fresh: 0,
        tags: BTreeMap::new(),
        budget,
        out: Vec::new(),
        depth: 0,
        emit_values,
        emit_replay: matches!(output, Output::Replay),
        unproved_contract_pre: false,
        replay_facts: BTreeSet::new(),
        replay_branches: BTreeSet::new(),
        replay_hints: BTreeSet::new(),
        replay_word32: BTreeSet::new(),
        replay_calls: BTreeSet::new(),
        replay_call_entries: BTreeSet::new(),
        replay_jump_entries: BTreeSet::new(),
    };
    let start = St8 {
        regs,
        mem,
        map_frames: Vec::new(),
    };
    let start = Start {
        state: start.clone(),
        facts: facts.clone(),
        nstart: facts.len(),
    };
    cx.run(
        start.state.clone(),
        ro.head[side],
        facts,
        Vec::new(),
        Vec::new(),
        true,
    );
    if emit_values {
        return values(cx, ro, side, start, output);
    }
    diagnostics(cx, ix, ro, side, start, exit_cut.as_ref())
}

/// The head cut of side `side` of `raw`'s reorder block `ix`, as an exit cut.
pub(crate) fn head_as_exit(raw: &Raw, ix: usize, side: usize) -> Result<SubCut, String> {
    let ro = raw.reorders.get(ix).ok_or("no such reorder block")?;
    let mut regs = ro.regs[side].clone();
    for r in &ro.free[side] {
        regs.retain(|q| q.0 != *r);
    }
    Ok(SubCut {
        pc: ro.head[side],
        regs,
        free: ro.free[side].clone(),
        slots: ro.slots[side].clone(),
        facts: ro.facts[side].clone(),
        fuel: 0,
    })
}
