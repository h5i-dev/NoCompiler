//! The Rust explorer of a `reorder` block's side: the paths from the loop head to the next head
//! visit, the exit or a `sum`/`map` jump (and on from the jump's exit), as the Lean checker
//! explores them (`Reorder.Spec.go`), with every undecided branch decided by the SMT solvers
//! under the head's facts and the path. It reports, per path, its end and its branches, and stops
//! a path at once at a pc it revisits within a segment (a loop the certificate does not summarize)
//! instead of unrolling it. A diagnosis tool: Lean's check is what proves.

use crate::relcert::SubCut;
use crate::relcert::{Raw, Reorder, SumBlock, T, text};
use nocompiler_rv::isa::{IOp, Instr, LdOp, ShOp, ShWOp, StOp};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) enum Output {
    Diagnostics,
    Values,
    Replay,
}

fn b(t: T) -> Box<T> {
    Box::new(t)
}
fn lit(w: u64) -> T {
    T::Lit(w)
}
fn add(a: T, c: u64) -> T {
    if c == 0 {
        return a;
    }
    match a {
        T::Lit(x) => T::Lit(x.wrapping_add(c)),
        T::Rop(o, x, y) if o == "add" && matches!(*y, T::Lit(_)) => {
            let T::Lit(k) = *y else { unreachable!() };
            add(*x, k.wrapping_add(c))
        }
        a => T::Rop("add".into(), b(a), b(lit(c))),
    }
}

// ------------------------------------------------------------------------------- SMT-LIB

#[derive(Default)]
struct Enc {
    decls: BTreeSet<String>,
}

fn bv(w: u64) -> String {
    format!("(_ bv{w} 64)")
}

impl Enc {
    fn var(&mut self, n: String, sort: &str) -> String {
        self.decls.insert(format!("(declare-fun {n} () {sort})"));
        n
    }
    fn uf2(&mut self, op: &str, a: String, c: String) -> String {
        let n = format!("uf_{op}");
        self.decls.insert(format!(
            "(declare-fun {n} ((_ BitVec 64) (_ BitVec 64)) (_ BitVec 64))"
        ));
        format!("({n} {a} {c})")
    }
    fn lo(x: &str) -> String {
        format!("((_ extract 31 0) {x})")
    }
    fn sx32(x: String) -> String {
        format!("((_ sign_extend 32) {x})")
    }
    fn w(&mut self, t: &T) -> String {
        match t {
            T::Var(i) => self.var(format!("v{i}"), "(_ BitVec 64)"),
            T::Hv(s, r) => self.var(format!("h{}_{r}", *s as u8), "(_ BitVec 64)"),
            T::Lit(x) => bv(*x),
            T::Rop(op, a, c) => {
                let (x, y) = (self.w(a), self.w(c));
                match op.as_str() {
                    "add" => format!("(bvadd {x} {y})"),
                    "sub" => format!("(bvsub {x} {y})"),
                    "mul" => format!("(bvmul {x} {y})"),
                    "and" => format!("(bvand {x} {y})"),
                    "or" => format!("(bvor {x} {y})"),
                    "xor" => format!("(bvxor {x} {y})"),
                    "sll" => format!("(bvshl {x} (bvand {y} {}))", bv(63)),
                    "srl" => format!("(bvlshr {x} (bvand {y} {}))", bv(63)),
                    "sra" => format!("(bvashr {x} (bvand {y} {}))", bv(63)),
                    "slt" => format!("(ite (bvslt {x} {y}) {} {})", bv(1), bv(0)),
                    "sltu" => format!("(ite (bvult {x} {y}) {} {})", bv(1), bv(0)),
                    "andn" => format!("(bvand {x} (bvnot {y}))"),
                    "orn" => format!("(bvor {x} (bvnot {y}))"),
                    "xnor" => format!("(bvnot (bvxor {x} {y}))"),
                    "sh1add" => format!("(bvadd (bvshl {x} {}) {y})", bv(1)),
                    "sh2add" => format!("(bvadd (bvshl {x} {}) {y})", bv(2)),
                    "sh3add" => format!("(bvadd (bvshl {x} {}) {y})", bv(3)),
                    "max" => format!("(ite (bvslt {x} {y}) {y} {x})"),
                    "min" => format!("(ite (bvslt {x} {y}) {x} {y})"),
                    "maxu" => format!("(ite (bvult {x} {y}) {y} {x})"),
                    "minu" => format!("(ite (bvult {x} {y}) {x} {y})"),
                    "divu" => format!("(ite (= {y} {}) {} (bvudiv {x} {y}))", bv(0), bv(u64::MAX)),
                    "remu" => format!("(ite (= {y} {}) {x} (bvurem {x} {y}))", bv(0)),
                    "div" => format!("(ite (= {y} {}) {} (bvsdiv {x} {y}))", bv(0), bv(u64::MAX)),
                    "rem" => format!("(ite (= {y} {}) {x} (bvsrem {x} {y}))", bv(0)),
                    _ => self.uf2(op, x, y),
                }
            }
            T::Rwop(op, a, c) => {
                let (x, y) = (self.w(a), self.w(c));
                let (lx, ly) = (Self::lo(&x), Self::lo(&y));
                let k31 = "(_ bv31 32)";
                match op.as_str() {
                    "addw" => Self::sx32(format!("(bvadd {lx} {ly})")),
                    "subw" => Self::sx32(format!("(bvsub {lx} {ly})")),
                    "mulw" => Self::sx32(format!("(bvmul {lx} {ly})")),
                    "sllw" => Self::sx32(format!("(bvshl {lx} (bvand {ly} {k31}))")),
                    "srlw" => Self::sx32(format!("(bvlshr {lx} (bvand {ly} {k31}))")),
                    "sraw" => Self::sx32(format!("(bvashr {lx} (bvand {ly} {k31}))")),
                    "divw" => Self::sx32(format!(
                        "(ite (= {ly} (_ bv0 32)) (_ bv4294967295 32) (bvsdiv {lx} {ly}))"
                    )),
                    "divuw" => Self::sx32(format!(
                        "(ite (= {ly} (_ bv0 32)) (_ bv4294967295 32) (bvudiv {lx} {ly}))"
                    )),
                    "remw" => {
                        Self::sx32(format!("(ite (= {ly} (_ bv0 32)) {lx} (bvsrem {lx} {ly}))"))
                    }
                    "remuw" => {
                        Self::sx32(format!("(ite (= {ly} (_ bv0 32)) {lx} (bvurem {lx} {ly}))"))
                    }
                    "adduw" => format!("(bvadd ((_ zero_extend 32) {lx}) {y})"),
                    "sh1adduw" => {
                        format!("(bvadd (bvshl ((_ zero_extend 32) {lx}) {}) {y})", bv(1))
                    }
                    "sh2adduw" => {
                        format!("(bvadd (bvshl ((_ zero_extend 32) {lx}) {}) {y})", bv(2))
                    }
                    "sh3adduw" => {
                        format!("(bvadd (bvshl ((_ zero_extend 32) {lx}) {}) {y})", bv(3))
                    }
                    _ => self.uf2(op, x, y),
                }
            }
            T::Uop(op, a) => {
                let x = self.w(a);
                match op.as_str() {
                    "sextb" => format!("((_ sign_extend 56) ((_ extract 7 0) {x}))"),
                    "sexth" => format!("((_ sign_extend 48) ((_ extract 15 0) {x}))"),
                    "zexth" => format!("((_ zero_extend 48) ((_ extract 15 0) {x}))"),
                    _ => self.uf2(op, x, bv(0)),
                }
            }
            T::Sh(op, a, n) => {
                let x = self.w(a);
                let n = n & 63;
                match op.as_str() {
                    "slli" => format!("(bvshl {x} {})", bv(n)),
                    "srli" => format!("(bvlshr {x} {})", bv(n)),
                    "srai" => format!("(bvashr {x} {})", bv(n)),
                    "rori" => format!("((_ rotate_right {n}) {x})"),
                    "slliuw" => format!("(bvshl ((_ zero_extend 32) {}) {})", Self::lo(&x), bv(n)),
                    _ => self.uf2(op, x, bv(n)),
                }
            }
            T::Shw(op, a, n) => {
                let x = self.w(a);
                let lx = Self::lo(&x);
                let n = n & 31;
                let k = format!("(_ bv{n} 32)");
                match op.as_str() {
                    "slliw" => Self::sx32(format!("(bvshl {lx} {k})")),
                    "srliw" => Self::sx32(format!("(bvlshr {lx} {k})")),
                    "sraiw" => Self::sx32(format!("(bvashr {lx} {k})")),
                    "roriw" => Self::sx32(format!("((_ rotate_right {n}) {lx})")),
                    _ => self.uf2(op, x, bv(n)),
                }
            }
            T::Uf(k, a, c, d) => {
                let (x, y, z) = (self.w(a), self.w(c), self.w(d));
                let n = format!("uf{k}");
                self.decls.insert(format!(
                    "(declare-fun {n} ((_ BitVec 64) (_ BitVec 64) (_ BitVec 64)) (_ BitVec 64))"
                ));
                format!("({n} {x} {y} {z})")
            }
            T::Ld(op, m, a) => {
                let (m, x) = (self.m(m), self.w(a));
                let (n, signed) = match op.as_str() {
                    "lb" => (1, true),
                    "lbu" => (1, false),
                    "lh" => (2, true),
                    "lhu" => (2, false),
                    "lw" => (4, true),
                    "lwu" => (4, false),
                    _ => (8, false),
                };
                let mut bytes: Vec<String> = (0..n)
                    .map(|i| format!("(select {m} (bvadd {x} {}))", bv(i)))
                    .collect();
                bytes.reverse();
                let v = if n == 1 {
                    bytes[0].clone()
                } else {
                    format!("(concat {})", bytes.join(" "))
                };
                if n == 8 {
                    v
                } else if signed {
                    format!("((_ sign_extend {}) {v})", 64 - 8 * n)
                } else {
                    format!("((_ zero_extend {}) {v})", 64 - 8 * n)
                }
            }
            T::B2w(c) => format!("(ite {} {} {})", self.bo(c), bv(1), bv(0)),
            T::Ite(c, x, y) => format!("(ite {} {} {})", self.bo(c), self.w(x), self.w(y)),
            T::Blit(x) => bv(*x as u64),
            other => self.var(
                format!("bad_{}", text(other, &BTreeMap::new(), 0).len()),
                "(_ BitVec 64)",
            ),
        }
    }
    fn bo(&mut self, t: &T) -> String {
        match t {
            T::Blit(x) => x.to_string(),
            T::Bnot(c) => format!("(not {})", self.bo(c)),
            T::Br(op, a, c) => {
                let (x, y) = (self.w(a), self.w(c));
                match op.as_str() {
                    "beq" => format!("(= {x} {y})"),
                    "bne" => format!("(not (= {x} {y}))"),
                    "blt" => format!("(bvslt {x} {y})"),
                    "bge" => format!("(not (bvslt {x} {y}))"),
                    "bltu" => format!("(bvult {x} {y})"),
                    _ => format!("(not (bvult {x} {y}))"),
                }
            }
            T::Ite(c, x, y) => format!("(ite {} {} {})", self.bo(c), self.bo(x), self.bo(y)),
            t => format!("(not (= {} {}))", self.w(t), bv(0)),
        }
    }
    fn m(&mut self, t: &T) -> String {
        match t {
            T::Mvar(j) => self.var(format!("m{j}"), "(Array (_ BitVec 64) (_ BitVec 8))"),
            T::St(n, m, a, v) => {
                let (mut s, x, y) = (self.m(m), self.w(a), self.w(v));
                for i in 0..*n {
                    s = format!(
                        "(store {s} (bvadd {x} {}) ((_ extract {} {}) {y}))",
                        bv(i),
                        8 * i + 7,
                        8 * i
                    );
                }
                s
            }
            T::Ite(c, x, y) => format!("(ite {} {} {})", self.bo(c), self.m(x), self.m(y)),
            _ => self.var("mbad".into(), "(Array (_ BitVec 64) (_ BitVec 8))"),
        }
    }
}

fn smt_script(facts: &[T], c: &T, named: bool) -> String {
    let mut e = Enc::default();
    let fs: Vec<String> = facts.iter().map(|f| e.bo(f)).collect();
    let g = e.bo(c);
    let mut s = String::new();
    if named {
        s += "(set-option :produce-unsat-cores true)\n";
    }
    s += "(set-logic QF_ABV)\n";
    for d in &e.decls {
        s += d;
        s += "\n";
    }
    for (i, f) in fs.into_iter().enumerate() {
        if named {
            s += &format!("(assert (! {f} :named premise{i}))\n");
        } else {
            s += &format!("(assert {f})\n");
        }
    }
    s += &format!("(assert {g})\n(check-sat)\n");
    if named {
        s += "(get-unsat-core)\n";
    }
    s
}

/// Whether `facts ∧ c` is satisfiable: `Some(false)` unsat, `Some(true)` sat, `None` unknown.
fn sat(facts: &[T], c: &T) -> Option<bool> {
    let s = smt_script(facts, c, false);
    if let Ok(d) = std::env::var("NC_EXPLORE_DUMP") {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static N: AtomicUsize = AtomicUsize::new(0);
        let _ = std::fs::write(
            format!("{d}/q{}.smt2", N.fetch_add(1, Ordering::Relaxed)),
            &s,
        );
    }
    let t = std::env::var("NC_EXPLORE_T")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(30);
    match crate::smt::solve(&s, t).as_str() {
        "sat" => Some(true),
        "unsat" => Some(false),
        _ => None,
    }
}

// --------------------------------------------------------------------------- exploration

#[derive(Clone)]
struct St8 {
    regs: Vec<T>,
    mem: T,
    map_frames: Vec<MapFrame>,
}

#[derive(Clone)]
struct MapFrame {
    fresh: u64,
    before: T,
    base: T,
    size: T,
}
/// One explored path.
pub struct PathEnd {
    pub end: String,
    pub pc: u64,
    pub branches: Vec<String>,
    /// at a stop: the state and the path's facts
    state: Option<(St8, Vec<T>)>,
}

struct Ctx<'a> {
    fetch: &'a dyn Fn(u64) -> Option<Instr>,
    calls: &'a [u64],
    /// this side's contracts: entry, result registers and their function numbers
    ccs: Vec<(u64, Vec<(u8, u64)>)>,
    contract_pre: Vec<(u64, T)>,
    stops: Vec<u64>,
    sums: Vec<&'a SumBlock>,
    names: BTreeMap<u64, String>,
    fresh: u64,
    tags: BTreeMap<String, u64>,
    budget: usize,
    out: Vec<PathEnd>,
    depth: usize,
    emit_values: bool,
    emit_replay: bool,
    unproved_contract_pre: bool,
    replay_facts: BTreeSet<String>,
    replay_branches: BTreeSet<String>,
    replay_hints: BTreeSet<String>,
    replay_word32: BTreeSet<String>,
    replay_calls: BTreeSet<String>,
    replay_call_entries: BTreeSet<String>,
    replay_jump_entries: BTreeSet<String>,
}

fn show(t: &T, names: &BTreeMap<u64, String>) -> String {
    let s = text(t, names, 0);
    if s.len() > 300 {
        format!("{}…", &s[..300])
    } else {
        s
    }
}

impl Ctx<'_> {
    /// A fresh variable named by its tag and the jump depth (as Lean's `fb d`), so that paths
    /// that jump alike share it.
    fn fresh(&mut self, tag: &str) -> T {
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
    fn run(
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
                        crate::relcert::lean(&a0),
                        crate::relcert::lean(&a1),
                        crate::relcert::lean(&a2)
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
                                    self.replay_word32.insert(crate::relcert::lean(term));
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
                                crate::relcert::lean(goal)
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
                        FACTS.with(|f| *f.borrow_mut() = facts.clone());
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
                        FACTS.with(|f| *f.borrow_mut() = facts.clone());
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

    /// A sum jump at its head: the sum's variables from the head equations, the exit state.
    fn jump(&mut self, sb: &SumBlock, s: &St8, facts: &[T]) -> Option<(St8, u64)> {
        if sound() {
            FACTS.with(|current| *current.borrow_mut() = facts.to_vec());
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

/// A map jump keeps pending stores above the memory supplied by its contract.
fn rebase_mem(mem: &T, fresh: u64) -> T {
    match mem {
        T::St(width, old, addr, value) => T::St(
            *width,
            b(rebase_mem(old, fresh)),
            addr.clone(),
            value.clone(),
        ),
        _ => T::Mvar(fresh),
    }
}

/// `(base, offset)` of an address term `base + k` (`k` a literal), else `(t, 0)`.
fn split(t: &T) -> (T, u64) {
    match t {
        T::Rop(o, a, c) if o == "add" || o == "sub" => match &**c {
            T::Lit(k) => {
                let (b0, k0) = split(a);
                let k = if o == "add" { *k } else { k.wrapping_neg() };
                (b0, k0.wrapping_add(k))
            }
            _ => (t.clone(), 0),
        },
        T::Lit(k) => (T::Lit(0), *k),
        _ => (t.clone(), 0),
    }
}

fn ld_width(op: &str) -> (u64, bool) {
    match op {
        "lb" => (1, true),
        "lbu" => (1, false),
        "lh" => (2, true),
        "lhu" => (2, false),
        "lw" => (4, true),
        "lwu" => (4, false),
        _ => (8, false),
    }
}

#[derive(Default)]
struct ReadReplay {
    facts: BTreeSet<String>,
    hints: BTreeSet<String>,
}

thread_local! {
    /// the current path's facts (sound mode: loads past stores decided by SMT under them)
    static FACTS: std::cell::RefCell<Vec<T>> = const { std::cell::RefCell::new(Vec::new()) };
    /// the decisions the Lean check must accept: claim (Lean syntax) -> uses
    static OBLS: std::cell::RefCell<BTreeMap<String, usize>> = const { std::cell::RefCell::new(BTreeMap::new()) };
}

thread_local! {
    /// replay output: a load passes a store only with certificate rows (`load_with`)
    static REPLAYING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

thread_local! {
    static LEMS: std::cell::RefCell<Vec<T>> = const { std::cell::RefCell::new(Vec::new()) };
}

fn with_lems<R>(l: &[T], f: impl FnOnce() -> R) -> R {
    LEMS.with(|x| *x.borrow_mut() = l.to_vec());
    let r = f();
    LEMS.with(|x| x.borrow_mut().clear());
    r
}

fn sound() -> bool {
    std::env::var_os("NC_EXPLORE_SOUND").is_some()
}

/// The atoms (variables, memories, loads) of a term.
fn atoms_of(t: &T, out: &mut Vec<String>) {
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
fn relevant(facts: &[T], c: &T) -> Vec<T> {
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

thread_local! {
    static MEMO: std::cell::RefCell<BTreeMap<String, bool>> = const { std::cell::RefCell::new(BTreeMap::new()) };
    static REPLAY_MEMO: std::cell::RefCell<BTreeMap<String, String>> = const { std::cell::RefCell::new(BTreeMap::new()) };
    /// `replay_disjoint`: the disjointness literals found per path facts, store and load
    static DISJOINT_MEMO: std::cell::RefCell<BTreeMap<String, Vec<T>>> = const { std::cell::RefCell::new(BTreeMap::new()) };
    static REPLAY_READS: std::cell::RefCell<Option<ReadReplay>> =
        const { std::cell::RefCell::new(None) };
    /// `replay_gap`: the Lean `GapRow`s of loads separated from stores by modular gaps
    static REPLAY_GAPS: std::cell::RefCell<BTreeSet<String>> =
        const { std::cell::RefCell::new(BTreeSet::new()) };
    /// `replay_gap` per path, store and load: the row with the entries and hints it added
    static GAP_MEMO: std::cell::RefCell<GapMemo> = const { std::cell::RefCell::new(BTreeMap::new()) };
}

/// `facts ⊢ c`, by SMT over the relevant facts, memoised.
fn holds(facts: &[T], c: &T) -> bool {
    let fs = relevant(facts, c);
    let key = format!("{c:?}|{fs:?}");
    if let Some(r) = MEMO.with(|m| m.borrow().get(&key).copied()) {
        return r;
    }
    let r = sat(&fs, &T::Bnot(b(c.clone()))) == Some(false);
    MEMO.with(|m| m.borrow_mut().insert(key, r));
    r
}

fn oblige(kind: &str, c: &T) {
    // with its premises: the relevant facts of the path (a Lean table entry `(P, c, true)`)
    let facts = FACTS.with(|f| f.borrow().clone());
    let mut fs = relevant(&facts, c);
    // the region lemmas the decision used: premises too (entries of their own table)
    fs.extend(LEMS.with(|l| l.borrow().clone()));
    let ps: Vec<String> = fs
        .iter()
        .map(|f| format!("({}, true)", crate::relcert::lean(f)))
        .collect();
    let k = format!(
        "{kind} ([{}], {}, true)",
        ps.join(", "),
        crate::relcert::lean(c)
    );
    OBLS.with(|o| *o.borrow_mut().entry(k).or_insert(0) += 1);
}

fn replay_fact(premises: &[T], goal: &T) -> String {
    format!(
        "({}, {}, true)",
        replay_path(premises),
        crate::relcert::lean(goal)
    )
}

fn replay_path(facts: &[T]) -> String {
    let literals = facts
        .iter()
        .map(|p| format!("({}, true)", crate::relcert::lean(p)))
        .collect::<Vec<_>>()
        .join(", ");
    format!("[{literals}]")
}

fn replay_entry(depth: usize, pc: u64, state: &St8, facts: &[T]) -> String {
    let regs = state
        .regs
        .iter()
        .map(crate::relcert::lean)
        .collect::<Vec<_>>();
    format!(
        "({depth}, {{ pc := some {pc:#x}#64, regs := fun r => (#[{}] : Array Tm)[r]?.getD (.var r), mem := {} }}, ({} : Path).map normLit)",
        regs.join(", "),
        crate::relcert::lean(&state.mem),
        replay_path(facts)
    )
}

/// A load at `a` (`w` bytes) passing a store at `sa` (`sw` bytes): the literals of the case of
/// Lean's `disjLits` that holds under the path facts, each a table row whose premises are the
/// facts the solver needed (`replay_smt_fact`), checked in Lean by its cutting-plane certificate
/// (`certRowsOk`). False when no case holds: the load then has no certificate to pass the store.
fn replay_disjoint(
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
fn disjoint_rows(facts: &[T], (sa, sw): (&T, u64), (a, w): (&T, u64)) -> Option<Vec<String>> {
    let key = format!("disjoint {facts:?} {sa:?} {sw} {a:?} {w}");
    let what = || format!("store {sa:?} w{sw} read {a:?} w{w}");
    let lits = prof("disjoint", what, || {
        match DISJOINT_MEMO.with(|m| m.borrow().get(&key).cloned()) {
            Some(lits) => lits,
            None => {
                let mut map = BTreeMap::new();
                let fs: Vec<T> = facts.iter().map(|f| opaque(f, &mut map)).collect();
                let lits = disj_lits(a, w, sa, sw, &fs, &mut map);
                DISJOINT_MEMO.with(|m| m.borrow_mut().insert(key, lits.clone()));
                lits
            }
        }
    });
    if lits.is_empty() {
        return None;
    }
    Some(prof("disjoint-core", what, || {
        lits.iter().map(|l| replay_smt_fact(facts, l)).collect()
    }))
}

fn replay_smt_fact(premises: &[T], goal: &T) -> String {
    // the same fact under the same path recurs at every load that passes the same store
    let key = format!("smt-fact {premises:?} {goal:?}");
    if let Some(row) = REPLAY_MEMO.with(|memo| memo.borrow().get(&key).cloned()) {
        return row;
    }
    let row = replay_smt_fact_uncached(premises, goal);
    REPLAY_MEMO.with(|memo| memo.borrow_mut().insert(key, row.clone()));
    row
}

fn replay_smt_fact_uncached(premises: &[T], goal: &T) -> String {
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

fn word_additions(term: &T, out: &mut Vec<T>) {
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

/// Prove the counter boundary equalities before expanding a mixed-radix rank.
/// The resulting table still needs an independent Lean check for each entry.
fn replay_rank_facts(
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
            let Some(var @ T::Var(_)) = ATOMS.with(|a| a.borrow().get(key).cloned()) else {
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

fn replay_last_word_index(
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

fn replay_last_pair(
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

fn replay_difference(path: &[T], claim: &T, hints: &mut BTreeSet<String>) {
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
fn replay_rank_bound(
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

fn simplify_rank(term: T) -> T {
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

fn row_major_bound(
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

fn replay_digit_lt(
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
fn replay_half_index(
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

fn replay_doubled_bound(path: &[T], digit: &T, limit: &T, checks: &mut BTreeSet<String>) -> bool {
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

fn rank_bound_fact(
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

fn rank_cap(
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

fn replay_hint(lemma: &str, args: &[&T], entry: &str) -> String {
    let args = args
        .iter()
        .map(|t| crate::relcert::lean(t))
        .collect::<Vec<_>>();
    format!(
        "({{ lem := .{lemma}, args := [{}] }}, {entry})",
        args.join(", ")
    )
}

fn smt_replay_fact(path: &[T], goal: &T, entries: &mut BTreeSet<String>) -> bool {
    if path.contains(goal) {
        entries.insert(replay_fact(std::slice::from_ref(goal), goal));
        return true;
    }
    let path = relevant(path, goal);
    let key = format!("{goal:?}|{path:?}");
    if let Some(proof) = REPLAY_MEMO.with(|memo| memo.borrow().get(&key).cloned()) {
        entries.insert(proof);
        return true;
    }
    if !holds(&path, goal) {
        return false;
    }
    let proof = replay_smt_fact(&path, goal);
    REPLAY_MEMO.with(|memo| memo.borrow_mut().insert(key, proof.clone()));
    entries.insert(proof);
    true
}

fn unsigned_le(a: &T, c: &T) -> T {
    T::Br("bgeu".into(), b(c.clone()), b(a.clone()))
}

fn summands(t: &T, out: &mut Vec<T>) {
    match t {
        T::Rop(op, a, c) if op == "add" => {
            summands(a, out);
            summands(c, out);
        }
        t => out.push(t.clone()),
    }
}

/// `NC_EXPLORE_PROF`: report each replay rule call slower than 100 ms (label, time, operands).
fn prof<R>(label: &str, what: impl Fn() -> String, f: impl FnOnce() -> R) -> R {
    if std::env::var_os("NC_EXPLORE_PROF").is_none() {
        return f();
    }
    if label.starts_with("end-") {
        let w = what();
        eprintln!("prof-start {label} {}", &w[..w.len().min(400)]);
    }
    let start = std::time::Instant::now();
    let r = f();
    let took = start.elapsed();
    if took.as_millis() >= 100 {
        let w = what();
        eprintln!(
            "prof {label} {:.2}s {}",
            took.as_secs_f64(),
            &w[..w.len().min(240)]
        );
    }
    r
}

fn replay_stack_access(
    path: &[T],
    (store, store_width): (&T, u64),
    (read, read_width): (&T, u64),
    entries: &mut BTreeSet<String>,
    hints: &mut BTreeSet<String>,
) -> bool {
    let what = || format!("store {store:?} w{store_width} read {read:?} w{read_width}");
    let found = match (mentions_sp(store), mentions_sp(read)) {
        (false, true) => {
            prof("cell_before", what, || {
                store_width == 1
                    && replay_cell_before(path, store, read, read_width, entries, hints)
            }) || prof("span", what, || {
                replay_indexed_span(
                    path,
                    (store, store_width),
                    (read, read_width),
                    entries,
                    hints,
                )
            })
        }
        (true, false) => {
            prof("cell_before", what, || {
                read_width == 1
                    && replay_cell_before(path, read, store, store_width, entries, hints)
            }) || prof("span", what, || {
                replay_indexed_span(
                    path,
                    (read, read_width),
                    (store, store_width),
                    entries,
                    hints,
                )
            })
        }
        (false, false) => {
            prof("span2", what, || {
                replay_indexed_span(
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
                )
            }) || prof("array_before", what, || {
                replay_array_before(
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
                )
            })
        }
        _ => false,
    };
    found
        || prof("gap", what, || {
            replay_gap(
                path,
                (store, store_width),
                (read, read_width),
                entries,
                hints,
            )
        })
}

/// Two indexed accesses in separate arrays, `lo`'s array ending at or before the base of `hi`'s
/// (a one-byte `hi`): `lo`'s span ends at that base (`indexedSpan`, the base as the limit), the
/// base is at or below `hi` (`prefixMono` from index 0), and the two chain (`leTrans`).
fn replay_array_before(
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
fn replay_widen_index(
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
fn replay_address_eq(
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
fn replay_stack_slot(path: &[T], slot: &T, width: u64, hints: &mut BTreeSet<String>) -> Option<T> {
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
fn replay_base_slot(path: &[T], slot: &T, width: u64, hints: &mut BTreeSet<String>) -> Option<T> {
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

fn replay_slot_limit(finish: &T, stack: &T, slot: &T, hints: &mut BTreeSet<String>) -> T {
    let limit = unsigned_le(finish, slot);
    if stack != slot {
        let facts = [unsigned_le(finish, stack), unsigned_le(stack, slot)];
        let entry = replay_fact(&facts, &limit);
        hints.insert(replay_hint("leTrans", &[finish, stack, slot], &entry));
    }
    limit
}

/// Separate a fixed-width indexed array access from a stack slot.
fn replay_indexed_span(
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

type GapMemo = BTreeMap<u64, Option<(String, Vec<String>, Vec<String>)>>;

/// One side of a Lean `GapRow` (`NoCompiler.Rel.GapSide`).
struct GapSide {
    addr: T,
    width: u64,
    base: T,
    ext: T,
    idx: String,
    nw: String,
    alias: Option<T>,
}

impl GapSide {
    fn lean(&self) -> String {
        let alias = match &self.alias {
            Some(t) => format!("some ({})", crate::relcert::lean(t)),
            None => "none".into(),
        };
        format!(
            "{{ addr := {}, width := {}, base := {}, ext := {}, idx := {}, nw := {}, alias := {alias} }}",
            crate::relcert::lean(&self.addr),
            self.width,
            crate::relcert::lean(&self.base),
            crate::relcert::lean(&self.ext),
            self.idx,
            self.nw,
        )
    }
}

/// The path's modular gaps: `ext <=u other - base` (Lean `.bnot (.br .bltu (other - base) ext)`),
/// keyed by (base, other).
fn gap_facts(path: &[T]) -> Vec<(T, T, T)> {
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
fn gap_no_wrap(path: &[T], base: &T, ext: &T, width: u64) -> Option<String> {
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
            return Some(format!(".span ({})", crate::relcert::lean(u)));
        }
    }
    None
}

/// Place an access in the range `[base, base + ext)`: a constant offset, `k * j` (`sh2add`) with the
/// path's `j <u N` (`ext` = `k * N`), or a ranked cell (`base` + a row-major index below `ext`).
#[allow(clippy::too_many_arguments)]
fn gap_place(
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
                crate::relcert::lean(j),
                crate::relcert::lean(n)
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
            crate::relcert::lean(&index),
            crate::relcert::lean(ext)
        ),
        Some(normalized),
    ))
}

/// `t` with each load the path equates to a value replaced by it (the equalities used recorded).
fn gap_rewrite(t: &T, eqs: &[(T, T)], used: &mut Vec<(T, T)>) -> T {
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
fn replay_gap(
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
    let memo = GAP_MEMO.with(|m| m.borrow().get(&key).cloned());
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
            GAP_MEMO.with(|m| m.borrow_mut().insert(key, found.clone()));
            found
        }
    };
    let Some((row, new_entries, new_hints)) = found else {
        return false;
    };
    entries.extend(new_entries);
    hints.extend(new_hints);
    REPLAY_GAPS.with(|g| g.borrow_mut().insert(row));
    true
}

fn gap_row(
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

/// Separate a ranked byte cell and any bytes in a nonwrapping stack slot.
fn replay_cell_before(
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

fn strict_cap(path: &[T], term: &T) -> Option<u64> {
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

fn signed_word32_bound(goal: &T) -> Option<&T> {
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
fn replay_control_fact(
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
fn replay_constant_lower(path: &[T], claim: &T, hints: &mut BTreeSet<String>) -> bool {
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

fn collect_slt<'a>(term: &'a T, atoms: &mut Vec<&'a T>) {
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
fn replay_set_on_less(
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

fn replay_map_misses(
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

fn replay_pair_end(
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
fn replay_le_chain(path: &[T], start: &T, limit: &T, hints: &mut BTreeSet<String>) {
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
fn prefix_index(addr: &T, base: &T, stride: &T) -> Option<T> {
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

fn replay_prefix_mono(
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
fn replay_prefix_end(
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

/// The stack interval reserved for a map includes every produced byte.
fn replay_map_zone(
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

/// Match a signed-array invariant instance and check the footprint of every
/// intervening store and packing map. Array preservation is reported separately
/// from TabN, since it requires the quantified entry invariant.
fn replay_array_use(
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
                        crate::relcert::lean(base),
                        crate::relcert::lean(count),
                        crate::relcert::lean(address),
                        crate::relcert::lean(&index),
                        crate::relcert::lean(goal),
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

fn head_obligations(ro: &Reorder, side: usize, state: &St8, pins: &BTreeMap<u64, T>) -> Vec<T> {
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

/// Check the data update and counter transition in one visit to an inner loop.
fn loop_update_facts(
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

fn inner_effect(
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

fn map_read_checks(spec: &SumBlock) -> Result<Vec<String>, String> {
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

fn load_bytes(term: &T, bytes: &mut Vec<T>) {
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
fn nonlinear(t: &T) -> bool {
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
fn opaque(t: &T, map: &mut BTreeMap<String, u64>) -> T {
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
fn collect_addrs(t: &T, out: &mut Vec<T>) {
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
fn regions(facts: &[T]) -> Vec<(T, T)> {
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
fn bounds(addr: &T, regs: &[(T, T)], facts: &[T]) -> Vec<T> {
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
fn disj_lits(a: &T, ow: u64, sb: &T, w: u64, fs: &[T], map: &mut BTreeMap<String, u64>) -> Vec<T> {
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
fn apart(sa: &T, sw: u64, a: &T, w: u64) -> bool {
    let facts = FACTS.with(|f| f.borrow().clone());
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
fn same(sa: &T, a: &T) -> bool {
    let facts = FACTS.with(|f| f.borrow().clone());
    let c = T::Br("beq".into(), b(a.clone()), b(sa.clone()));
    if holds(&facts, &c) {
        oblige("same", &c);
        return true;
    }
    false
}

thread_local! {
    static OUT: std::cell::RefCell<Option<T>> = const { std::cell::RefCell::new(None) };
}

fn mentions(t: &T, x: &T) -> bool {
    t == x
        || match t {
            T::Rop(_, a, c) | T::Rwop(_, a, c) => mentions(a, x) || mentions(c, x),
            T::Sh(_, a, _) | T::Shw(_, a, _) | T::Uop(_, a) => mentions(a, x),
            _ => false,
        }
}

fn mentions_sp(t: &T) -> bool {
    match t {
        T::Var(2) => true,
        T::Rop(_, a, c) | T::Rwop(_, a, c) => mentions_sp(a) || mentions_sp(c),
        T::Sh(_, a, _) | T::Shw(_, a, _) | T::Uop(_, a) => mentions_sp(a),
        _ => false,
    }
}

/// A load through the stores whose addresses are the same base at known offsets: skipped when
/// disjoint, the stored value (extended) when it is the same place and width.
fn load(op: &str, m: &T, a: &T) -> T {
    load_with(op, m, a, |store, width| {
        REPLAY_READS.with(|replay| {
            let mut replay = replay.borrow_mut();
            let Some(ReadReplay { facts, hints }) = replay.as_mut() else {
                return false;
            };
            FACTS.with(|path| {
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

fn load_with(op: &str, m: &T, a: &T, mut replay_apart: impl FnMut(&T, u64) -> bool) -> T {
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
                if REPLAYING.with(|r| r.get()) {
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
            let out = OUT.with(|o| o.borrow().clone());
            let guess = (sb == T::Var(2) && !mentions_sp(&ab))
                || (ab == T::Var(2) && !mentions_sp(&sb))
                || out.is_some_and(|o| mentions(sa, &o) && !mentions(&ab, &o));
            if guess {
                let certified = replay_apart(sa, *sw);
                if certified || !REPLAYING.with(|r| r.get()) {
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

/// A cell's address (over the head's registers and memory `M0`) at the head state.
/// `t` with the 32-bit `addw`/`mulw` read as exact (exploration only: the Lean check proves
/// them exact from the path's bounds, `decWx`).
fn w_exact(t: &T) -> T {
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
fn fold_k(t: &T) -> T {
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
fn cell_val(mem: &T, a: &T, pf: &[T]) -> T {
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

fn cell_at(t: &T, h: &St8) -> T {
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
fn at(t: &T, h: &St8, val: &BTreeMap<u64, T>) -> T {
    at_(t, h, val, false)
}

/// A cut term (registers name the entry values) at state `h`.
fn atc(t: &T, h: &St8, val: &BTreeMap<u64, T>) -> T {
    at_(t, h, val, true)
}

fn at_(t: &T, h: &St8, val: &BTreeMap<u64, T>, entry: bool) -> T {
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

fn unpinned(t: &T, val: &BTreeMap<u64, T>, out: &mut Vec<u64>) {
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
fn solve_for(e: &T, v: u64, k: T, val: &BTreeMap<u64, T>, h: &St8) -> Option<T> {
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
fn pin(ro_regs: &[(u64, T)], ro_slots: &[(T, u64, T)], st: &St8, pf: &[T]) -> BTreeMap<u64, T> {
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

type Poly = BTreeMap<Vec<String>, u64>;

/// `t` as a polynomial over its non-arithmetic subterms (mod 2^64).
fn poly(t: &T) -> Poly {
    poly_with(t, true)
}

fn poly_with(t: &T, heuristics: bool) -> Poly {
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
            ATOMS.with(|a| {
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

thread_local! {
    static ATOMS: std::cell::RefCell<BTreeMap<String, T>> = const { std::cell::RefCell::new(BTreeMap::new()) };
}

/// An index polynomial in the nested row-major shape of `count` = `mul(mul(n0, n1), n2)`: the
/// monomials with the last radix `n2` divided by it form the major index (factored in turn by
/// `mul(n0, n1)`), the rest the digit; `major * n2 + digit` (equal as polynomials, so the replay's
/// facts about it hold by normalization).
fn row_major_form(index: &Poly, count: &T) -> T {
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
fn unpoly(p: &Poly) -> T {
    let mut acc: Option<T> = None;
    for (m, k) in p {
        let mut t: Option<T> = None;
        for a in m {
            let x = ATOMS.with(|s| s.borrow().get(a).cloned()).expect("atom");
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
fn bad_writes(st: &St8, head0: &St8, cells: &[T], zh: u64, pf: &[T]) -> Vec<String> {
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
fn rw_facts(t: &T, facts: &[T]) -> T {
    rw_facts_n(t, facts, 6, true)
}

fn rw_facts_n(t: &T, facts: &[T], n: u32, heuristics: bool) -> T {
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
fn merge(ps: &[(T, Vec<T>)], strict: bool) -> Option<T> {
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

/// Whether `c` holds under `facts` (`facts ∧ ¬c` unsat).
fn valid(facts: &[T], c: &T) -> Option<bool> {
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

fn subst(t: &T, val: &BTreeMap<u64, T>) -> Option<T> {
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
    // collect the certificate rows of the loads passed by a disjointness from the start: the
    // exploration (the cuts' memories included) passes loads over stores the Lean check must pass too
    REPLAY_READS.with(|replay| {
        replay.replace(matches!(output, Output::Replay).then(ReadReplay::default));
    });
    REPLAYING.with(|r| r.set(matches!(output, Output::Replay)));
    let emit_values = !matches!(output, Output::Diagnostics);
    let ro = raw.reorders.get(ix).ok_or("no such reorder block")?;
    if let Some(o) = &ro.out {
        let (ob, _) = split(o);
        OUT.with(|x| *x.borrow_mut() = Some(ob));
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
    let start0 = start.clone();
    let nstart = facts.len();
    let facts0 = facts.clone();
    cx.run(start, ro.head[side], facts, Vec::new(), Vec::new(), true);
    if emit_values {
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
        REPLAY_READS.with(|replay| {
            let mut replay = replay.borrow_mut();
            if replay.is_none() && matches!(output, Output::Replay) {
                *replay = Some(ReadReplay::default());
            }
        });
        let mut values = Vec::new();
        // the replay's load resolution (`load`, `replay_gap`) reads the path from `FACTS`
        let replaying = matches!(output, Output::Replay);
        for cell in &ro.cells[side] {
            if sound() || replaying {
                FACTS.with(|current| current.replace(facts0.clone()));
            }
            let addr = cell_at(cell, &start0);
            let paths: Vec<_> = ends
                .iter()
                .map(|(state, facts)| {
                    if sound() || replaying {
                        FACTS.with(|current| current.replace(facts.to_vec()));
                    }
                    (cell_val(&state.mem, &addr, facts), facts[nstart..].to_vec())
                })
                .collect();
            let value = merge(&paths, true)
                .ok_or("cannot express a single value term for all visit ends")?;
            values.push(crate::relcert::lean(&rw_facts(&fold_k(&value), &facts0)));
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
        FACTS.with(|current| current.replace(facts0.clone()));
        let next_rank = add(at(rank, &start0, &empty), 1);
        let initial_count = at(count, &start0, &empty);
        let cells: Vec<T> = ro.cells[side]
            .iter()
            .map(|cell| cell_at(cell, &start0))
            .collect();
        let mut end_checks = Vec::with_capacity(ends.len());
        for (end, (state, path)) in cx.out.iter().zip(&ends) {
            FACTS.with(|current| current.replace(path.to_vec()));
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
                if let Some(bound) =
                    replay_map_zone(path, frame, above, &mut entries, &mut rank_checks)
                {
                    stores.push(bound);
                } else {
                    eprintln!("{:#x}: unresolved terminal map zone", end.pc);
                }
            }
            let end_goals = |goals: &[T]| {
                goals
                    .iter()
                    .map(crate::relcert::lean)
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
                    if prof(
                        "end-rank-rules",
                        || text(&goal, &cx.names, 0),
                        || {
                            replay_rank_facts(&premises, &goal, &mut entries, &mut rank_checks)
                                || replay_rank_bound(
                                    &premises,
                                    &goal,
                                    &mut entries,
                                    &mut rank_checks,
                                )
                        },
                    ) {
                        continue;
                    }
                }
                let result = prof(
                    if is_rank { "end-rank" } else { "end-cut" },
                    || {
                        format!(
                            "{} | {} premises",
                            text(&goal, &cx.names, 0),
                            premises.len()
                        )
                    },
                    || sat(&premises, &T::Bnot(b(goal.clone()))),
                );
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
        if let Some(reads) = REPLAY_READS.with(|replay| replay.take()) {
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
        return Ok(format!(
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
            REPLAY_GAPS
                .with(|g| g.take())
                .into_iter()
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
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
            FACTS.with(|f| *f.borrow_mut() = pf.clone());
        }
        if p.pc == ro.exit[side] || exit_cut.as_ref().is_some_and(|e| e.pc == p.pc) {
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
            if let Some(ec) = exit_cut.as_ref().or(ro.exitc[side].as_ref()) {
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
        s += &format!("cell {ci} lean: {}\n", crate::relcert::lean(&m));
    }
    if sound() {
        OBLS.with(|o| {
            for (k, n) in o.borrow().iter() {
                s += &format!("obl {n} {k}\n");
            }
        });
    }
    Ok(s[flushed..].to_string())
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
