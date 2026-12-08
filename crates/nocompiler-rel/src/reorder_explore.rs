//! The Rust explorer of a `reorder` block's side: the paths from the loop head to the next head
//! visit, the exit or a `sum`/`map` jump (and on from the jump's exit), as the Lean checker
//! explores them (`Reorder.Spec.go`), with every undecided branch decided by the SMT solvers
//! under the head's facts and the path. It reports, per path, its end and its branches, and stops
//! a path at once at a pc it revisits within a segment (a loop the certificate does not summarize)
//! instead of unrolling it. A diagnosis tool: Lean's check is what proves.

use crate::emu::Code;
use crate::relcert::SubCut;
use crate::relcert::{Raw, SumBlock, T, text};
use nocompiler_rv::isa::{IOp, Instr, LdOp, ShOp, ShWOp, StOp};
use std::collections::{BTreeMap, BTreeSet};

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

/// Whether `facts ∧ c` is satisfiable: `Some(false)` unsat, `Some(true)` sat, `None` unknown.
fn sat(facts: &[T], c: &T) -> Option<bool> {
    let mut e = Enc::default();
    let fs: Vec<String> = facts.iter().map(|f| e.bo(f)).collect();
    let g = e.bo(c);
    let mut s = String::from("(set-logic QF_ABV)\n");
    for d in &e.decls {
        s += d;
        s += "\n";
    }
    for f in fs {
        s += &format!("(assert {f})\n");
    }
    s += &format!("(assert {g})\n(check-sat)\n");
    match crate::smt::solve(&s, 30).as_str() {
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
    code: &'a Code,
    calls: &'a [u64],
    stops: Vec<u64>,
    sums: Vec<&'a SumBlock>,
    names: BTreeMap<u64, String>,
    fresh: u64,
    budget: usize,
    out: Vec<PathEnd>,
    depth: usize,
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
    fn fresh(&mut self, tag: &str) -> T {
        self.fresh += 1;
        let i = 1000 + self.fresh;
        self.names.insert(i, format!("{tag}#{}", self.fresh));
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
                        self.depth += 1;
                        br.push(format!("jump sum@{pc:#x}"));
                        let (s2, p2) = self.jump(sb, &s);
                        self.run(s2, p2, facts, br, Vec::new(), true);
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
            if self.calls.contains(&pc) {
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
                    s.regs[rr] = self.fresh(&format!("call{pc:x}.x{rr}"));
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
            let Some(i) = self.code.instr(pc) else {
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
                    let ct = sat(&facts, &cond);
                    let cf = sat(&facts, &neg);
                    let txt = show(&cond, &self.names);
                    eprintln!("{pc:#x} {ct:?}/{cf:?} {}", &txt[..txt.len().min(160)]);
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
                    set = Some((rd.0, load(n, &s.mem, &a)));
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
    fn jump(&mut self, sb: &SumBlock, s: &St8) -> (St8, u64) {
        let mut val: BTreeMap<u64, T> = BTreeMap::new();
        for _ in 0..4 {
            for (r, e) in &sb.regs[0] {
                let x = s.regs[*r as usize].clone();
                match e {
                    T::Var(v) if !val.contains_key(v) => {
                        val.insert(*v, x);
                    }
                    T::Rop(op, a, c) if op == "add" || op == "sub" => {
                        let known = |t: &T, val: &BTreeMap<u64, T>| subst(t, val);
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
        (
            St8 {
                regs,
                mem: s.mem.clone(),
            },
            sb.exit,
        )
    }
}

/// `(base, offset)` of an address term `base + k` (`k` a literal), else `(t, 0)`.
fn split(t: &T) -> (T, u64) {
    match t {
        T::Rop(o, a, c) if o == "add" => match &**c {
            T::Lit(k) => {
                let (b0, k0) = split(a);
                (b0, k0.wrapping_add(*k))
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

/// A load through the stores whose addresses are the same base at known offsets: skipped when
/// disjoint, the stored value (extended) when it is the same place and width.
fn load(op: &str, m: &T, a: &T) -> T {
    let (ab, ak) = split(a);
    let (w, signed) = ld_width(op);
    let mut cur = m;
    while let T::St(sw, m2, sa, sv) = cur {
        let (sb, sk) = split(sa);
        if sb != ab {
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
        cur = m2;
    }
    T::Ld(op.into(), b(cur.clone()), b(a.clone()))
}

/// `t` with its cut variables and the cut memory `M1` replaced.
fn inst(t: &T, val: &BTreeMap<u64, T>, mem: &T) -> T {
    match t {
        T::Var(v) if *v >= 32 => val.get(v).cloned().unwrap_or_else(|| t.clone()),
        T::Mvar(1) => mem.clone(),
        T::Rop(o, a, c) => T::Rop(o.clone(), b(inst(a, val, mem)), b(inst(c, val, mem))),
        T::Rwop(o, a, c) => T::Rwop(o.clone(), b(inst(a, val, mem)), b(inst(c, val, mem))),
        T::Br(o, a, c) => T::Br(o.clone(), b(inst(a, val, mem)), b(inst(c, val, mem))),
        T::Ld(o, m, a) => T::Ld(o.clone(), b(inst(m, val, mem)), b(inst(a, val, mem))),
        T::Sh(o, a, n) => T::Sh(o.clone(), b(inst(a, val, mem)), *n),
        T::Shw(o, a, n) => T::Shw(o.clone(), b(inst(a, val, mem)), *n),
        T::Uop(o, a) => T::Uop(o.clone(), b(inst(a, val, mem))),
        T::B2w(c) => T::B2w(b(inst(c, val, mem))),
        T::Bnot(c) => T::Bnot(b(inst(c, val, mem))),
        T::Ite(c, x, y) => T::Ite(
            b(inst(c, val, mem)),
            b(inst(x, val, mem)),
            b(inst(y, val, mem)),
        ),
        T::St(w, m, a, v) => T::St(
            *w,
            b(inst(m, val, mem)),
            b(inst(a, val, mem)),
            b(inst(v, val, mem)),
        ),
        t => t.clone(),
    }
}

/// A cell's address (over the head's registers and memory `M0`) at the head state.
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
        t => t.clone(),
    }
}

/// Whether `c` holds under `facts` (`facts ∧ ¬c` unsat).
fn valid(facts: &[T], c: &T) -> Option<bool> {
    sat(facts, &T::Bnot(b(c.clone()))).map(|x| !x)
}

fn subst(t: &T, val: &BTreeMap<u64, T>) -> Option<T> {
    Some(match t {
        T::Var(v) if *v >= 32 => val.get(v)?.clone(),
        T::Rop(o, a, c) => T::Rop(o.clone(), b(subst(a, val)?), b(subst(c, val)?)),
        T::Rwop(o, a, c) => T::Rwop(o.clone(), b(subst(a, val)?), b(subst(c, val)?)),
        T::Ld(o, m, a) => T::Ld(o.clone(), b(subst(m, val)?), b(subst(a, val)?)),
        T::Sh(o, a, n) => T::Sh(o.clone(), b(subst(a, val)?), *n),
        t => t.clone(),
    })
}

/// Explore side `side` (0 = L, 1 = R) of reorder block `ix` of the certificate.
pub(crate) fn explore(
    raw: &Raw,
    ix: usize,
    side: usize,
    code: &Code,
    budget: usize,
    exit_cut: Option<SubCut>,
) -> Result<String, String> {
    let ro = raw.reorders.get(ix).ok_or("no such reorder block")?;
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
    for (a, w, v) in &ro.slots[side] {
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
        code,
        calls: &raw.calls,
        stops,
        sums,
        names,
        fresh: 0,
        budget,
        out: Vec::new(),
        depth: 0,
    };
    let start = St8 { regs, mem };
    let start0 = start.clone();
    cx.run(start, ro.head[side], facts, Vec::new(), Vec::new(), true);
    let mut s = format!(
        "reorder block {ix}, side {}: {} path(s) from {:#x}\n",
        ["L", "R"][side],
        cx.out.len(),
        ro.head[side]
    );
    let head0 = start0;
    for (k, p) in cx.out.iter().enumerate() {
        s += &format!("path {k}: {} at {:#x}\n", p.end, p.pc);
        for x in &p.branches {
            s += &format!("    {x}\n");
        }
        let Some((st, pf)) = &p.state else { continue };
        if p.pc == ro.exit[side] || exit_cut.as_ref().is_some_and(|e| e.pc == p.pc) {
            // at the exit: the last iteration (rank + 1 = count) and the exit cut
            let mut bad: Vec<String> = Vec::new();
            let chk = |what: String, c: T, bad: &mut Vec<String>| match valid(pf, &c) {
                Some(true) => {}
                r => bad.push(format!("{what}: {r:?}")),
            };
            if let (Some(rk), Some(n)) = (&ro.rank[side], &ro.count[side]) {
                let r0 = add(inst(rk, &BTreeMap::new(), &head0.mem), 1);
                let n0 = inst(n, &BTreeMap::new(), &head0.mem);
                chk(
                    "rank + 1 = count".into(),
                    T::Br("beq".into(), b(r0), b(n0)),
                    &mut bad,
                );
            }
            if let Some(ec) = exit_cut.as_ref().or(ro.exitc[side].as_ref()) {
                let mut val: BTreeMap<u64, T> = BTreeMap::new();
                for (r, e) in &ec.regs {
                    if let T::Var(v) = e {
                        if *v >= 32 {
                            val.entry(*v)
                                .or_insert_with(|| st.regs[*r as usize].clone());
                        }
                    }
                }
                for (a, w, v) in &ec.slots {
                    if let T::Var(v) = v {
                        if *v >= 32 && !val.contains_key(v) {
                            let op = if *w == 8 { "ld" } else { "lwu" };
                            let a2 = inst(a, &val, &st.mem);
                            val.insert(*v, load(op, &st.mem, &a2));
                        }
                    }
                }
                for (r, e) in &ec.regs {
                    let c = T::Br(
                        "beq".into(),
                        b(st.regs[*r as usize].clone()),
                        b(inst(e, &val, &st.mem)),
                    );
                    chk(
                        format!("exit reg x{r} = {}", show(e, &cx.names)),
                        c,
                        &mut bad,
                    );
                }
                for (a, w, v) in &ec.slots {
                    let op = if *w == 8 { "ld" } else { "lwu" };
                    let a2 = inst(a, &val, &st.mem);
                    let c = T::Br(
                        "beq".into(),
                        b(load(op, &st.mem, &a2)),
                        b(inst(v, &val, &st.mem)),
                    );
                    chk(
                        format!("exit slot {} = {}", show(a, &cx.names), show(v, &cx.names)),
                        c,
                        &mut bad,
                    );
                }
                for f in &ec.facts {
                    chk(
                        format!("exit fact {}", show(f, &cx.names)),
                        inst(f, &val, &st.mem),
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
            continue;
        }
        if p.pc != ro.head[side] {
            continue;
        }
        // back at the head: the cut's variables pinned by the registers (`r = v`) and the slots
        // (`slot a w = v`), then every register, slot, fact and the rank checked
        let mut val: BTreeMap<u64, T> = BTreeMap::new();
        for (r, e) in &ro.regs[side] {
            if let T::Var(v) = e {
                if *v >= 32 {
                    val.entry(*v)
                        .or_insert_with(|| st.regs[*r as usize].clone());
                }
            }
        }
        for (a, w, v) in &ro.slots[side] {
            if let T::Var(v) = v {
                if *v >= 32 && !val.contains_key(v) {
                    let op = if *w == 8 { "ld" } else { "lwu" };
                    let a2 = inst(a, &val, &st.mem);
                    val.insert(*v, load(op, &st.mem, &a2));
                }
            }
        }
        let mut bad: Vec<String> = Vec::new();
        let chk = |what: String, c: T, bad: &mut Vec<String>| match valid(pf, &c) {
            Some(true) => {}
            r => bad.push(format!("{what}: {r:?}")),
        };
        for (r, e) in &ro.regs[side] {
            let c = T::Br(
                "beq".into(),
                b(st.regs[*r as usize].clone()),
                b(inst(e, &val, &st.mem)),
            );
            chk(format!("reg x{r} = {}", show(e, &cx.names)), c, &mut bad);
        }
        for (a, w, v) in &ro.slots[side] {
            let op = if *w == 8 { "ld" } else { "lwu" };
            let a2 = inst(a, &val, &st.mem);
            let c = T::Br(
                "beq".into(),
                b(load(op, &st.mem, &a2)),
                b(inst(v, &val, &st.mem)),
            );
            chk(
                format!("slot {} = {}", show(a, &cx.names), show(v, &cx.names)),
                c,
                &mut bad,
            );
        }
        for f in &ro.facts[side] {
            chk(
                format!("fact {}", show(f, &cx.names)),
                inst(f, &val, &st.mem),
                &mut bad,
            );
        }
        if let Some(rk) = &ro.rank[side] {
            let r1 = inst(rk, &val, &st.mem);
            let r0 = add(inst(rk, &BTreeMap::new(), &head0.mem), 1);
            chk(
                "rank + 1".into(),
                T::Br("beq".into(), b(r1), b(r0)),
                &mut bad,
            );
        }
        if let Some(n) = &ro.count[side] {
            let n1 = inst(n, &val, &st.mem);
            let n0 = inst(n, &BTreeMap::new(), &head0.mem);
            chk(
                "count kept".into(),
                T::Br("beq".into(), b(n1), b(n0)),
                &mut bad,
            );
        }
        for (ci, c) in ro.cells[side].iter().enumerate() {
            let a = cell_at(c, &head0);
            let v = load("lbu", &st.mem, &a);
            s += &format!("    cell {ci} := {}\n", text(&v, &cx.names, 0));
        }
        if bad.is_empty() {
            s += "    head cut: ok\n";
        }
        for x in bad {
            s += &format!("    FAILS {x}\n");
        }
    }
    Ok(s)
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
