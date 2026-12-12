//! Relational terms (`certificate::T`) as SMT-LIB bit-vector queries, decided by [`super::solve`].

use crate::certificate::T;
use crate::certificate::text;
use std::collections::{BTreeMap, BTreeSet};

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

pub(crate) fn smt_script(facts: &[T], c: &T, named: bool) -> String {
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
pub(crate) fn sat(facts: &[T], c: &T) -> Option<bool> {
    let s = smt_script(facts, c, false);
    let t = std::env::var("NC_EXPLORE_T")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(30);
    match super::solve(&s, t).as_str() {
        "sat" => Some(true),
        "unsat" => Some(false),
        _ => None,
    }
}
