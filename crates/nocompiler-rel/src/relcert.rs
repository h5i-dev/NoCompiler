//! The text format of relational certificates and its conversion to and from the Lean
//! `Rel.Cert` terms (docs/specification/equivalence.md).
//!
//! ```text
//! nocompiler-rel cert to-text CERT.lean     # a Lean `Cert` term (as `Cert.toLean` prints it) as text
//! nocompiler-rel cert to-lean cert.txt      # text as a Lean `Cert` term
//! ```
//!
//! The text is what a person or a language model edits when inference fails. Nothing in it is
//! trusted: the checker decides, the kernel re-checks.
//!
//! The notation:
//!
//! ```text
//! # comments
//! outs a0                    result registers (default: prove's --outs)
//! zone 16                    stack bytes below the entry sp not compared
//! pre  a1 <u 2**61           an entry fact (over the entry registers)
//! sep  a0, 8*a2, a1, 64      two byte ranges [a0, a0+8*a2) and [a1, a1+64) that do not overlap
//!                            (or wrap): an entry fact, so a precondition of the theorem;
//!                            loads then pass stores the ranges show they miss
//! cut L .LBB0_1 R .LBB0_1    a cut: the left and right program points, each a label of its
//!                            file (.Lxxx or a symbol), label+offset, or an address (0x...)
//!   k 1 1                    visits that end a segment on each side (default 1 1)
//!   vars k s                 the cut's variables (names; v43 is variable 43)
//!   mem 1                    the common or left memory variable (default: the cut's index + 1)
//!   mem-r 2                  optional separate right memory variable
//!   L a0 = a0 + 8*a1 - 8*k   left register a0 at the cut (a0 alone: its entry value)
//!   L free t0 t1             left registers whose values do not matter at the cut (any other
//!                            register not given holds its entry value, which is checked)
//!   R a3 = s
//!   fact k != 0              a fact at the cut (proved on arrival, assumed after); the `pre`
//!                            facts are facts of every cut too
//!   slot L sp - 8 8 = s      a left stack slot: address, width, value
//!   uni L L.a0 & 7 == 0      a unary fact of the left side (L.a0: register a0 at the cut),
//!                            justified by the type at the point, not proved inductive
//!   flags baseR retL ...     baseR baseC retL nostepL nostepR
//!   carry v1000 = a0         a ghost variable's value from the previous node
//! ```
//!
//! Expressions: integers (decimal, 0x.., 2**k, negative), registers by ABI name (entry values),
//! L.reg / R.reg (registers at the cut, in unary facts), variables, + - * & | ^ ~, comparisons
//! == != <u <=u >u >=u <s <=s >s >=s, ! && || for conditions, and functions for the other
//! operations: sll(x, y) srl sra slt sltu min max minu maxu mulh mulhu div divu rem remu andn orn
//! xnor rol ror sh1add sh2add sh3add, addw(x, y) subw ... (32-bit), slli(x, n) srli srai rori,
//! slliw(x, n) ..., clz(x) ctz cpop sextb sexth zexth rev8 orcb, ld(M1, addr) lw(...) ...,
//! st8(M, addr, v), b2w(c), ite(c, x, y), M0 (entry memory), M1 ... (memory variables).

use std::collections::BTreeMap;

pub const REGS: [&str; 32] = [
    "zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1", "a0", "a1", "a2", "a3", "a4",
    "a5", "a6", "a7", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "t3", "t4",
    "t5", "t6",
];

/// AArch64 register names in the certificate's numbering: x0 to x30, and 31 is sp.
pub const REGS_A64: [&str; 32] = [
    "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14",
    "x15", "x16", "x17", "x18", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27",
    "x28", "x29", "x30", "sp",
];

/// Thumb-2 / AAPCS32 register names in the certificate's numbering: r0..r12, sp (13), lr (14).
pub const REGS_THUMB: [&str; 32] = [
    "r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "r8", "r9", "r10", "r11", "r12", "sp", "lr",
    "pc", "r16", "r17", "r18", "r19", "r20", "r21", "r22", "r23", "r24", "r25", "r26", "r27",
    "r28", "r29", "r30", "r31",
];

/// Certificate register naming mode: 0 = RISC-V, 1 = AArch64, 2 = Thumb-2.
static CERT_ARCH: std::sync::atomic::AtomicU8 = std::sync::atomic::AtomicU8::new(0);

pub fn set_a64(on: bool) {
    CERT_ARCH.store(if on { 1 } else { 0 }, std::sync::atomic::Ordering::Relaxed);
}

pub fn set_thumb(on: bool) {
    CERT_ARCH.store(if on { 2 } else { 0 }, std::sync::atomic::Ordering::Relaxed);
}

pub fn is_a64() -> bool {
    CERT_ARCH.load(std::sync::atomic::Ordering::Relaxed) == 1
}

pub fn is_thumb() -> bool {
    CERT_ARCH.load(std::sync::atomic::Ordering::Relaxed) == 2
}

/// The name of register `i` in certificate text.
pub fn regname(i: usize) -> &'static str {
    match CERT_ARCH.load(std::sync::atomic::Ordering::Relaxed) {
        1 => REGS_A64[i],
        2 => REGS_THUMB[i],
        _ => REGS[i],
    }
}

/// A register by ABI name, `fp` or `xN` (AArch64: `xN`, `sp`, `fp` = x29, `lr` = x30;
/// Thumb-2: `r0`..`r14`, `sp` = 13, `lr` = 14, `ip` = 12, `fp` = 11).
pub fn regidx(n: &str) -> Option<u64> {
    if is_a64() {
        return match n {
            "sp" => Some(31),
            "fp" => Some(29),
            "lr" => Some(30),
            _ => n
                .strip_prefix('x')
                .and_then(|d| d.parse::<u64>().ok())
                .filter(|i| *i < 31 && !n[1..].starts_with('+')),
        };
    }
    if is_thumb() {
        return nocompiler_typed::target::Target::Thumb
            .parse_reg(n)
            .map(|r| u64::from(r.0));
    }
    if n == "fp" {
        return Some(8);
    }
    if let Some(i) = REGS.iter().position(|r| *r == n) {
        return Some(i as u64);
    }
    n.strip_prefix('x')
        .and_then(|d| d.parse::<u64>().ok())
        .filter(|i| *i < 32 && !n[1..].starts_with('+'))
}

const ROPS: [&str; 30] = [
    "add", "sub", "sll", "slt", "sltu", "xor", "srl", "sra", "or", "and", "mul", "mulh", "mulhsu",
    "mulhu", "div", "divu", "rem", "remu", "sh1add", "sh2add", "sh3add", "andn", "orn", "xnor",
    "max", "maxu", "min", "minu", "rol", "ror",
];
const RWOPS: [&str; 16] = [
    "addw", "subw", "sllw", "srlw", "sraw", "mulw", "divw", "divuw", "remw", "remuw", "adduw",
    "sh1adduw", "sh2adduw", "sh3adduw", "rolw", "rorw",
];
const UOPS: [&str; 11] = [
    "clz", "ctz", "cpop", "clzw", "ctzw", "cpopw", "sextb", "sexth", "zexth", "rev8", "orcb",
];
const SHOPS: [&str; 5] = ["slli", "srli", "srai", "rori", "slliuw"];
const SHWOPS: [&str; 4] = ["slliw", "srliw", "sraiw", "roriw"];
const LDOPS: [&str; 7] = ["lb", "lh", "lw", "ld", "lbu", "lhu", "lwu"];

/// A term (`Rel.Tm`) as a tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum T {
    Var(u64),
    Hv(bool, u64),
    Lit(u64),
    Blit(bool),
    Mvar(u64),
    Rop(String, Box<T>, Box<T>),
    Rwop(String, Box<T>, Box<T>),
    Br(String, Box<T>, Box<T>),
    Uop(String, Box<T>),
    Sh(String, Box<T>, u64),
    Shw(String, Box<T>, u64),
    Ld(String, Box<T>, Box<T>),
    B2w(Box<T>),
    Bnot(Box<T>),
    Ite(Box<T>, Box<T>, Box<T>),
    St(u64, Box<T>, Box<T>, Box<T>),
    /// An uninterpreted function `k` of three words (Lean `Tm.uf`): a proved callee's result.
    Uf(u64, Box<T>, Box<T>, Box<T>),
}

fn b(t: T) -> Box<T> {
    Box::new(t)
}

// ------------------------------------------------------------------------- Lean terms -> trees

/// A value of the Lean subset `Cert.toLean` prints.
#[derive(Clone, Debug, PartialEq)]
pub enum LVal {
    Rec(Vec<(String, LVal)>),
    List(Vec<LVal>),
    Tuple(Vec<LVal>),
    Tm(String, Vec<LVal>),
    Int(i128),
    Bool(bool),
    Name(String),
}

impl LVal {
    fn get(&self, k: &str) -> Option<&LVal> {
        match self {
            LVal::Rec(kv) => kv.iter().find(|(n, _)| n == k).map(|(_, v)| v),
            _ => None,
        }
    }
    fn int(&self) -> Result<i128, String> {
        match self {
            LVal::Int(i) => Ok(*i),
            v => Err(format!("integer expected, got {v:?}")),
        }
    }
    fn list(&self) -> &[LVal] {
        match self {
            LVal::List(xs) | LVal::Tuple(xs) => xs,
            _ => &[],
        }
    }
    fn name(&self) -> Result<&str, String> {
        match self {
            LVal::Name(n) => Ok(n),
            v => Err(format!("name expected, got {v:?}")),
        }
    }
    fn boolean(&self) -> Option<bool> {
        match self {
            LVal::Bool(b) => Some(*b),
            _ => None,
        }
    }
}

fn lean_tokens(s: &str) -> Vec<String> {
    let c: Vec<char> = s.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < c.len() {
        let ch = c[i];
        if ch == '0' && i + 1 < c.len() && c[i + 1] == 'x' {
            let mut j = i + 2;
            while j < c.len() && c[j].is_ascii_hexdigit() {
                j += 1;
            }
            if j + 2 < c.len() && c[j] == '#' && c[j + 1] == '6' && c[j + 2] == '4' {
                out.push(c[i..j + 3].iter().collect());
                i = j + 3;
                continue;
            }
        }
        if ch == ':' && i + 1 < c.len() && c[i + 1] == '=' {
            out.push(":=".into());
            i += 2;
            continue;
        }
        if "{}[](),:".contains(ch) {
            out.push(ch.to_string());
            i += 1;
            continue;
        }
        if ch.is_ascii_alphabetic() || ch == '_' || ch == '.' {
            let mut j = i + 1;
            while j < c.len()
                && (c[j].is_ascii_alphanumeric() || c[j] == '_' || c[j] == '.' || c[j] == '\'')
            {
                j += 1;
            }
            out.push(c[i..j].iter().collect());
            i = j;
            continue;
        }
        if ch.is_ascii_digit() || (ch == '-' && i + 1 < c.len() && c[i + 1].is_ascii_digit()) {
            let mut j = i + 1;
            while j < c.len() && c[j].is_ascii_digit() {
                j += 1;
            }
            out.push(c[i..j].iter().collect());
            i = j;
            continue;
        }
        i += 1; // anything else (spaces …) is skipped
    }
    out
}

struct LeanParser {
    toks: Vec<String>,
    i: usize,
}

impl LeanParser {
    fn new(s: &str) -> Self {
        LeanParser {
            toks: lean_tokens(s),
            i: 0,
        }
    }
    fn peek(&self) -> Option<&str> {
        self.toks.get(self.i).map(|s| s.as_str())
    }
    fn take(&mut self, t: Option<&str>) -> Result<String, String> {
        let tok = self.toks.get(self.i).cloned().ok_or("unexpected end")?;
        if let Some(t) = t {
            if tok != t {
                return Err(format!("expected {t}, got {tok}"));
            }
        }
        self.i += 1;
        Ok(tok)
    }
    fn value(&mut self) -> Result<LVal, String> {
        let t = self.peek().ok_or("unexpected end")?.to_string();
        match t.as_str() {
            "some" => {
                self.take(Some("some"))?;
                Ok(LVal::Tm("some".into(), vec![self.value()?]))
            }
            "{" => {
                self.take(Some("{"))?;
                let mut rec = Vec::new();
                while self.peek() != Some("}") {
                    let k = self.take(None)?;
                    self.take(Some(":="))?;
                    let v = self.value()?;
                    rec.push((k, v));
                    if self.peek() == Some(",") {
                        self.take(Some(","))?;
                    }
                }
                self.take(Some("}"))?;
                Ok(LVal::Rec(rec))
            }
            "[" => {
                self.take(Some("["))?;
                let mut xs = Vec::new();
                while self.peek() != Some("]") {
                    xs.push(self.value()?);
                    if self.peek() == Some(",") {
                        self.take(Some(","))?;
                    }
                }
                self.take(Some("]"))?;
                Ok(LVal::List(xs))
            }
            "(" => {
                self.take(Some("("))?;
                if self.peek().is_some_and(|p| p.starts_with('.')) {
                    let name = self.take(None)?[1..].to_string();
                    let mut args = Vec::new();
                    while self.peek() != Some(")") {
                        args.push(self.value()?);
                    }
                    self.take(Some(")"))?;
                    return Ok(LVal::Tm(name, args));
                }
                let mut xs = Vec::new();
                let mut ascribed = false;
                while self.peek() != Some(")") {
                    xs.push(self.value()?);
                    // a type ascription `(x : T)` (as `to-lean` writes them): the value alone
                    if self.peek() == Some(":") {
                        self.take(Some(":"))?;
                        while !matches!(self.peek(), Some(")") | Some(",") | None) {
                            self.take(None)?;
                        }
                        ascribed = true;
                    }
                    if self.peek() == Some(",") {
                        self.take(Some(","))?;
                    }
                }
                self.take(Some(")"))?;
                if ascribed && xs.len() == 1 {
                    return Ok(xs.pop().unwrap_or(LVal::Tuple(vec![])));
                }
                Ok(LVal::Tuple(xs))
            }
            _ => {
                self.take(None)?;
                if let Some(h) = t.strip_suffix("#64") {
                    return Ok(LVal::Int(
                        i128::from_str_radix(&h[2..], 16).map_err(|e| e.to_string())?,
                    ));
                }
                if t == "true" || t == "false" {
                    return Ok(LVal::Bool(t == "true"));
                }
                if let Ok(i) = t.parse::<i128>() {
                    return Ok(LVal::Int(i));
                }
                Ok(LVal::Name(t.rsplit('.').next().unwrap_or(&t).to_string())) // NoCompiler.ROp.add -> add
            }
        }
    }
}

const M64: i128 = 1 << 64;

fn wrap64(i: i128) -> u64 {
    i.rem_euclid(M64) as u64
}

/// A parsed Lean term as a tree.
fn tm_raw(v: &LVal) -> Result<T, String> {
    let LVal::Tm(name, a) = v else {
        return Err(format!("a term expected, got {v:?}"));
    };
    let arg = |k: usize| a.get(k).ok_or(format!("{name}: missing argument"));
    let sub = |k: usize| -> Result<Box<T>, String> { Ok(b(tm_raw(arg(k)?)?)) };
    let n = |k: usize| -> Result<String, String> { Ok(arg(k)?.name()?.to_string()) };
    Ok(match name.as_str() {
        "var" => T::Var(arg(0)?.int()? as u64),
        "hv" => T::Hv(arg(0)?.boolean().ok_or("hv: side")?, arg(1)?.int()? as u64),
        "lit" => T::Lit(wrap64(arg(0)?.int()?)),
        "blit" => T::Blit(arg(0)?.boolean().ok_or("blit: bool")?),
        "mvar" => T::Mvar(arg(0)?.int()? as u64),
        "rop" => T::Rop(n(0)?, sub(1)?, sub(2)?),
        "rwop" => T::Rwop(n(0)?, sub(1)?, sub(2)?),
        "br" => T::Br(n(0)?, sub(1)?, sub(2)?),
        "uop" => T::Uop(n(0)?, sub(1)?),
        "sh" => T::Sh(n(0)?, sub(1)?, arg(2)?.int()? as u64),
        "shw" => T::Shw(n(0)?, sub(1)?, arg(2)?.int()? as u64),
        "ld" => T::Ld(n(0)?, sub(1)?, sub(2)?),
        "b2w" => T::B2w(sub(0)?),
        "bnot" => T::Bnot(sub(0)?),
        "ite" => T::Ite(sub(0)?, sub(1)?, sub(2)?),
        "st" => T::St(arg(0)?.int()? as u64, sub(1)?, sub(2)?, sub(3)?),
        "uf" => T::Uf(arg(0)?.int()? as u64, sub(1)?, sub(2)?, sub(3)?),
        _ => return Err(format!("unknown term constructor {name}")),
    })
}

/// Cosmetic: drop `0 +` and `1 *` (the checker normalises anyway).
fn tidy(t: T) -> T {
    let t = match t {
        T::Rop(o, x, y) => T::Rop(o, b(tidy(*x)), b(tidy(*y))),
        T::Rwop(o, x, y) => T::Rwop(o, b(tidy(*x)), b(tidy(*y))),
        T::Br(o, x, y) => T::Br(o, b(tidy(*x)), b(tidy(*y))),
        T::Uop(o, x) => T::Uop(o, b(tidy(*x))),
        T::Sh(o, x, n) => T::Sh(o, b(tidy(*x)), n),
        T::Shw(o, x, n) => T::Shw(o, b(tidy(*x)), n),
        T::Ld(o, m, a) => T::Ld(o, b(tidy(*m)), b(tidy(*a))),
        T::B2w(c) => T::B2w(b(tidy(*c))),
        T::Bnot(c) => T::Bnot(b(tidy(*c))),
        T::Ite(c, x, y) => T::Ite(b(tidy(*c)), b(tidy(*x)), b(tidy(*y))),
        T::St(w, m, a, v) => T::St(w, b(tidy(*m)), b(tidy(*a)), b(tidy(*v))),
        T::Uf(k, x, y, z) => T::Uf(k, b(tidy(*x)), b(tidy(*y)), b(tidy(*z))),
        t => t,
    };
    match t {
        T::Rop(o, x, y) if o == "add" && *x == T::Lit(0) => *y,
        T::Rop(o, x, y) if o == "add" && *y == T::Lit(0) => *x,
        T::Rop(o, x, y) if o == "mul" && *x == T::Lit(1) => *y,
        T::Rop(o, x, y) if o == "mul" && *y == T::Lit(1) => *x,
        t => t,
    }
}

pub fn tm_of_lean(v: &LVal) -> Result<T, String> {
    Ok(tidy(tm_raw(v)?))
}

// ------------------------------------------------------------------------- trees -> text

fn lit_text(w: u64) -> String {
    let w128 = w as i128;
    if w >= 1 << 63 && M64 - w128 <= 1 << 32 {
        return format!("-{}", M64 - w128);
    }
    if w >= 1 << 16 {
        if w.is_power_of_two() {
            return format!("2**{}", w.trailing_zeros());
        }
        return format!("{w:#x}");
    }
    w.to_string()
}

fn var_text(i: u64, names: &BTreeMap<u64, String>) -> String {
    if i < 32 {
        return regname(i as usize).into();
    }
    names.get(&i).cloned().unwrap_or(format!("v{i}"))
}

fn infix(op: &str) -> Option<&'static str> {
    Some(match op {
        "add" => "+",
        "sub" => "-",
        "mul" => "*",
        "and" => "&",
        "or" => "|",
        "xor" => "^",
        _ => return None,
    })
}

fn prec_of(op: &str) -> u32 {
    match op {
        "||" => 1,
        "&&" => 2,
        "cmp" => 4,
        "|" => 5,
        "^" => 6,
        "&" => 7,
        "+" | "-" => 8,
        "*" => 9,
        _ => 0,
    }
}

fn cmp_of(op: &str) -> &'static str {
    match op {
        "beq" => "==",
        "bne" => "!=",
        "blt" => "<s",
        "bge" => ">=s",
        "bltu" => "<u",
        "bgeu" => ">=u",
        _ => "?",
    }
}

/// `k` when the term is the literal −k for a small k.
fn neg_small(t: &T) -> Option<u64> {
    match t {
        T::Lit(w) if *w >= 1 << 63 && M64 - (*w as i128) <= 1 << 32 => {
            Some((M64 - *w as i128) as u64)
        }
        _ => None,
    }
}

pub fn text(t: &T, names: &BTreeMap<u64, String>, prec: u32) -> String {
    let wrap = |s: String, p: u32| if p < prec { format!("({s})") } else { s };
    let tx = |u: &T, p: u32| text(u, names, p);
    match t {
        T::Var(i) => var_text(*i, names),
        T::Hv(side, r) => format!(
            "{}{}",
            if *side { "R." } else { "L." },
            regname(*r as usize)
        ),
        T::Lit(w) => {
            let s = lit_text(*w);
            if s.starts_with('-') && prec > 0 {
                format!("({s})")
            } else {
                s
            }
        }
        T::Blit(v) => (if *v { "true" } else { "false" }).into(),
        T::Mvar(j) => format!("M{j}"),
        T::Rop(op, x, y) => {
            if op == "add" {
                // x + (−k) and x + (−k)·y as subtractions
                if let Some(n) = neg_small(y) {
                    return wrap(format!("{} - {n}", tx(x, 8)), 8);
                }
                if let T::Rop(o2, m, z) = &**y {
                    if o2 == "mul" {
                        if let Some(n) = neg_small(m) {
                            let rhs = if n == 1 {
                                tx(z, 10)
                            } else {
                                format!("{n} * {}", tx(z, 10))
                            };
                            return wrap(format!("{} - {rhs}", tx(x, 8)), 8);
                        }
                    }
                }
            }
            match infix(op) {
                Some(o) => {
                    let p = prec_of(o);
                    wrap(format!("{} {o} {}", tx(x, p), tx(y, p + 1)), p)
                }
                None => format!("{op}({}, {})", tx(x, 0), tx(y, 0)),
            }
        }
        T::Rwop(op, x, y) => format!("{op}({}, {})", tx(x, 0), tx(y, 0)),
        T::Uop(op, x) => format!("{op}({})", tx(x, 0)),
        T::Sh(op, x, n) | T::Shw(op, x, n) => format!("{op}({}, {n})", tx(x, 0)),
        T::Ld(op, m, a) => format!("{op}({}, {})", tx(m, 0), tx(a, 0)),
        T::St(w, m, a, v) => format!("st{w}({}, {}, {})", tx(m, 0), tx(a, 0), tx(v, 0)),
        T::Uf(k, x, y, z) => format!("uf{k}({}, {}, {})", tx(x, 0), tx(y, 0), tx(z, 0)),
        T::B2w(c) => format!("b2w({})", tx(c, 0)),
        T::Br(op, x, y) => {
            let p = prec_of("cmp");
            wrap(
                format!("{} {} {}", tx(x, p + 1), cmp_of(op), tx(y, p + 1)),
                p,
            )
        }
        T::Bnot(c) => {
            if let T::Br(op, x, y) = &**c {
                if op == "bltu" || op == "blt" {
                    // !(a < b) is b <= a
                    let p = prec_of("cmp");
                    let o = if op == "bltu" { "<=u" } else { "<=s" };
                    return wrap(format!("{} {o} {}", tx(y, p + 1), tx(x, p + 1)), p);
                }
            }
            format!("!{}", tx(c, 10))
        }
        T::Ite(c, x, y) => {
            if **x == T::Blit(true) {
                return wrap(format!("{} || {}", tx(c, 1), tx(y, 2)), 1);
            }
            if **y == T::Blit(false) {
                return wrap(format!("{} && {}", tx(c, 2), tx(x, 3)), 2);
            }
            format!("ite({}, {}, {})", tx(c, 0), tx(x, 0), tx(y, 0))
        }
    }
}

// ------------------------------------------------------------------------- text -> trees

fn expr_tokens(s: &str) -> Result<Vec<String>, String> {
    let c: Vec<char> = s.chars().collect();
    let mut out: Vec<String> = Vec::new();
    let mut i = 0;
    let starts = |i: usize, p: &str| c[i..].iter().take(p.chars().count()).collect::<String>() == p;
    'outer: while i < c.len() {
        if c[i].is_whitespace() {
            i += 1;
            continue;
        }
        for p in [
            "**", "<=u", ">=u", "<=s", ">=s", "<u", ">u", "<s", ">s", "==", "!=", "&&", "||",
        ] {
            if starts(i, p) {
                out.push(p.into());
                i += p.len();
                continue 'outer;
            }
        }
        // L.reg / R.reg
        if (c[i] == 'L' || c[i] == 'R')
            && i + 2 < c.len()
            && c[i + 1] == '.'
            && (c[i + 2].is_ascii_lowercase() || c[i + 2].is_ascii_digit())
        {
            let mut j = i + 2;
            while j < c.len() && (c[j].is_ascii_lowercase() || c[j].is_ascii_digit()) {
                j += 1;
            }
            out.push(c[i..j].iter().collect());
            i = j;
            continue;
        }
        if c[i] == '0' && i + 2 < c.len() && c[i + 1] == 'x' && c[i + 2].is_ascii_hexdigit() {
            let mut j = i + 2;
            while j < c.len() && c[j].is_ascii_hexdigit() {
                j += 1;
            }
            out.push(c[i..j].iter().collect());
            i = j;
            continue;
        }
        if c[i].is_ascii_digit() {
            let mut j = i;
            while j < c.len() && c[j].is_ascii_digit() {
                j += 1;
            }
            out.push(c[i..j].iter().collect());
            i = j;
            continue;
        }
        if c[i].is_ascii_alphabetic() || c[i] == '_' {
            let mut j = i;
            while j < c.len() && (c[j].is_ascii_alphanumeric() || c[j] == '_') {
                j += 1;
            }
            out.push(c[i..j].iter().collect());
            i = j;
            continue;
        }
        if "-+*&|^~!(),".contains(c[i]) {
            out.push(c[i].to_string());
            i += 1;
            continue;
        }
        return Err(format!("cannot read the expression: {s}"));
    }
    Ok(out)
}

struct ExprParser<'a> {
    toks: Vec<String>,
    i: usize,
    names: &'a BTreeMap<String, u64>,
}

fn is_num(t: &str) -> bool {
    (t.starts_with("0x") && t.len() > 2 && t[2..].chars().all(|c| c.is_ascii_hexdigit()))
        || (!t.is_empty() && t.chars().all(|c| c.is_ascii_digit()))
}

fn num(t: &str) -> Result<u128, String> {
    if let Some(h) = t.strip_prefix("0x") {
        u128::from_str_radix(h, 16).map_err(|e| e.to_string())
    } else {
        t.parse::<u128>().map_err(|e| e.to_string())
    }
}

impl<'a> ExprParser<'a> {
    fn peek(&self) -> Option<&str> {
        self.toks.get(self.i).map(|s| s.as_str())
    }
    fn take(&mut self, t: Option<&str>) -> Result<String, String> {
        let tok = self.peek().map(String::from);
        match (&tok, t) {
            (None, _) => Err(format!("expected {}, got None", t.unwrap_or("more"))),
            (Some(k), Some(t)) if k != t => Err(format!("expected {t}, got {k}")),
            (Some(k), _) => {
                self.i += 1;
                Ok(k.clone())
            }
        }
    }
    fn parse(&mut self) -> Result<T, String> {
        let e = self.orx()?;
        if let Some(p) = self.peek() {
            return Err(format!("unexpected {p}"));
        }
        Ok(e)
    }
    fn orx(&mut self) -> Result<T, String> {
        let mut a = self.andx()?;
        while self.peek() == Some("||") {
            self.take(None)?;
            a = T::Ite(b(a), b(T::Blit(true)), b(self.andx()?));
        }
        Ok(a)
    }
    fn andx(&mut self) -> Result<T, String> {
        let mut a = self.notx()?;
        while self.peek() == Some("&&") {
            self.take(None)?;
            let r = self.notx()?;
            a = T::Ite(b(a), b(r), b(T::Blit(false)));
        }
        Ok(a)
    }
    fn notx(&mut self) -> Result<T, String> {
        if self.peek() == Some("!") {
            self.take(None)?;
            return Ok(T::Bnot(b(self.notx()?)));
        }
        self.cmp()
    }
    fn cmp(&mut self) -> Result<T, String> {
        let a = self.bor()?;
        // (operator, swapped, negated): a <=u b is !(b <u a), as inference writes it
        let entry = match self.peek() {
            Some("==") => Some(("beq", false, false)),
            Some("!=") => Some(("bne", false, false)),
            Some("<s") => Some(("blt", false, false)),
            Some(">s") => Some(("blt", true, false)),
            Some("<u") => Some(("bltu", false, false)),
            Some(">u") => Some(("bltu", true, false)),
            Some("<=s") => Some(("blt", true, true)),
            Some(">=s") => Some(("blt", false, true)),
            Some("<=u") => Some(("bltu", true, true)),
            Some(">=u") => Some(("bltu", false, true)),
            _ => None,
        };
        let Some((name, swap, neg)) = entry else {
            return Ok(a);
        };
        self.take(None)?;
        let bb = self.bor()?;
        let t = if swap {
            T::Br(name.into(), b(bb), b(a))
        } else {
            T::Br(name.into(), b(a), b(bb))
        };
        Ok(if neg { T::Bnot(b(t)) } else { t })
    }
    fn binl(
        &mut self,
        nxt: fn(&mut Self) -> Result<T, String>,
        ops: &[(&str, &str)],
    ) -> Result<T, String> {
        let mut a = nxt(self)?;
        while let Some(op) = self
            .peek()
            .and_then(|p| ops.iter().find(|(s, _)| *s == p))
            .map(|x| x.1)
        {
            self.take(None)?;
            let r = nxt(self)?;
            a = T::Rop(op.into(), b(a), b(r));
        }
        Ok(a)
    }
    fn bor(&mut self) -> Result<T, String> {
        self.binl(Self::bxor, &[("|", "or")])
    }
    fn bxor(&mut self) -> Result<T, String> {
        self.binl(Self::band, &[("^", "xor")])
    }
    fn band(&mut self) -> Result<T, String> {
        self.binl(Self::add, &[("&", "and")])
    }
    fn add(&mut self) -> Result<T, String> {
        self.binl(Self::mul, &[("+", "add"), ("-", "sub")])
    }
    fn mul(&mut self) -> Result<T, String> {
        self.binl(Self::unary, &[("*", "mul")])
    }
    fn unary(&mut self) -> Result<T, String> {
        match self.peek() {
            Some("-") => {
                self.take(None)?;
                let e = self.unary()?;
                if let T::Lit(w) = e {
                    return Ok(T::Lit(w.wrapping_neg()));
                }
                Ok(T::Rop("sub".into(), b(T::Lit(0)), b(e)))
            }
            Some("~") => {
                self.take(None)?;
                Ok(T::Rop("xor".into(), b(self.unary()?), b(T::Lit(u64::MAX))))
            }
            _ => self.atom(),
        }
    }
    fn atom(&mut self) -> Result<T, String> {
        let t = self.take(None)?;
        if t == "(" {
            let e = self.orx()?;
            self.take(Some(")"))?;
            return Ok(e);
        }
        if is_num(&t) {
            let mut v = (num(&t)? % (M64 as u128)) as u64;
            if self.peek() == Some("**") {
                self.take(None)?;
                let k = num(&self.take(None)?)?;
                v = if k > u32::MAX as u128 {
                    if v % 2 == 0 && v != 1 {
                        0
                    } else {
                        v.wrapping_pow(u32::MAX)
                    }
                } else {
                    v.wrapping_pow(k as u32)
                };
            }
            return Ok(T::Lit(v));
        }
        if (t.starts_with("L.") || t.starts_with("R.")) && t.len() > 2 {
            let r = regidx(&t[2..]).ok_or(format!("unknown register {}", &t[2..]))?;
            return Ok(T::Hv(t.starts_with('R'), r));
        }
        if t == "true" || t == "false" {
            return Ok(T::Blit(t == "true"));
        }
        if self.peek() == Some("(") {
            self.take(Some("("))?;
            let mut args = Vec::new();
            while self.peek() != Some(")") {
                args.push(self.orx()?);
                if self.peek() == Some(",") {
                    self.take(Some(","))?;
                }
            }
            self.take(Some(")"))?;
            return call(&t, args);
        }
        if t.len() > 1 && t.starts_with('M') && t[1..].chars().all(|c| c.is_ascii_digit()) {
            return Ok(T::Mvar(t[1..].parse().unwrap()));
        }
        if let Some(r) = regidx(&t) {
            return Ok(T::Var(r));
        }
        if let Some(&i) = self.names.get(&t) {
            return Ok(T::Var(i));
        }
        if t.len() > 1 && t.starts_with('v') && t[1..].chars().all(|c| c.is_ascii_digit()) {
            return Ok(T::Var(t[1..].parse().unwrap()));
        }
        Err(format!(
            "unknown name {t} (declare cut variables with `vars`)"
        ))
    }
}

fn call(f: &str, a: Vec<T>) -> Result<T, String> {
    let arg = |k: usize| a.get(k).cloned().ok_or(format!("{f}: missing argument"));
    let n = |k: usize| match a.get(k) {
        Some(T::Lit(w)) => Ok(*w),
        _ => Err(format!("{f}: constant expected")),
    };
    if ROPS.contains(&f) {
        return Ok(T::Rop(f.into(), b(arg(0)?), b(arg(1)?)));
    }
    if RWOPS.contains(&f) {
        return Ok(T::Rwop(f.into(), b(arg(0)?), b(arg(1)?)));
    }
    if UOPS.contains(&f) {
        return Ok(T::Uop(f.into(), b(arg(0)?)));
    }
    if SHOPS.contains(&f) {
        return Ok(T::Sh(f.into(), b(arg(0)?), n(1)?));
    }
    if SHWOPS.contains(&f) {
        return Ok(T::Shw(f.into(), b(arg(0)?), n(1)?));
    }
    if LDOPS.contains(&f) {
        return Ok(T::Ld(f.into(), b(arg(0)?), b(arg(1)?)));
    }
    if let Some(w) = f
        .strip_prefix("st")
        .filter(|w| !w.is_empty() && w.chars().all(|c| c.is_ascii_digit()))
    {
        return Ok(T::St(
            w.parse().unwrap(),
            b(arg(0)?),
            b(arg(1)?),
            b(arg(2)?),
        ));
    }
    match f {
        "b2w" => Ok(T::B2w(b(arg(0)?))),
        "ite" => Ok(T::Ite(b(arg(0)?), b(arg(1)?), b(arg(2)?))),
        _ => Err(format!("unknown function {f}")),
    }
}

pub fn parse_expr(s: &str, names: &BTreeMap<String, u64>) -> Result<T, String> {
    ExprParser {
        toks: expr_tokens(s)?,
        i: 0,
        names,
    }
    .parse()
}

/// A tree as a Lean `Tm` term.
pub fn lean(t: &T) -> String {
    let bl = |v: bool| if v { "true" } else { "false" };
    match t {
        T::Var(i) => format!("(.var {i})"),
        T::Hv(s, r) => format!("(.hv {} {r})", bl(*s)),
        T::Lit(w) => format!("(.lit 0x{w:x}#64)"),
        T::Blit(v) => format!("(.blit {})", bl(*v)),
        T::Mvar(j) => format!("(.mvar {j})"),
        T::Rop(o, x, y) => format!("(.rop .{o} {} {})", lean(x), lean(y)),
        T::Rwop(o, x, y) => format!("(.rwop .{o} {} {})", lean(x), lean(y)),
        T::Br(o, x, y) => format!("(.br .{o} {} {})", lean(x), lean(y)),
        T::Uop(o, x) => format!("(.uop .{o} {})", lean(x)),
        T::Sh(o, x, n) => format!("(.sh .{o} {} {n})", lean(x)),
        T::Shw(o, x, n) => format!("(.shw .{o} {} {n})", lean(x)),
        T::Ld(o, m, a) => format!("(.ld .{o} {} {})", lean(m), lean(a)),
        T::St(w, m, a, v) => format!("(.st {w} {} {} {})", lean(m), lean(a), lean(v)),
        T::Uf(k, x, y, z) => format!("(.uf {k} {} {} {})", lean(x), lean(y), lean(z)),
        T::B2w(c) => format!("(.b2w {})", lean(c)),
        T::Bnot(c) => format!("(.bnot {})", lean(c)),
        T::Ite(c, x, y) => format!("(.ite {} {} {})", lean(c), lean(x), lean(y)),
    }
}

// ------------------------------------------------------------------------- certificates

pub type Labels = BTreeMap<String, u64>;

/// A program point: its label when it has one, else the address.
fn point_text(pc: u64, labels: Option<&Labels>) -> String {
    let names: Vec<&String> = labels
        .map(|l| {
            l.iter()
                .filter(|(_, a)| **a == pc)
                .map(|(n, _)| n)
                .collect()
        })
        .unwrap_or_default();
    let local: Vec<&&String> = names.iter().filter(|n| n.starts_with('.')).collect();
    if let Some(n) = local.first() {
        return n.to_string();
    }
    if let Some(n) = names.first() {
        return n.to_string();
    }
    format!("{pc:#x}")
}

/// A program point written as a hex address, a label, or label+offset.
fn resolve_point(tok: &str, labels: Option<&Labels>) -> Result<u64, String> {
    if is_num(tok) {
        return Ok(num(tok)? as u64);
    }
    let (name, off) = match tok.split_once('+') {
        Some((n, o)) if is_num(o) => (n, num(o)? as u64),
        Some(_) => return Err(format!("unknown label {tok}")),
        None => (tok, 0),
    };
    match labels.and_then(|l| l.get(name)) {
        Some(a) => Ok(a + off),
        None => {
            let known: Vec<&String> = labels.map(|l| l.keys().collect()).unwrap_or_default();
            let known = if known.is_empty() {
                "none".to_string()
            } else {
                known
                    .iter()
                    .map(|s| s.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            Err(format!("unknown label {name} (labels: {known})"))
        }
    }
}

/// A Lean `Cert` term (as `Cert.toLean` prints it) as text. The table is left out.
pub fn cert_to_text(
    s: &str,
    labels_l: Option<&Labels>,
    labels_r: Option<&Labels>,
) -> Result<String, String> {
    let c = LeanParser::new(s).value()?;
    let none = BTreeMap::new();
    let mut out = vec!["# relational certificate (nocompiler equiv cert); the checker decides, the kernel re-checks".to_string()];
    if let Some(id) = c.get("entryMemR") {
        let id = id.int()?;
        if id != 0 {
            out.push(format!("entry-mem-r {id}"));
        }
    }
    if let Some(z) = c.get("entryZone") {
        let z = z.int()?;
        if z != 0 {
            out.push(format!("entry-zone {z}"));
        }
    }
    let outs: Vec<String> = c
        .get("outs")
        .map(|o| {
            o.list()
                .iter()
                .filter_map(|r| r.int().ok())
                .map(|r| regname(r as usize).to_string())
                .collect()
        })
        .unwrap_or_default();
    out.push(format!("outs {}", outs.join(" ")));
    out.push(format!(
        "zone {}",
        c.get("zone").and_then(|z| z.int().ok()).unwrap_or(0)
    ));
    let pres: Vec<T> = c
        .get("pre")
        .map(|p| p.list().iter().map(tm_of_lean).collect::<Result<_, _>>())
        .transpose()?
        .unwrap_or_default();
    for f in &pres {
        out.push(format!("pre  {}", text(f, &none, 0)));
    }
    if let Some(ls) = c.get("lemmas") {
        for h in ls.list() {
            let name = h.get("lem").ok_or("lemma without `lem`")?.name()?;
            let args = h
                .get("args")
                .map(|a| {
                    a.list()
                        .iter()
                        .map(tm_of_lean)
                        .collect::<Result<Vec<_>, _>>()
                })
                .transpose()?
                .unwrap_or_default();
            let args: Vec<String> = args.iter().map(|t| text(t, &none, 0)).collect();
            out.push(format!("use {name} {}", args.join(", ")));
        }
    }
    if let Some(cs) = c.get("calls") {
        for a in cs.list() {
            out.push(format!("call {:#x}", a.int()?));
        }
    }
    if let Some(es) = c.get("exits") {
        for e in es.list() {
            out.push(format!("exit {}", point_text(e.int()? as u64, labels_l)));
        }
    }
    let cuts = c.get("cuts").map(|x| x.list().to_vec()).unwrap_or_default();
    for (k, cut) in cuts.iter().enumerate() {
        let names = BTreeMap::new();
        let ret_l = cut.get("retL").and_then(|v| v.boolean()).unwrap_or(false);
        let pcl_v = cut.get("pcL").map(|v| v.int()).transpose()?.unwrap_or(0) as u64;
        let pcr_v = cut.get("pcR").map(|v| v.int()).transpose()?.unwrap_or(0) as u64;
        let pc_l = if ret_l {
            "ret".to_string()
        } else {
            point_text(pcl_v, labels_l)
        };
        let pc_r = point_text(pcr_v, labels_r);
        out.push(String::new());
        let note = if ret_l {
            format!("    # ~ {pcr_v:#x}")
        } else {
            format!("    # {pcl_v:#x} ~ {pcr_v:#x}")
        };
        out.push(format!("cut L {pc_l} R {pc_r}{note}"));
        let kl = cut.get("kL").and_then(|v| v.int().ok()).unwrap_or(1);
        let kr = cut.get("kR").and_then(|v| v.int().ok()).unwrap_or(1);
        if (kl, kr) != (1, 1) {
            out.push(format!("  k {kl} {kr}"));
        }
        let vars: Vec<i128> = cut
            .get("vars")
            .map(|v| v.list().iter().filter_map(|x| x.int().ok()).collect())
            .unwrap_or_default();
        if !vars.is_empty() {
            out.push(format!(
                "  vars {}",
                vars.iter()
                    .map(|v| format!("v{v}"))
                    .collect::<Vec<_>>()
                    .join(" ")
            ));
        }
        let mem = cut.get("mem").and_then(|v| v.int().ok()).unwrap_or(0);
        if mem != k as i128 + 1 {
            out.push(format!("  mem {mem}"));
        }
        if let Some(LVal::Tm(name, values)) = cut.get("memRight") {
            if let ("some", [id]) = (name.as_str(), values.as_slice()) {
                out.push(format!("  mem-r {}", id.int()?));
            }
        }
        for (key, text) in [("keepMemL", "keep-mem-l"), ("keepMemR", "keep-mem-r")] {
            if cut.get(key).is_some_and(|v| v.boolean() == Some(true)) {
                out.push(format!("  {text}"));
            }
        }
        for (side, key) in [("L", "regsL"), ("R", "regsR")] {
            let regs: Vec<(u64, T)> = cut
                .get(key)
                .map(|v| {
                    v.list()
                        .iter()
                        .map(|q| Ok((q.list()[0].int()? as u64, tm_of_lean(&q.list()[1])?)))
                        .collect::<Result<Vec<_>, String>>()
                })
                .transpose()?
                .unwrap_or_default();
            let free: Vec<&str> = (1..32u64)
                .filter(|r| !regs.iter().any(|(q, _)| q == r))
                .map(|r| regname(r as usize))
                .collect();
            if !free.is_empty() {
                out.push(format!("  {side} free {}", free.join(" ")));
            }
            for (r, e) in &regs {
                if *e != T::Var(*r) {
                    out.push(format!(
                        "  {side} {} = {}",
                        regname(*r as usize),
                        text(e, &names, 0)
                    ));
                }
            }
        }
        for (side, key) in [("L", "slotsL"), ("R", "slotsR")] {
            if let Some(v) = cut.get(key) {
                for q in v.list() {
                    let q = q.list();
                    out.push(format!(
                        "  slot {side} {} {} = {}",
                        text(&tm_of_lean(&q[0])?, &names, 0),
                        q[1].int()?,
                        text(&tm_of_lean(&q[2])?, &names, 0)
                    ));
                }
            }
        }
        if let Some(fs) = cut.get("facts") {
            for f in fs.list() {
                let t = tm_of_lean(f)?;
                if !pres.contains(&t) {
                    // the entry facts hold at every cut (added back on reading)
                    out.push(format!("  fact {}", text(&t, &names, 0)));
                }
            }
        }
        for (side, key) in [("L", "uniL"), ("R", "uniR")] {
            if let Some(fs) = cut.get(key) {
                for f in fs.list() {
                    out.push(format!("  uni {side} {}", text(&tm_of_lean(f)?, &names, 0)));
                }
            }
        }
        let mut flags: Vec<String> = ["baseR", "baseC"]
            .iter()
            .filter(|f| cut.get(f).and_then(|v| v.boolean()) == Some(true))
            .map(|f| f.to_string())
            .collect();
        flags.extend(
            ["stepL", "stepR"]
                .iter()
                .filter(|f| cut.get(f).and_then(|v| v.boolean()) == Some(false))
                .map(|f| format!("no{f}")),
        );
        if !flags.is_empty() {
            out.push(format!("  flags {}", flags.join(" ")));
        }
        if let Some(cs) = cut.get("carry") {
            for q in cs.list() {
                let q = q.list();
                out.push(format!(
                    "  carry v{} = {}",
                    q[0].int()?,
                    text(&tm_of_lean(&q[1])?, &names, 0)
                ));
            }
        }
    }
    Ok(out.join("\n") + "\n")
}

#[derive(Default)]
struct Cut {
    pc_l: u64,
    ret_l: bool,
    pc_r: u64,
    kl: u64,
    kr: u64,
    vars: Vec<u64>,
    mem: u64,
    mem_right: Option<u64>,
    keep_mem_l: bool,
    keep_mem_r: bool,
    regs: [Vec<(u64, T)>; 2],
    free: [Vec<u64>; 2],
    slots: [Vec<(T, u64, T)>; 2],
    facts: Vec<T>,
    uni: [Vec<T>; 2],
    base_r: bool,
    base_c: bool,
    step_l: bool,
    step_r: bool,
    carry: Vec<(u64, T)>,
}

/// A `reorder` block: two loop nests whose iterations each write their own cells of the region
/// `[out, out + len)` (Lean `Reorder.ReorderCert`, `Rel/Reorder/Cert.lean`). Per side: the loop
/// head and exit, the head's registers and facts (a one-sided cut), the iteration's rank and
/// count and its cells, as expressions over the registers at the head visit.
#[derive(Default)]
pub(crate) struct Reorder {
    /// the block's names (vars, params), for the explorer's report
    pub(crate) names: BTreeMap<String, u64>,
    pub(crate) head: [u64; 2],
    pub(crate) exit: [u64; 2],
    pub(crate) vars: Vec<u64>,
    pub(crate) regs: [Vec<(u64, T)>; 2],
    pub(crate) free: [Vec<u64>; 2],
    pub(crate) slots: [Vec<(T, u64, T)>; 2],
    pub(crate) facts: [Vec<T>; 2],
    /// Array bounds supplied by the entry invariant, as (base, count, lower, upper).
    pub(crate) signed_word_ranges: [Vec<[T; 4]>; 2],
    pub(crate) rank: [Option<T>; 2],
    pub(crate) count: [Option<T>; 2],
    pub(crate) cells: [Vec<T>; 2],
    pub(crate) out: Option<T>,
    pub(crate) len: Option<T>,
    pub(crate) fuel: u64,
    /// `declare L|R <jump> counter <name> from <A0> at <k0> count <cnt> term <term>`
    pub(crate) decls: [Vec<Decl>; 2],
    /// `zone-hi N`: the zone also covers `[sp, sp + N)` (frame slots the units write)
    pub(crate) zone_hi: u64,
    /// `link sum L <i> == sum R <j>`: the two jumps' results are equal;
    /// `link if L <c> == R <d> then R <a> == L <b>`: `¬(c = d) ∨ a = b` (Lean `ite (bnot (c = d))
    /// true (a = b)`). Both in the joint valuation (Lean `labL`/`labR`).
    pub(crate) links: Vec<T>,
    /// `buf L|R index <name> base <b> count <n> word <h>`: a buffer invariant at the head (Lean
    /// `Reorder.BufInv`): the words at `b + 8·name`, `name < n`, are `h`
    pub(crate) bufs: [Vec<(T, T, T)>; 2],
    /// `block`: emit a Lean `Reorder.Block` (the block as one cut step of the general checker,
    /// `checkWithBlocks`) instead of the bare `ReorderCert`
    pub(crate) block: bool,
    /// `bind <reg|param> = <expr>`: the block variable as a term over the general checker's
    /// entry registers (Lean `Block.bind`)
    pub(crate) bind: Vec<(u64, T)>,
    /// `keep L|R <addr> = <value>`: an 8-byte frame word the side keeps through the block (both
    /// over the entry registers; Lean `Block.keepL`/`keepR`)
    pub(crate) keep: [Vec<(T, T)>; 2],
    /// `wzone L|R <below> <above>`: the side's write zone (Lean `Spec.wzone`)
    pub(crate) wzone: [Option<(u64, u64)>; 2],
    /// `prelude L|R …`: the code from the block's start to the first head visit
    pub(crate) pre: [Option<SubCut>; 2],
    /// `exit L|R …`: what holds at the nest's exit (Lean `Spec.exitC`)
    pub(crate) exitc: [Option<SubCut>; 2],
    /// `exit vars …`: the exit cuts' own variables (numbered from 64)
    pub(crate) exit_vars: Vec<u64>,
}

/// A one-sided cut of a reorder block besides its head: a prelude's start or the exit.
#[derive(Default, Clone)]
pub(crate) struct SubCut {
    pub(crate) pc: u64,
    pub(crate) regs: Vec<(u64, T)>,
    pub(crate) free: Vec<u64>,
    pub(crate) slots: Vec<(T, u64, T)>,
    pub(crate) facts: Vec<T>,
    pub(crate) fuel: u64,
}

/// A declared summary of a unit's jump (Lean `Reorder.SumDecl`).
#[derive(Clone, Debug)]
pub(crate) struct Decl {
    pub(crate) idx: u64,
    pub(crate) a0: T,
    pub(crate) k0: T,
    pub(crate) cnt: T,
    pub(crate) term: T,
    /// a trailing `w32`: the loop's update is `addw`
    pub(crate) w32: bool,
}

/// The counter variable of declared summaries (Lean `SumDecl.cv`): above the jumps' fresh
/// variables (`fb d = 2^20·(d+1)`, `d` below 1).
const DECL_CV: u64 = 1 << 22;

/// The index variable of buffer invariants (Lean `BufInv.cv`): above the jumps' fresh variables
/// (`fb d`, `d` below 7) and `DECL_CV`.
const BUF_CV: u64 = 1 << 23;

/// A side's term in the joint valuation (Lean `Tm.relabel labL`/`labR`): word variables `2v`
/// (`2v + 1` on the right, except the shared entry variables below 32), memories `2m`/`2m + 1`.
fn relabel(t: &T, right: bool) -> T {
    let r = |x: &T| b(relabel(x, right));
    let o = u64::from(right);
    match t {
        T::Var(i) => T::Var(if right && *i >= 32 { 2 * i + 1 } else { 2 * i }),
        T::Hv(s, x) => T::Hv(*s, 2 * x + o),
        T::Mvar(j) => T::Mvar(2 * j + o),
        T::Lit(_) | T::Blit(_) => t.clone(),
        T::Rop(op, x, y) => T::Rop(op.clone(), r(x), r(y)),
        T::Rwop(op, x, y) => T::Rwop(op.clone(), r(x), r(y)),
        T::Br(op, x, y) => T::Br(op.clone(), r(x), r(y)),
        T::Uop(op, x) => T::Uop(op.clone(), r(x)),
        T::Sh(op, x, n) => T::Sh(op.clone(), r(x), *n),
        T::Shw(op, x, n) => T::Shw(op.clone(), r(x), *n),
        T::Ld(op, m, a) => T::Ld(op.clone(), r(m), r(a)),
        T::B2w(c) => T::B2w(r(c)),
        T::Bnot(c) => T::Bnot(r(c)),
        T::Ite(c, x, y) => T::Ite(r(c), r(x), r(y)),
        T::St(w, m, a, v) => T::St(*w, r(m), r(a), r(v)),
        T::Uf(k, x, y, z) => T::Uf(*k, r(x), r(y), r(z)),
    }
}

/// The fresh variable holding the result of a unit's `d`-th jump (Lean `Reorder.fb`).
fn jump_res(d: u64) -> u64 {
    (1 << 20) * (d + 1)
}

/// A rank, count or cell (Lean `Reorder.AExp`): literals, registers at the head visit, the
/// 8-byte word `ld(M0, r + k)` at a register plus a constant (`slot`), `+`, `-`, `*`, the 32-bit
/// operations (`addw(a, b)`, `mulw(a, b)`, …), and, in ranks and counts only (`cv`), the head's
/// cut variables (`cvar`).
fn aexp(t: &T, cv: bool) -> Result<String, String> {
    let slot = |a: &T| -> Option<(u64, u64)> {
        match a {
            T::Var(r) if *r < 32 => Some((*r, 0)),
            T::Rop(o, x, y) => match (o.as_str(), x.as_ref(), y.as_ref()) {
                ("add", T::Var(r), T::Lit(k)) if *r < 32 => Some((*r, *k)),
                ("sub", T::Var(r), T::Lit(k)) if *r < 32 => Some((*r, k.wrapping_neg())),
                _ => None,
            },
            _ => None,
        }
    };
    Ok(match t {
        T::Var(r) if *r < 32 => format!("(.reg {r})"),
        T::Var(v) if cv => format!("(.cvar {v})"),
        T::Var(_) => return Err("a cell may not use a cut variable".into()),
        T::Lit(w) => format!("(.lit 0x{w:x}#64)"),
        T::Ld(o, _, a) if o == "ld" => match slot(a) {
            Some((r, k)) => format!("(.slot {r} 0x{k:x}#64)"),
            None => return Err("a slot is ld(M0, REG + K)".into()),
        },
        T::Rop(o, x, y) if o == "add" => format!("(.add {} {})", aexp(x, cv)?, aexp(y, cv)?),
        T::Rop(o, x, y) if o == "mul" => format!("(.mul {} {})", aexp(x, cv)?, aexp(y, cv)?),
        T::Rop(o, x, y) if o == "sub" => format!(
            "(.add {} (.mul (.lit 0x{:x}#64) {}))",
            aexp(x, cv)?,
            u64::MAX,
            aexp(y, cv)?
        ),
        T::Rwop(o, x, y) => format!("(.rw .{o} {} {})", aexp(x, cv)?, aexp(y, cv)?),
        _ => {
            return Err(
                "rank, count and cells use registers, slots, literals, +, -, * and the 32-bit \
                 operations only"
                    .into(),
            );
        }
    })
}

/// A `sum` block: a counter loop whose only effect is `acc ← acc ⊕ term(k)` (Lean
/// `Reorder.SumSpec`, `Rel/Reorder/Sum.lean`). One side's loop head and exit, with the registers
/// and facts of each (one-sided cuts), the counter, accumulator and result variables, the kept
/// variables, the term and the bound.
#[derive(Default)]
pub(crate) struct SumBlock {
    pub(crate) names: BTreeMap<String, u64>,
    pub(crate) side: usize,
    pub(crate) head: u64,
    pub(crate) exit: u64,
    pub(crate) vars: Vec<u64>,
    pub(crate) regs: [Vec<(u64, T)>; 2],
    pub(crate) free: [Vec<u64>; 2],
    pub(crate) facts: Vec<T>,
    pub(crate) counter: Option<u64>,
    pub(crate) acc: Option<u64>,
    pub(crate) result: Option<u64>,
    pub(crate) fixed: Vec<u64>,
    pub(crate) term: Option<T>,
    pub(crate) bound: Option<T>,
    pub(crate) w32: bool,
    pub(crate) fuel: u64,
    /// A `map` block (Lean `Reorder.MapSpec`): iteration `k` stores `store` at `base + 8k`.
    pub(crate) map: bool,
    pub(crate) start: Option<T>,
    pub(crate) base: Option<T>,
    pub(crate) store: Option<T>,
    /// `others free`: the registers not mentioned are free at the head and the exit (instead of
    /// holding their entry values).
    pub(crate) others_free: bool,
}

/// The cut variables (`≥ 32`) a term mentions.
fn cut_vars(t: &T, out: &mut Vec<u64>) {
    match t {
        T::Var(v) if *v >= 32 => {
            if !out.contains(v) {
                out.push(*v)
            }
        }
        T::Rop(_, x, y) | T::Rwop(_, x, y) | T::Br(_, x, y) | T::Ld(_, x, y) => {
            cut_vars(x, out);
            cut_vars(y, out)
        }
        T::Uop(_, x) | T::Sh(_, x, _) | T::Shw(_, x, _) | T::B2w(x) | T::Bnot(x) => {
            cut_vars(x, out)
        }
        T::Ite(x, y, z) | T::St(_, x, y, z) | T::Uf(_, x, y, z) => {
            cut_vars(x, out);
            cut_vars(y, out);
            cut_vars(z, out)
        }
        _ => {}
    }
}

/// The Lean `SumSpec` of a `sum` block.
fn sum_lean(sb: &SumBlock, pre: &[T]) -> Result<String, String> {
    let lst = |v: Vec<String>| format!("[{}]", v.join(", "));
    let tms = |ts: &[T]| lst(ts.iter().map(|t| format!("({} : Tm)", lean(t))).collect());
    let cut = |i: usize, pc: u64, facts: &[T]| {
        let mut regs = sb.regs[i].clone();
        for r in 1..32 {
            if !sb.others_free && !regs.iter().any(|x| x.0 == r) && !sb.free[i].contains(&r) {
                regs.push((r, T::Var(r)));
            }
        }
        let mut vars = Vec::new();
        for (_, e) in &regs {
            cut_vars(e, &mut vars);
        }
        let regs = lst(regs
            .iter()
            .map(|(r, e)| format!("(({r} : Reg), ({} : Tm))", lean(e)))
            .collect());
        format!(
            "{{ pcL := 0x{pc:x}#64, pcR := 0x{pc:x}#64, vars := {}, regsL := {regs}, regsR := {regs}, \
             facts := {} }}",
            lst(vars.iter().map(|v| v.to_string()).collect()),
            tms(facts)
        )
    };
    let var = |x: Option<u64>, what: &str| x.ok_or(format!("sum: no {what}"));
    let mut fs = pre.to_vec();
    fs.extend(sb.facts.iter().filter(|f| !pre.contains(f)).cloned());
    if sb.map {
        return Ok(format!(
            "{{ C := {}, E := {}, k := {}, k0 := ({} : Tm), fixed := {}, base := ({} : Tm), \
             h := ({} : Tm), N := ({} : Tm), fuel := {} }}",
            cut(0, sb.head, &fs),
            cut(1, sb.exit, &[]),
            var(sb.counter, "counter")?,
            lean(sb.start.as_ref().ok_or("map: no start")?),
            lst(sb.fixed.iter().map(|v| v.to_string()).collect()),
            lean(sb.base.as_ref().ok_or("map: no base")?),
            lean(sb.store.as_ref().ok_or("map: no store")?),
            lean(sb.bound.as_ref().ok_or("map: no bound")?),
            sb.fuel
        ));
    }
    Ok(format!(
        "{{ C := {}, E := {}, k := {}, a := {}, s := {}, fixed := {}, g := ({} : Tm), N := ({} : Tm), \
         fuel := {}, w32 := {} }}",
        cut(0, sb.head, &fs),
        cut(1, sb.exit, &[]),
        var(sb.counter, "counter")?,
        var(sb.acc, "acc")?,
        var(sb.result, "result")?,
        lst(sb.fixed.iter().map(|v| v.to_string()).collect()),
        lean(sb.term.as_ref().ok_or("sum: no term")?),
        lean(sb.bound.as_ref().ok_or("sum: no bound")?),
        sb.fuel,
        sb.w32
    ))
}

/// A certificate text, read: the certificate, its `reorder` blocks (Lean `ReorderCert` values)
/// and its `sum` blocks (`(side, SumSpec)`, side 0 = L).
pub struct CertText {
    pub cert: String,
    pub reorders: Vec<String>,
    pub sums: Vec<(usize, String)>,
    /// The blocks as read (for the Rust explorer, `reorder_explore`).
    pub(crate) raw: Raw,
}

/// A contract directive: side, callee entry, result registers with their function numbers.
pub(crate) type Contract = (usize, u64, Vec<(u8, u64)>);

/// A certificate's reorder and sum blocks as read, its call summaries and its names.
#[derive(Default)]
pub(crate) struct Raw {
    pub(crate) reorders: Vec<Reorder>,
    pub(crate) sums: Vec<SumBlock>,
    pub(crate) calls: Vec<u64>,
    /// Proved callees applied as contracts (Gen `CallC`): side, entry, result registers with
    /// their function numbers. The arguments are a0, a1, a2.
    pub(crate) contracts: Vec<Contract>,
    /// SMT diagnostic queries on a contract's argument registers, grouped by side and entry.
    pub(crate) contract_pre: Vec<(usize, u64, T)>,
}

fn save_names(
    ros: &mut [Reorder],
    sums: &mut [SumBlock],
    names: &BTreeMap<String, u64>,
    in_reorder: bool,
    in_sum: bool,
) {
    if in_reorder {
        if let Some(r) = ros.last_mut() {
            r.names = names.clone();
        }
    } else if in_sum {
        if let Some(sb) = sums.last_mut() {
            sb.names = names.clone();
        }
    }
}

fn side_ix(h: &str) -> usize {
    usize::from(h == "R")
}

/// The entry facts of `sep A, LA, B, LB`: `[A, A+LA)` and `[B, B+LB)` neither wrap nor overlap.
/// Both no-wrap conditions are needed (the checker's disjointness query, `disjP` in
/// `Rel/Certificate.lean`, asks that the accessed range's last byte does not wrap either). They
/// are separate facts, so that the only disjunction is the order of the two ranges: the query
/// splits on a path's disjunctions up to a small depth.
/// The comma-separated parts of `rest`, commas inside parentheses kept.
fn top_commas(rest: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let (mut depth, mut start) = (0i32, 0usize);
    for (i, ch) in rest.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth -= 1,
            ',' if depth == 0 => {
                parts.push(rest[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(rest[start..].trim());
    parts
}

fn sep_facts(rest: &str) -> Result<[String; 3], String> {
    let parts = top_commas(rest);
    let [a, la, b, lb] = parts[..] else {
        return Err("sep A, LA, B, LB".into());
    };
    if parts.iter().any(|p| p.is_empty()) {
        return Err("sep A, LA, B, LB".into());
    }
    let (ae, be) = (format!("({a}) + ({la})"), format!("({b}) + ({lb})"));
    Ok([
        format!("({a}) <=u {ae}"),
        format!("({b}) <=u {be}"),
        format!("{ae} <=u ({b}) || {be} <=u ({a})"),
    ])
}

/// The nonlinear lemmas a `use` line may name (`NLemma`, `lean/NoCompiler/Rel/Symbolic/Lemma.lean`):
/// the name, the number of terms, and the positions of the two constant bounds whose product
/// must be below 2^64 (the lemma's no-overflow condition; Lean's `NLemma.bounds`), or for the
/// 32-bit lemmas (`LEMMAS31`) whose sum or product must be below 2^31 (`NLemma.bounds31`).
const LEMMAS: [(&str, usize, usize, usize, &str); 5] = [
    (
        "mulLe",
        6,
        4,
        5,
        "a, b, c, d, B, D: a <= b, c <= d, b <= B, d <= D => a*c <= b*d",
    ),
    (
        "rowMajor",
        6,
        4,
        5,
        "a, b, c, d, B, D: a < b, c < d, b <= B, d <= D => a*d + c < b*d (no wrap)",
    ),
    (
        "mulBound",
        4,
        2,
        3,
        "a, b, A, B: a <= A, b <= B => a*b <= A*B",
    ),
    (
        "addwExact",
        4,
        2,
        3,
        "a, b, A, B: a <= A, b <= B, A + B < 2^31 => addw(a, b) == a + b",
    ),
    (
        "mulwExact",
        4,
        2,
        3,
        "a, b, A, B: a <= A, b <= B, A*B < 2^31 => mulw(a, b) == a*b",
    ),
];

/// The bound condition of a lemma's two constants (`NLemma.bounds`, `NLemma.bounds31`).
fn bounds_ok(name: &str, x: u64, y: u64) -> bool {
    let (x, y) = (x as u128, y as u128);
    match name {
        "addwExact" => x + y < 1 << 31,
        "mulwExact" => x * y < 1 << 31,
        _ => x * y < 1 << 64,
    }
}

/// A hint: `use NAME t1, t2, …` (a lemma of `LEMMAS` and its terms).
fn use_hint(rest: &str, names: &BTreeMap<String, u64>) -> Result<(String, Vec<T>), String> {
    let usage = || {
        let ls: Vec<String> = LEMMAS
            .iter()
            .map(|l| format!("use {} {}", l.0, l.4))
            .collect();
        ls.join("; ")
    };
    let (name, args) = rest
        .trim()
        .split_once(char::is_whitespace)
        .ok_or_else(usage)?;
    let &(_, n, i, j, _) = LEMMAS
        .iter()
        .find(|l| l.0 == name)
        .ok_or_else(|| format!("unknown lemma {name} ({})", usage()))?;
    let ts = top_commas(args)
        .iter()
        .map(|a| parse_expr(a, names))
        .collect::<Result<Vec<T>, _>>()?;
    if ts.len() != n {
        return Err(format!("{name} takes {n} terms ({})", usage()));
    }
    match (&ts[i], &ts[j]) {
        (T::Lit(x), T::Lit(y)) if bounds_ok(name, *x, *y) => {}
        _ => {
            return Err(format!(
                "{name}: the bounds (terms {} and {}) must be constants within the lemma's limit \
                 (product below 2^64; addwExact: sum, mulwExact: product below 2^31)",
                i + 1,
                j + 1
            ));
        }
    }
    Ok((name.to_string(), ts))
}

/// Text as a Lean `Cert` term. `outs`/`zone` are the defaults when the text has none.
pub fn text_to_cert(
    src: &str,
    outs: Option<Vec<u64>>,
    zone: Option<u64>,
    labels_l: Option<&Labels>,
    labels_r: Option<&Labels>,
) -> Result<String, String> {
    text_to_cert_full(src, outs, zone, labels_l, labels_r).map(|x| x.0)
}

/// The certificate and its `reorder` blocks (Lean `Reorder.ReorderCert` values).
pub fn text_to_cert_full(
    src: &str,
    outs: Option<Vec<u64>>,
    zone: Option<u64>,
    labels_l: Option<&Labels>,
    labels_r: Option<&Labels>,
) -> Result<(String, Vec<String>), String> {
    text_to_cert_all(src, outs, zone, labels_l, labels_r).map(|x| (x.cert, x.reorders))
}

/// The certificate, its `reorder` blocks and its `sum` blocks.
pub fn text_to_cert_all(
    src: &str,
    outs: Option<Vec<u64>>,
    zone: Option<u64>,
    labels_l: Option<&Labels>,
    labels_r: Option<&Labels>,
) -> Result<CertText, String> {
    let mut c_outs = outs;
    let mut c_zone = zone;
    let mut entry_mem_r = 0u64;
    let mut entry_zone = 0u64;
    let mut pre: Vec<T> = Vec::new();
    let mut lemmas: Vec<(String, Vec<T>)> = Vec::new();
    let mut calls: Vec<u64> = Vec::new();
    let mut contracts: Vec<Contract> = Vec::new();
    let mut contract_pre = Vec::new();
    let mut contract_names: Vec<(usize, String)> = Vec::new();
    let mut exits: Vec<u64> = Vec::new();
    let mut cuts: Vec<Cut> = Vec::new();
    let mut reorders: Vec<Reorder> = Vec::new();
    let mut in_reorder = false;
    let mut sums: Vec<SumBlock> = Vec::new();
    let mut in_sum = false;
    let mut names: BTreeMap<String, u64> = BTreeMap::new();
    let mut nxt = 200u64;
    for (ln, raw) in src.lines().enumerate() {
        let line = raw.split('#').next().unwrap_or("").trim_end();
        if line.trim().is_empty() {
            continue;
        }
        let res: Result<(), String> = (|| {
            let w: Vec<&str> = line.split_whitespace().collect();
            let head = w[0];
            let rest = line.trim()[head.len()..].trim();
            let expr = |s: &str, names: &BTreeMap<String, u64>| parse_expr(s, names);
            match head {
                "outs" => {
                    c_outs = Some(
                        w[1..]
                            .iter()
                            .map(|r| regidx(r).ok_or(format!("unknown register {r}")))
                            .collect::<Result<_, _>>()?,
                    );
                    return Ok(());
                }
                "zone" => {
                    c_zone = Some(num(w.get(1).ok_or("zone N")?)? as u64);
                    return Ok(());
                }
                "entry-mem-r" => {
                    entry_mem_r = rest.parse().map_err(|e| format!("{e}"))?;
                    return Ok(());
                }
                "entry-zone" => {
                    entry_zone = rest.parse().map_err(|e| format!("{e}"))?;
                    return Ok(());
                }
                "pre" => {
                    pre.push(expr(rest, &names)?);
                    return Ok(());
                }
                "sep" => {
                    for f in sep_facts(rest)? {
                        pre.push(expr(&f, &names)?);
                    }
                    return Ok(());
                }
                "use" => {
                    // a lemma hint: global (sound wherever its premises are proved), with the
                    // names of the cut it is written in
                    lemmas.push(use_hint(rest, &names)?);
                    return Ok(());
                }
                "contract-pre" => {
                    let Some((sd @ ("L" | "R"), tail)) =
                        rest.trim().split_once(char::is_whitespace)
                    else {
                        return Err("contract-pre L|R <pc> <condition>".into());
                    };
                    let (entry, condition) = tail
                        .trim_start()
                        .split_once(char::is_whitespace)
                        .ok_or("contract-pre L|R <pc> <condition>")?;
                    let side = side_ix(sd);
                    let pc = resolve_point(entry, if side == 0 { labels_l } else { labels_r })?;
                    contract_pre.push((side, pc, expr(condition, &BTreeMap::new())?));
                    return Ok(());
                }
                "contract" => {
                    // `contract L|R <pc> <LeanName> r:k ...`: a call of the proved callee at `pc`
                    // sets each `r` to `uf k (a0, a1, a2)` and keeps the other registers; the
                    // Lean `CallC` named goes into the side's `ccs`
                    let p: Vec<&str> = rest.split_whitespace().collect();
                    let (Some(sd), Some(x)) = (p.first(), p.get(1)) else {
                        return Err(format!("contract: {rest}"));
                    };
                    let side = side_ix(sd);
                    let pc = resolve_point(x, if side == 0 { labels_l } else { labels_r })?;
                    let Some(nm) = p.get(2).filter(|n| !n.contains(':')) else {
                        return Err(format!("contract without a Lean name: {rest}"));
                    };
                    contract_names.push((side, nm.to_string()));
                    let mut outs = Vec::new();
                    for o in &p[3..] {
                        let (r, k) = o.split_once(':').ok_or(format!("contract out: {o}"))?;
                        outs.push((
                            r.parse::<u8>().map_err(|e| e.to_string())?,
                            k.parse::<u64>().map_err(|e| e.to_string())?,
                        ));
                    }
                    contracts.push((side, pc, outs));
                    return Ok(());
                }
                "call" => {
                    // a callee whose calls are one step (Gen `summ`): `call L <pc>`, `call R <pc>`,
                    // or `call <pc>` for both sides
                    let p: Vec<&str> = rest.split_whitespace().collect();
                    match p.as_slice() {
                        ["L", x] => calls.push(resolve_point(x, labels_l)?),
                        ["R", x] => calls.push(resolve_point(x, labels_r)?),
                        [x] => {
                            calls.push(resolve_point(x, labels_l)?);
                            calls.push(resolve_point(x, labels_r)?);
                        }
                        _ => return Err("call [L|R] <pc>".into()),
                    }
                    calls.sort_unstable();
                    calls.dedup();
                    return Ok(());
                }
                "reorder" => {
                    let p: Vec<&str> = rest.split_whitespace().collect();
                    let usage = "reorder L <head> exit <pc> R <head> exit <pc>";
                    if p.len() != 8
                        || p[0] != "L"
                        || p[2] != "exit"
                        || p[4] != "R"
                        || p[6] != "exit"
                    {
                        return Err(usage.into());
                    }
                    save_names(&mut reorders, &mut sums, &names, in_reorder, in_sum);
                    names.clear();
                    in_reorder = true;
                    in_sum = false;
                    reorders.push(Reorder {
                        head: [
                            resolve_point(p[1], labels_l)?,
                            resolve_point(p[5], labels_r)?,
                        ],
                        exit: [
                            resolve_point(p[3], labels_l)?,
                            resolve_point(p[7], labels_r)?,
                        ],
                        fuel: 64,
                        ..Default::default()
                    });
                    return Ok(());
                }
                "sum" | "map" => {
                    let p: Vec<&str> = rest.split_whitespace().collect();
                    let usage = "sum|map L|R <head> exit <pc>";
                    if p.len() != 4 || !(p[0] == "L" || p[0] == "R") || p[2] != "exit" {
                        return Err(usage.into());
                    }
                    let side = side_ix(p[0]);
                    let labels = if side == 0 { labels_l } else { labels_r };
                    save_names(&mut reorders, &mut sums, &names, in_reorder, in_sum);
                    names.clear();
                    in_reorder = false;
                    in_sum = true;
                    sums.push(SumBlock {
                        side,
                        head: resolve_point(p[1], labels)?,
                        exit: resolve_point(p[3], labels)?,
                        fuel: 64,
                        map: head == "map",
                        ..Default::default()
                    });
                    return Ok(());
                }
                // (an indented `exit` line belongs to a block: a sum/map block's exit registers)
                "exit" if !raw.starts_with(char::is_whitespace) => {
                    // an exit address outside both regions (a tail call, a hot patch's
                    // fallback): two path ends there are compared like two returns
                    if w.len() != 2 {
                        return Err("exit <addr|label>".into());
                    }
                    let a = match resolve_point(w[1], labels_l) {
                        Ok(a) => a,
                        Err(e) => resolve_point(w[1], labels_r).map_err(|_| e)?,
                    };
                    if a % 2 != 0 {
                        return Err(format!("exit {a:#x}: not an instruction address"));
                    }
                    if !exits.contains(&a) {
                        exits.push(a);
                    }
                    return Ok(());
                }
                "cut" => {
                    let p: Vec<&str> = rest.split_whitespace().collect();
                    if p.len() != 4 || p[0] != "L" || p[2] != "R" {
                        return Err("cut L <pc|ret> R <pc>".into());
                    }
                    save_names(&mut reorders, &mut sums, &names, in_reorder, in_sum);
                    names.clear();
                    in_reorder = false;
                    in_sum = false;
                    let ret_l = p[1] == "ret";
                    cuts.push(Cut {
                        pc_l: if ret_l {
                            0
                        } else {
                            resolve_point(p[1], labels_l)?
                        },
                        ret_l,
                        pc_r: resolve_point(p[3], labels_r)?,
                        kl: 1,
                        kr: 1,
                        mem: cuts.len() as u64 + 1,
                        step_l: true,
                        step_r: true,
                        ..Default::default()
                    });
                    return Ok(());
                }
                _ => {}
            }
            if in_sum {
                let sb = sums.last_mut().ok_or("no sum block")?;
                let one = |names: &BTreeMap<String, u64>| -> Result<u64, String> {
                    let v = w.get(1).ok_or(format!("{head} VAR"))?;
                    names
                        .get(*v)
                        .copied()
                        .ok_or(format!("{v} is not a sum variable"))
                };
                match head {
                    "vars" => {
                        for v in &w[1..] {
                            if regidx(v).is_some() {
                                return Err(format!("{v} is a register name"));
                            }
                            let i = 32 + sb.vars.len() as u64;
                            names.insert(v.to_string(), i);
                            sb.vars.push(i);
                        }
                    }
                    "head" | "exit" => {
                        let i = usize::from(head == "exit");
                        if w.get(1) == Some(&"free") {
                            for r in &w[2..] {
                                sb.free[i].push(regidx(r).ok_or(format!("unknown register {r}"))?);
                            }
                        } else {
                            let (r, e) = rest.split_once('=').ok_or("REG = EXPR")?;
                            let r =
                                regidx(r.trim()).ok_or(format!("unknown register {}", r.trim()))?;
                            sb.regs[i].push((r, expr(e, &names)?));
                        }
                    }
                    "fact" => sb.facts.push(expr(rest, &names)?),
                    // registers the loop does not change: each a fixed variable, the same at
                    // the head and the exit
                    "keep" => {
                        for r in &w[1..] {
                            let r = regidx(r).ok_or(format!("unknown register {r}"))?;
                            let i = 32 + sb.vars.len() as u64;
                            names.insert(format!("keep.{r}"), i);
                            sb.vars.push(i);
                            sb.regs[0].push((r, T::Var(i)));
                            sb.regs[1].push((r, T::Var(i)));
                            sb.fixed.push(i);
                        }
                    }
                    "others" if rest == "free" => sb.others_free = true,
                    "counter" => sb.counter = Some(one(&names)?),
                    "acc" => sb.acc = Some(one(&names)?),
                    "result" => sb.result = Some(one(&names)?),
                    "fixed" => {
                        for v in &w[1..] {
                            sb.fixed
                                .push(*names.get(*v).ok_or(format!("{v} is not a sum variable"))?);
                        }
                    }
                    "term" => sb.term = Some(expr(rest, &names)?),
                    "bound" => sb.bound = Some(expr(rest, &names)?),
                    "w32" => sb.w32 = true,
                    "start" if sb.map => sb.start = Some(expr(rest, &names)?),
                    "base" if sb.map => sb.base = Some(expr(rest, &names)?),
                    "store" if sb.map => sb.store = Some(expr(rest, &names)?),
                    "fuel" => sb.fuel = num(w.get(1).ok_or("fuel N")?)? as u64,
                    _ => return Err(format!("unknown line `{head}` in a sum block")),
                }
                return Ok(());
            }
            if in_reorder {
                let ro = reorders.last_mut().ok_or("no reorder block")?;
                let side = |x: Option<&&str>| match x {
                    Some(&"L") => Ok(0usize),
                    Some(&"R") => Ok(1usize),
                    _ => Err(format!("{head} L|R …")),
                };
                match head {
                    "vars" => {
                        for v in &w[1..] {
                            if regidx(v).is_some() {
                                return Err(format!("{v} is a register name"));
                            }
                            // numbered from 32: the visit check copies the facts over
                            // variables below its bound (`lim`, 64)
                            let i = 32 + ro.vars.len() as u64;
                            if i >= 64 {
                                return Err("at most 32 reorder variables".into());
                            }
                            names.insert(v.to_string(), i);
                            ro.vars.push(i);
                        }
                    }
                    // a name for the entry variable of a register, shared by both sides (the
                    // register itself is then usually `free`)
                    "param" => {
                        let (Some(v), Some(r), None) = (w.get(1), w.get(2), w.get(3)) else {
                            return Err("param NAME REG".into());
                        };
                        if regidx(v).is_some() || names.contains_key(*v) {
                            return Err(format!("{v} is already a name"));
                        }
                        let r = regidx(r).ok_or(format!("unknown register {r}"))?;
                        names.insert(v.to_string(), r);
                    }
                    "block" => ro.block = true,
                    "bind" => {
                        let (r, e) = rest.split_once('=').ok_or("bind REG = EXPR")?;
                        let i = *names
                            .get(r.trim())
                            .filter(|i| **i < 32)
                            .or(regidx(r.trim()).as_ref())
                            .ok_or(format!("bind: unknown register {}", r.trim()))?;
                        ro.bind.push((i, expr(e, &names)?));
                    }
                    "keep" => {
                        let s = side(w.get(1))?;
                        let (a, v) = rest[1..].split_once('=').ok_or("keep L|R ADDR = VALUE")?;
                        ro.keep[s].push((expr(a.trim(), &names)?, expr(v.trim(), &names)?));
                    }
                    "wzone" => {
                        let s = side(w.get(1))?;
                        let (Some(lo), Some(hi)) = (w.get(2), w.get(3)) else {
                            return Err("wzone L|R BELOW ABOVE".into());
                        };
                        ro.wzone[s] = Some((num(lo)? as u64, num(hi)? as u64));
                    }
                    "exit" if w.get(1) == Some(&"vars") => {
                        for v in &w[2..] {
                            if regidx(v).is_some() || names.contains_key(*v) {
                                return Err(format!("{v} is already a name"));
                            }
                            let i = 64 + ro.exit_vars.len() as u64;
                            names.insert(v.to_string(), i);
                            ro.exit_vars.push(i);
                        }
                    }
                    "prelude" | "exit" => {
                        let s = side(w.get(1))?;
                        let usage = "prelude|exit L|R at PC | fuel N | free REGS | slot ADDR W = V | fact E | REG = E";
                        let body = rest[1..].trim_start();
                        let exit_pc = ro.exit[s];
                        let fuel = ro.fuel;
                        let sc = if head == "prelude" {
                            &mut ro.pre[s]
                        } else {
                            &mut ro.exitc[s]
                        };
                        let sc = sc.get_or_insert_with(|| SubCut {
                            pc: exit_pc,
                            fuel,
                            ..Default::default()
                        });
                        let kw = w.get(2).copied().ok_or(usage)?;
                        let arg = body[kw.len()..].trim();
                        match kw {
                            "at" if head == "prelude" => {
                                let labels = if s == 0 { labels_l } else { labels_r };
                                sc.pc = resolve_point(arg, labels)?;
                            }
                            "fuel" => sc.fuel = num(arg)? as u64,
                            "free" => {
                                for r in arg.split_whitespace() {
                                    sc.free
                                        .push(regidx(r).ok_or(format!("unknown register {r}"))?);
                                }
                            }
                            "fact" => sc.facts.push(expr(arg, &names)?),
                            "slot" => {
                                let (lhs, val) = arg.split_once('=').ok_or(usage)?;
                                let (addr, width) = lhs
                                    .trim_end()
                                    .rsplit_once(char::is_whitespace)
                                    .ok_or(usage)?;
                                let width: u64 = width.parse().map_err(|_| usage.to_string())?;
                                sc.slots.push((
                                    expr(addr.trim(), &names)?,
                                    width,
                                    expr(val.trim(), &names)?,
                                ));
                            }
                            _ => {
                                let (r, e) = body.split_once('=').ok_or(usage)?;
                                let r = regidx(r.trim())
                                    .ok_or(format!("unknown register {}", r.trim()))?;
                                sc.regs.push((r, expr(e, &names)?));
                            }
                        }
                    }
                    "fuel" => ro.fuel = num(w.get(1).ok_or("fuel N")?)? as u64,
                    "zone-hi" => ro.zone_hi = num(w.get(1).ok_or("zone-hi N")?)? as u64,
                    "out" => ro.out = Some(expr(rest, &names)?),
                    "len" => ro.len = Some(expr(rest, &names)?),
                    "L" | "R" if w.get(1) == Some(&"free") => {
                        for r in &w[2..] {
                            ro.free[side_ix(head)]
                                .push(regidx(r).ok_or(format!("unknown register {r}"))?);
                        }
                    }
                    "L" | "R" => {
                        let (r, e) = rest.split_once('=').ok_or("REG = EXPR")?;
                        let r = regidx(r.trim()).ok_or(format!("unknown register {}", r.trim()))?;
                        ro.regs[side_ix(head)].push((r, expr(e, &names)?));
                    }
                    "slot" => {
                        // slot L|R <address> <width> = <value>, as in a cut
                        let usage = "slot L|R <address> <width> = <value>";
                        let s = side(w.get(1))?;
                        let (lhs, val) = rest[1..].trim_start().split_once('=').ok_or(usage)?;
                        let (addr, width) = lhs
                            .trim_end()
                            .rsplit_once(char::is_whitespace)
                            .ok_or(usage)?;
                        let width: u64 = width.parse().map_err(|_| usage.to_string())?;
                        ro.slots[s].push((
                            expr(addr.trim(), &names)?,
                            width,
                            expr(val.trim(), &names)?,
                        ));
                    }
                    "fact" | "rank" | "count" | "cell" => {
                        let s = side(w.get(1))?;
                        let e = expr(rest[1..].trim(), &names)?;
                        match head {
                            "fact" => ro.facts[s].push(e),
                            "rank" => ro.rank[s] = Some(e),
                            "count" => ro.count[s] = Some(e),
                            _ => ro.cells[s].push(e),
                        }
                    }
                    "signed-word-range" => {
                        let s = side(w.get(1))?;
                        let terms = rest[1..]
                            .split(',')
                            .map(|t| expr(t.trim(), &names))
                            .collect::<Result<Vec<_>, _>>()?;
                        let range = terms.try_into().map_err(
                            |_| "signed-word-range L|R <base>, <count>, <lower>, <upper>",
                        )?;
                        ro.signed_word_ranges[s].push(range);
                    }
                    "declare" => {
                        let usage = "declare L|R <jump> counter <name> from <A0> at <k0> count <cnt> term <term> [w32]";
                        let s = side(w.get(1))?;
                        let idx: u64 = w
                            .get(2)
                            .ok_or(usage)?
                            .parse()
                            .map_err(|_| usage.to_string())?;
                        if w.get(3) != Some(&"counter") || w.len() < 5 {
                            return Err(usage.into());
                        }
                        let body = rest[1..].trim_start();
                        let (body, w32) = match body.strip_suffix(" w32") {
                            Some(b) => (b, true),
                            None => (body, false),
                        };
                        let parts = |a: &str, b: &str| -> Result<String, String> {
                            let x = body.split_once(a).ok_or(usage)?.1;
                            Ok(match b {
                                "" => x,
                                _ => x.split_once(b).ok_or(usage)?.0,
                            }
                            .trim()
                            .to_string())
                        };
                        let mut nm = names.clone();
                        nm.insert(w[4].to_string(), DECL_CV);
                        ro.decls[s].push(Decl {
                            idx,
                            a0: expr(&parts(" from ", " at ")?, &names)?,
                            k0: expr(&parts(" at ", " count ")?, &names)?,
                            cnt: expr(&parts(" count ", " term ")?, &names)?,
                            term: expr(&parts(" term ", "")?, &nm)?,
                            w32,
                        });
                    }
                    "buf" => {
                        let usage = "buf L|R index <name> base <b> count <n> word <h>";
                        let s = side(w.get(1))?;
                        if w.get(2) != Some(&"index") || w.len() < 4 {
                            return Err(usage.into());
                        }
                        let body = rest[1..].trim_start();
                        let parts = |a: &str, b: &str| -> Result<String, String> {
                            let x = body.split_once(a).ok_or(usage)?.1;
                            Ok(match b {
                                "" => x,
                                _ => x.split_once(b).ok_or(usage)?.0,
                            }
                            .trim()
                            .to_string())
                        };
                        let mut nm = names.clone();
                        nm.insert(w[3].to_string(), BUF_CV);
                        ro.bufs[s].push((
                            expr(&parts(" base ", " count ")?, &names)?,
                            expr(&parts(" count ", " word ")?, &names)?,
                            expr(&parts(" word ", "")?, &nm)?,
                        ));
                    }
                    "link" if w.get(1) == Some(&"if") => {
                        let usage = "link if L <c> == R <d> then R <a> == L <b>";
                        let body = rest.strip_prefix("if").ok_or(usage)?;
                        let (cond, concl) = body.split_once(" then ").ok_or(usage)?;
                        let mut nm = names.clone();
                        for d in 0..7 {
                            nm.insert(format!("sum{d}"), jump_res(d));
                        }
                        let two = |x: &str, l: &str, r: &str| -> Result<(T, T), String> {
                            let (a, bb) = x.split_once("==").ok_or(usage)?;
                            let a = a.trim().strip_prefix(l).ok_or(usage)?;
                            let bb = bb.trim().strip_prefix(r).ok_or(usage)?;
                            Ok((expr(a.trim(), &nm)?, expr(bb.trim(), &nm)?))
                        };
                        let (c, d) = two(cond, "L ", "R ")?;
                        let (a, bt) = two(concl, "R ", "L ")?;
                        ro.links.push(T::Ite(
                            b(T::Bnot(b(T::Br(
                                "beq".into(),
                                b(relabel(&c, false)),
                                b(relabel(&d, true)),
                            )))),
                            b(T::Blit(true)),
                            b(T::Br(
                                "beq".into(),
                                b(relabel(&a, true)),
                                b(relabel(&bt, false)),
                            )),
                        ));
                    }
                    "link" => {
                        let usage = "link sum L <i> == sum R <j>";
                        if w.len() != 8
                            || w[1] != "sum"
                            || w[2] != "L"
                            || w[4] != "=="
                            || w[5] != "sum"
                            || w[6] != "R"
                        {
                            return Err(usage.into());
                        }
                        let n = |x: &str| x.parse::<u64>().map_err(|_| usage.to_string());
                        ro.links.push(T::Br(
                            "beq".into(),
                            b(T::Var(2 * jump_res(n(w[3])?))),
                            b(T::Var(2 * jump_res(n(w[7])?) + 1)),
                        ));
                    }
                    _ => return Err(format!("unknown line `{head}` in a reorder block")),
                }
                return Ok(());
            }
            let cut = cuts.last_mut().ok_or(format!("`{head}` outside a cut"))?;
            match head {
                "k" => {
                    cut.kl = w[1].parse().map_err(|e| format!("{e}"))?;
                    cut.kr = w[2].parse().map_err(|e| format!("{e}"))?;
                }
                "vars" => {
                    for v in &w[1..] {
                        if regidx(v).is_some() {
                            return Err(format!("{v} is a register name"));
                        }
                        let i = match v.strip_prefix('v').and_then(|d| d.parse::<u64>().ok()) {
                            Some(i) if i >= 32 && v[1..].chars().all(|c| c.is_ascii_digit()) => i,
                            _ => {
                                nxt += 1;
                                nxt - 1
                            }
                        };
                        if i < 32 {
                            return Err("cut variables are at least 32".into());
                        }
                        names.insert(v.to_string(), i);
                        cut.vars.push(i);
                    }
                }
                "mem" => cut.mem = rest.parse().map_err(|e| format!("{e}"))?,
                "mem-r" => cut.mem_right = Some(rest.parse().map_err(|e| format!("{e}"))?),
                "keep-mem-l" if rest.is_empty() => cut.keep_mem_l = true,
                "keep-mem-r" if rest.is_empty() => cut.keep_mem_r = true,
                "L" | "R" if w.get(1) == Some(&"keep") => {}
                "L" | "R" if w.get(1) == Some(&"free") => {
                    for r in &w[2..] {
                        cut.free[side_ix(head)]
                            .push(regidx(r).ok_or(format!("unknown register {r}"))?);
                    }
                }
                "L" | "R" => {
                    let (r, e) = rest.split_once('=').ok_or("REG = EXPR")?;
                    let r = regidx(r.trim()).ok_or(format!("unknown register {}", r.trim()))?;
                    cut.regs[side_ix(head)].push((r, expr(e, &names)?));
                }
                "slot" => {
                    // slot L|R <address> <width> = <value>
                    let side = rest.chars().next().ok_or("slot L|R …")?;
                    if side != 'L' && side != 'R' {
                        return Err("slot L|R <address> <width> = <value>".into());
                    }
                    let body = rest[1..].trim_start();
                    let (lhs, val) = body
                        .split_once('=')
                        .ok_or("slot L|R <address> <width> = <value>")?;
                    let lhs = lhs.trim_end();
                    let (addr, width) = lhs
                        .rsplit_once(char::is_whitespace)
                        .ok_or("slot L|R <address> <width> = <value>")?;
                    let width: u64 = width
                        .parse()
                        .map_err(|_| "slot L|R <address> <width> = <value>".to_string())?;
                    cut.slots[side_ix(&side.to_string())].push((
                        expr(addr.trim(), &names)?,
                        width,
                        expr(val.trim(), &names)?,
                    ));
                }
                "fact" => cut.facts.push(expr(rest, &names)?),
                "uni" => {
                    let s = w.get(1).ok_or("uni L|R …")?;
                    cut.uni[side_ix(s)].push(expr(rest[1..].trim(), &names)?);
                }
                "flags" => {
                    for f in &w[1..] {
                        match *f {
                            "baseR" => cut.base_r = true,
                            "baseC" => cut.base_c = true,
                            "nostepL" => cut.step_l = false,
                            "nostepR" => cut.step_r = false,
                            "retL" => cut.ret_l = true,
                            _ => return Err(format!("unknown flag {f}")),
                        }
                    }
                }
                "carry" => {
                    let (v, e) = rest.split_once('=').ok_or("carry v = EXPR")?;
                    let v = v.trim();
                    let i = match names.get(v) {
                        Some(i) => *i,
                        None => v[1..].parse().map_err(|e| format!("{e}"))?,
                    };
                    cut.carry.push((i, expr(e, &names)?));
                }
                _ => return Err(format!("unknown line `{head}`")),
            }
            Ok(())
        })();
        if let Err(e) = res {
            return Err(format!("line {}: {e}: {}", ln + 1, raw.trim()));
        }
    }
    for cut in &mut cuts {
        // registers not mentioned keep their entry values (proved on arrival), unless `free`
        for s in 0..2 {
            let have: Vec<u64> = cut.regs[s].iter().map(|x| x.0).collect();
            for r in 1..32 {
                if !have.contains(&r) && !cut.free[s].contains(&r) {
                    cut.regs[s].push((r, T::Var(r)));
                }
            }
        }
        // the entry facts hold at every cut (they speak of the entry values only)
        let mut fs = pre.clone();
        fs.extend(cut.facts.iter().filter(|f| !pre.contains(f)).cloned());
        cut.facts = fs;
    }
    let lst = |xs: Vec<String>| format!("[{}]", xs.join(", "));
    let bl = |v: bool| if v { "true" } else { "false" };
    let cut_lean = |c: &Cut| {
        let regs = |s: usize| {
            lst(c.regs[s]
                .iter()
                .map(|(r, e)| format!("(({r} : Reg), ({} : Tm))", lean(e)))
                .collect())
        };
        let slots = |s: usize| {
            lst(c.slots[s]
                .iter()
                .map(|(a, w, v)| format!("(({} : Tm), {w}, ({} : Tm))", lean(a), lean(v)))
                .collect())
        };
        format!(
            "{{ pcL := 0x{:x}#64, pcR := 0x{:x}#64, kL := {}, kR := {}, vars := {}, mem := {}, {}{}{}regsL := {}, regsR := {}, \
             facts := {}, slotsL := {}, slotsR := {}, baseR := {}, baseC := {}, retL := {}, stepL := {}, stepR := {}, \
             carry := {}, uniL := {}, uniR := {} }}",
            c.pc_l,
            c.pc_r,
            c.kl,
            c.kr,
            lst(c.vars.iter().map(|v| v.to_string()).collect()),
            c.mem,
            c.mem_right
                .map(|id| format!("memRight := (.some {id}), "))
                .unwrap_or_default(),
            if c.keep_mem_l {
                "keepMemL := true, "
            } else {
                ""
            },
            if c.keep_mem_r {
                "keepMemR := true, "
            } else {
                ""
            },
            regs(0),
            regs(1),
            lst(c
                .facts
                .iter()
                .map(|t| format!("({} : Tm)", lean(t)))
                .collect()),
            slots(0),
            slots(1),
            bl(c.base_r),
            bl(c.base_c),
            bl(c.ret_l),
            bl(c.step_l),
            bl(c.step_r),
            lst(c
                .carry
                .iter()
                .map(|(v, e)| format!("({v}, {})", lean(e)))
                .collect()),
            lst(c.uni[0].iter().map(lean).collect()),
            lst(c.uni[1].iter().map(lean).collect()),
        )
    };
    let outs = c_outs.unwrap_or(vec![10]);
    let zone = c_zone.unwrap_or(0);
    let entry = if entry_mem_r == 0 {
        String::new()
    } else {
        format!("entryMemR := {entry_mem_r}, ")
    };
    let entry = if entry_zone == 0 {
        entry
    } else {
        format!("{entry}entryZone := {entry_zone}, ")
    };
    let entry = if lemmas.is_empty() {
        entry
    } else {
        let hs: Vec<String> = lemmas
            .iter()
            .map(|(n, ts)| {
                format!(
                    "{{ lem := .{n}, args := {} }}",
                    lst(ts.iter().map(|t| format!("({} : Tm)", lean(t))).collect())
                )
            })
            .collect();
        format!("{entry}lemmas := {}, ", lst(hs))
    };
    let entry = if calls.is_empty() {
        entry
    } else {
        format!(
            "{entry}calls := {}, ",
            lst(calls.iter().map(|a| a.to_string()).collect())
        )
    };
    let entry = if exits.is_empty() {
        entry
    } else {
        let es: Vec<String> = exits.iter().map(|a| format!("0x{a:x}#64")).collect();
        format!("{entry}exits := {}, ", lst(es))
    };
    let tms = |ts: &[T]| lst(ts.iter().map(|t| format!("({} : Tm)", lean(t))).collect());
    let mut ros = Vec::new();
    // a one-sided cut at `pc` (its variables: those it mentions)
    let sub_cut = |pc: u64, regs: &[(u64, T)], slots: &[(T, u64, T)], facts: &[T]| -> String {
        let mut used = Vec::new();
        for (_, e) in regs {
            cut_vars(e, &mut used);
        }
        for (a, _, v) in slots {
            cut_vars(a, &mut used);
            cut_vars(v, &mut used);
        }
        for f in facts {
            cut_vars(f, &mut used);
        }
        used.sort();
        let regs = lst(regs
            .iter()
            .map(|(r, e)| format!("(({r} : Reg), ({} : Tm))", lean(e)))
            .collect());
        let slots = if slots.is_empty() {
            String::new()
        } else {
            let sl = lst(slots
                .iter()
                .map(|(a, w, v)| format!("(({} : Tm), {w}, ({} : Tm))", lean(a), lean(v)))
                .collect());
            format!("slotsL := {sl}, slotsR := {sl}, ")
        };
        format!(
            "{{ pcL := 0x{pc:x}#64, pcR := 0x{pc:x}#64, vars := {}, regsL := {regs}, regsR := {regs}, {slots}facts := {} }}",
            lst(used.iter().map(|v| v.to_string()).collect()),
            tms(facts)
        )
    };
    for ro in &reorders {
        let mut pres: [Option<String>; 2] = [None, None];
        let mut side = |s: usize| -> Result<String, String> {
            let mut regs = ro.regs[s].clone();
            for r in 1..32 {
                if !regs.iter().any(|x| x.0 == r) && !ro.free[s].contains(&r) {
                    regs.push((r, T::Var(r)));
                }
            }
            // this side's cut variables: the declared ones its registers, slots and facts mention
            let mut used = Vec::new();
            for (_, e) in &regs {
                cut_vars(e, &mut used);
            }
            for (a, _, v) in &ro.slots[s] {
                cut_vars(a, &mut used);
                cut_vars(v, &mut used);
            }
            for f in &ro.facts[s] {
                cut_vars(f, &mut used);
            }
            let side_vars: Vec<u64> = ro
                .vars
                .iter()
                .copied()
                .filter(|v| used.contains(v))
                .collect();
            let regs = lst(regs
                .iter()
                .map(|(r, e)| format!("(({r} : Reg), ({} : Tm))", lean(e)))
                .collect());
            let mut fs = pre.clone();
            fs.extend(ro.facts[s].iter().filter(|f| !pre.contains(f)).cloned());
            let need = |x: &Option<T>, what: &str| {
                x.as_ref()
                    .ok_or(format!("reorder: no {what} {}", ["L", "R"][s]))
                    .and_then(|t| aexp(t, true))
            };
            let slots = lst(ro.slots[s]
                .iter()
                .map(|(a, w, v)| format!("(({} : Tm), {w}, ({} : Tm))", lean(a), lean(v)))
                .collect());
            let slots = if ro.slots[s].is_empty() {
                String::new()
            } else {
                format!("slotsL := {slots}, slotsR := {slots}, ")
            };
            if ro.cells[s].is_empty() {
                return Err(format!("reorder: no cell {}", ["L", "R"][s]));
            }
            // this side's `sum` blocks: the inner loops its units pass by their summaries
            let js: Vec<String> = sums
                .iter()
                .filter(|sb| sb.side == s && !sb.map)
                .map(|sb| sum_lean(sb, &pre))
                .collect::<Result<_, _>>()?;
            // and its `map` blocks: the buffer-filling loops they pass the same way
            let ms: Vec<String> = sums
                .iter()
                .filter(|sb| sb.side == s && sb.map)
                .map(|sb| sum_lean(sb, &pre))
                .collect::<Result<_, _>>()?;
            let mut jumps = String::new();
            if !js.is_empty() {
                jumps += &format!(", jumps := {}", lst(js.clone()));
            }
            if !ms.is_empty() {
                jumps += &format!(", maps := {}", lst(ms.clone()));
            }
            if !js.is_empty() || !ms.is_empty() {
                jumps += &format!(", jdepth := {}", js.len() + ms.len());
            }
            if !calls.is_empty() {
                jumps += &format!(
                    ", calls := {}",
                    lst(calls.iter().map(|a| a.to_string()).collect())
                );
            }
            let ccs: Vec<String> = contract_names
                .iter()
                .filter(|c| c.0 == s)
                .map(|c| c.1.clone())
                .collect();
            if !ccs.is_empty() {
                jumps += &format!(", ccs := {}", lst(ccs));
            }
            if !ro.bufs[s].is_empty() {
                let bs: Vec<String> = ro.bufs[s]
                    .iter()
                    .map(|(b, n, h)| {
                        format!(
                            "{{ base := ({} : Tm), N := ({} : Tm), cv := {BUF_CV}, h := ({} : Tm) }}",
                            lean(b),
                            lean(n),
                            lean(h)
                        )
                    })
                    .collect();
                jumps += &format!(", bufs := {}", lst(bs));
            }
            let zh = if ro.zone_hi == 0 {
                String::new()
            } else {
                format!("zoneHi := {}, ", ro.zone_hi)
            };
            let wz = match ro.wzone[s] {
                Some((lo, hi)) => format!(", wzone := some ({lo}, {hi})"),
                None => String::new(),
            };
            jumps += &wz;
            if let Some(p) = &ro.pre[s] {
                // the prelude: rank 0 of 1, no cells; registers as at the head (unlisted: kept)
                let mut regs = p.regs.clone();
                for r in 1..32 {
                    if !regs.iter().any(|x| x.0 == r) && !p.free.contains(&r) {
                        regs.push((r, T::Var(r)));
                    }
                }
                let mut fs = pre.clone();
                fs.extend(p.facts.iter().filter(|f| !pre.contains(f)).cloned());
                pres[s] = Some(format!(
                    "{{ C := {}, exit := 0x{:x}#64, rank := (.lit 0x0#64), N := (.lit 0x1#64), cells := [], zone := {zone}, {zh}fuel := {}{jumps} }}",
                    sub_cut(p.pc, &regs, &p.slots, &fs),
                    ro.head[s],
                    p.fuel
                ));
            }
            if let Some(e) = &ro.exitc[s] {
                let regs: Vec<(u64, T)> = e
                    .regs
                    .iter()
                    .filter(|x| !e.free.contains(&x.0))
                    .cloned()
                    .collect();
                jumps += &format!(
                    ", exitC := some {}",
                    sub_cut(ro.exit[s], &regs, &e.slots, &e.facts)
                );
            }
            Ok(format!(
                "{{ C := {{ pcL := 0x{h:x}#64, pcR := 0x{h:x}#64, vars := {}, regsL := {regs}, regsR := {regs}, \
                 {slots}facts := {} }}, exit := 0x{:x}#64, rank := {}, N := {}, cells := {}, zone := {zone}, {zh}fuel := {}{jumps} }}",
                lst(side_vars.iter().map(|v| v.to_string()).collect()),
                tms(&fs),
                ro.exit[s],
                need(&ro.rank[s], "rank")?,
                need(&ro.count[s], "count")?,
                lst(ro.cells[s]
                    .iter()
                    .map(|t| aexp(t, false))
                    .collect::<Result<_, _>>()?),
                ro.fuel,
                h = ro.head[s],
            ))
        };
        let out = ro.out.as_ref().ok_or("reorder: no out")?;
        let len = ro.len.as_ref().ok_or("reorder: no len")?;
        let lems = if lemmas.is_empty() {
            String::new()
        } else {
            let hs: Vec<String> = lemmas
                .iter()
                .map(|(n, ts)| {
                    format!(
                        "{{ lem := .{n}, args := {} }}",
                        lst(ts.iter().map(|t| format!("({} : Tm)", lean(t))).collect())
                    )
                })
                .collect();
            format!(", lemmas := {}", lst(hs))
        };
        let mut lems = lems;
        for (s, f) in [(0, "declL"), (1, "declR")] {
            if !ro.decls[s].is_empty() {
                let ds: Vec<String> = ro.decls[s]
                    .iter()
                    .map(|d| {
                        format!(
                            "{{ idx := {}, A0 := ({} : Tm), k0 := ({} : Tm), cnt := ({} : Tm), cv := {DECL_CV}, term := ({} : Tm){} }}",
                            d.idx,
                            lean(&d.a0),
                            lean(&d.k0),
                            lean(&d.cnt),
                            lean(&d.term),
                            if d.w32 { ", w32 := true" } else { "" }
                        )
                    })
                    .collect();
                lems += &format!(", {f} := {}", lst(ds));
            }
        }
        if !ro.links.is_empty() {
            // the two results in the joint valuation (Lean `labL`, `labR`: 2v, 2v + 1)
            let ls: Vec<String> = ro
                .links
                .iter()
                .map(|t| format!("({} : Tm)", lean(t)))
                .collect();
            lems += &format!(", links := {}", lst(ls));
        }
        let (sl, sr) = (side(0)?, side(1)?);
        let rc = format!(
            "{{ left := {sl}, right := {sr}, out := ({} : Tm), len := ({} : Tm){lems} }}",
            lean(out),
            lean(len)
        );
        if !ro.block {
            ros.push(rc);
            continue;
        }
        if ro.exitc.iter().any(Option::is_none) {
            return Err("reorder block: `exit L|R …` on both sides".into());
        }
        let mut blk = format!("{{ R := {rc}");
        for (s, f) in [(0, "preL"), (1, "preR")] {
            if let Some(p) = &pres[s] {
                blk += &format!(", {f} := some {p}");
            }
        }
        if !ro.bind.is_empty() {
            blk += &format!(
                ", bind := {}",
                lst(ro
                    .bind
                    .iter()
                    .map(|(i, t)| format!("(({i} : Nat), ({} : Tm))", lean(t)))
                    .collect())
            );
        }
        for (s, f) in [(0, "keepL"), (1, "keepR")] {
            if !ro.keep[s].is_empty() {
                blk += &format!(
                    ", {f} := {}",
                    lst(ro.keep[s]
                        .iter()
                        .map(|(a, v)| format!("(({} : Tm), ({} : Tm))", lean(a), lean(v)))
                        .collect())
                );
            }
        }
        ros.push(blk + " }");
    }
    save_names(&mut reorders, &mut sums, &names, in_reorder, in_sum);
    let sums_l = sums
        .iter()
        .map(|sb| Ok((sb.side, sum_lean(sb, &pre)?)))
        .collect::<Result<Vec<_>, String>>()?;
    Ok(CertText {
        cert: format!(
            "{{ outs := {}, zone := {zone}, {entry}pre := {}, cuts := {} }}",
            lst(outs.iter().map(|o| o.to_string()).collect()),
            tms(&pre),
            lst(cuts.iter().map(cut_lean).collect())
        ),
        reorders: ros,
        sums: sums_l,
        raw: Raw {
            reorders,
            sums,
            calls,
            contracts,
            contract_pre,
        },
    })
}

/// A rejection reason with its Lean terms written as text.
pub fn explain_text(line: &str) -> String {
    let none = BTreeMap::new();
    let c: Vec<char> = line.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < c.len() {
        let j = (i..c.len().saturating_sub(1)).find(|&j| c[j] == '(' && c[j + 1] == '.');
        let Some(j) = j else {
            out.extend(&c[i..]);
            break;
        };
        out.extend(&c[i..j]);
        let mut d = 0i32;
        let mut k = j;
        while k < c.len() {
            d += match c[k] {
                '(' => 1,
                ')' => -1,
                _ => 0,
            };
            if d == 0 {
                break;
            }
            k += 1;
        }
        let end = (k + 1).min(c.len());
        let piece: String = c[j..end].iter().collect();
        match LeanParser::new(&piece).value().and_then(|v| tm_of_lean(&v)) {
            Ok(t) => out.push_str(&text(&t, &none, 0)),
            Err(_) => out.push_str(&piece), // a truncated term: leave it as it is
        }
        i = k + 1;
    }
    out
}

/// `nocompiler-rel cert to-text|to-lean FILE [--labels L.json R.json]`
#[derive(Clone, clap::ValueEnum)]
enum CertMode {
    ToText,
    ToLean,
    Explain,
    /// explore one side of a `reorder` block (`--elf`, `--side`, `--block`): its paths, with
    /// the branches decided by SMT and the pc a looping path revisits
    Explore,
    /// read Lean's `rowQueries` output (FILE) and print a `RowCert` per row: cutting-plane
    /// certificates found by Fourier–Motzkin, for Lean's `certRowsOk` to check
    Refute,
}

#[derive(clap::Args)]
pub struct CertArgs {
    mode: CertMode,
    file: String,
    #[arg(long)]
    labels_left: Option<String>,
    #[arg(long)]
    labels_right: Option<String>,
    /// `explore`: the ELF holding the side's code
    #[arg(long)]
    elf: Option<String>,
    /// `explore`: L or R
    #[arg(long, default_value = "L")]
    side: String,
    /// `explore`: which reorder block (0-based)
    #[arg(long, default_value_t = 0)]
    block: usize,
    /// `explore`: the instruction budget over all paths
    #[arg(long, default_value_t = 20000)]
    budget: usize,
    /// `explore`: emit candidate Lean terms for Spec.valOk, including loop exits
    #[arg(long, conflicts_with = "exit_cert")]
    emit_values: bool,
    /// `explore`: emit a Lean replay file fragment with the spec, exits, facts, and values
    #[arg(long, conflicts_with_all = ["emit_values", "exit_cert"])]
    emit_replay: bool,
    /// `explore`: check the ends at this certificate's (first reorder block's) head instead
    #[arg(long)]
    exit_cert: Option<String>,
    #[arg(long)]
    exit_labels_right: Option<String>,
    /// `explore`: the side of `--exit-cert` whose head is the exit (default: `--side`)
    #[arg(long)]
    exit_side: Option<String>,
}

impl CertArgs {
    pub fn run(self) -> std::process::ExitCode {
        use std::process::ExitCode;

        let read_labels = |path: Option<&str>| -> Result<Option<Labels>, String> {
            path.map(|p| {
                let bytes = std::fs::read(p).map_err(|e| format!("{p}: {e}"))?;
                serde_json::from_slice(&bytes).map_err(|e| format!("{p}: {e}"))
            })
            .transpose()
        };
        let result = || {
            let src =
                std::fs::read_to_string(&self.file).map_err(|e| format!("{}: {e}", self.file))?;
            let left = read_labels(self.labels_left.as_deref())?;
            let right = read_labels(self.labels_right.as_deref())?;
            match self.mode {
                CertMode::ToText => cert_to_text(&src, left.as_ref(), right.as_ref()),
                // the certificate, then each `reorder` block's `ReorderCert` on its own line
                CertMode::ToLean => {
                    text_to_cert_full(&src, None, None, left.as_ref(), right.as_ref()).map(
                        |(c, ros)| {
                            std::iter::once(c).chain(ros).collect::<Vec<_>>().join("\n") + "\n"
                        },
                    )
                }
                CertMode::Explain => {
                    Ok(src.lines().map(explain_text).collect::<Vec<_>>().join("\n") + "\n")
                }
                CertMode::Refute => {
                    let (lean, failed) = crate::cutplane::certify(&src)?;
                    if !failed.is_empty() {
                        eprintln!("refute: no certificate for rows {failed:?}");
                    }
                    Ok(lean + "\n")
                }
                CertMode::Explore => {
                    let ct = text_to_cert_all(&src, None, None, left.as_ref(), right.as_ref())?;
                    let elf = self.elf.as_deref().ok_or("explore: --elf FILE")?;
                    let bytes = std::fs::read(elf).map_err(|e| format!("{elf}: {e}"))?;
                    let t = nocompiler_rv::Text::of_elf_words(&bytes)
                        .map_err(|e| format!("{elf}: {e}"))?;
                    let image = nocompiler_rv::elf::Elf::parse(&bytes)
                        .map_err(|e| format!("{elf}: {e}"))?;
                    let fetch = |pc: u64| {
                        if pc % 4 != 0 {
                            return None;
                        }
                        let word = pc
                            .checked_sub(t.text_addr)
                            .and_then(|offset| usize::try_from(offset / 4).ok())
                            .and_then(|i| t.text.get(i).copied())
                            .or_else(|| {
                                // Hot-patch code can occupy an executable load outside .text.
                                let bytes = image.executable_load_bytes(pc, 4)?;
                                Some(u32::from_le_bytes(bytes.try_into().ok()?))
                            })?;
                        nocompiler_rv::isa::decode(word)
                    };
                    let side = usize::from(self.side == "R");
                    let exit_cut = match &self.exit_cert {
                        Some(f) => {
                            let src2 =
                                std::fs::read_to_string(f).map_err(|e| format!("{f}: {e}"))?;
                            let r2 = read_labels(self.exit_labels_right.as_deref())?;
                            let c2 =
                                text_to_cert_all(&src2, None, None, left.as_ref(), r2.as_ref())?;
                            let es = match self.exit_side.as_deref() {
                                Some(x) => usize::from(x == "R"),
                                None => side,
                            };
                            Some(crate::reorder_explore::head_as_exit(&c2.raw, 0, es)?)
                        }
                        None => None,
                    };
                    use crate::reorder_explore::Output;
                    let mode = if self.emit_replay {
                        Output::Replay
                    } else if self.emit_values {
                        Output::Values
                    } else {
                        Output::Diagnostics
                    };
                    let output = crate::reorder_explore::explore(
                        &ct.raw,
                        self.block,
                        side,
                        &fetch,
                        self.budget,
                        exit_cut,
                        mode,
                    )?;
                    if self.emit_replay {
                        let spec = ct.reorders.get(self.block).ok_or("no such reorder block")?;
                        let kind = if ct.raw.reorders[self.block].block {
                            "Block"
                        } else {
                            "ReorderCert"
                        };
                        let field = if side == 0 { "left" } else { "right" };
                        let cert = if kind == "Block" {
                            "replayCert.R"
                        } else {
                            "replayCert"
                        };
                        Ok(format!(
                            "def replayCert : {kind} := {spec}\ndef replaySpec : Reorder.Spec := {{ {cert}.{field} with search := false }}\n{output}"
                        ))
                    } else {
                        Ok(output)
                    }
                }
            }
        };
        match result() {
            Ok(text) => {
                print!("{text}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("{e}");
                ExitCode::from(3)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn expressions_round_trip() {
        let names = BTreeMap::new();
        for s in [
            "a0 + 8 * a1 - 8 * v200",
            "v200 <=u a1",
            "8 * a1 == 0 || a0 <=u a0 + 8 * a1 - 1",
            "a0 & 7 == 0",
            "a1 <u 2**62",
        ] {
            let t = parse_expr(s, &names).unwrap();
            let back = text(&tidy(t.clone()), &BTreeMap::new(), 0);
            assert_eq!(parse_expr(&back, &names).unwrap(), t, "{s} -> {back}");
        }
        assert_eq!(parse_expr("-1", &names).unwrap(), T::Lit(u64::MAX));
        assert_eq!(parse_expr("2**64", &names).unwrap(), T::Lit(0));
        assert!(parse_expr("a0 $ a1", &names).is_err());
        assert!(parse_expr("foo + 1", &names).is_err());
    }

    #[test]
    fn sep_is_an_entry_fact() {
        let names = BTreeMap::new();
        let with = text_to_cert("sep a0, 8*a2, a1, 64\n", None, None, None, None).unwrap();
        let by_hand = text_to_cert(
            "pre a0 <=u a0 + 8*a2\npre a1 <=u a1 + 64\npre a0 + 8*a2 <=u a1 || a1 + 64 <=u a0\n",
            None,
            None,
            None,
            None,
        )
        .unwrap();
        assert_eq!(with, by_hand);
        // with a cut: the fact is the cut's too (proved on arrival, assumed after)
        let cut = text_to_cert(
            "sep a0, 8, a1, 8\ncut L 0x1000 R 0x2000\n",
            None,
            None,
            None,
            None,
        )
        .unwrap();
        for f in sep_facts("a0, 8, a1, 8").unwrap() {
            let fact = lean(&parse_expr(&f, &names).unwrap());
            assert_eq!(cut.matches(&fact).count(), 2, "{cut}");
        }
        for bad in [
            "sep a0, 8, a1",
            "sep a0, 8, a1, 8, 9",
            "sep a0, , a1, 8",
            "sep a0 8 a1 8",
        ] {
            assert!(text_to_cert(bad, None, None, None, None).is_err(), "{bad}");
        }
        // commas inside calls are not separators
        assert!(text_to_cert("sep max(a0, a1), 8, a2, 8\n", None, None, None, None).is_ok());
    }

    #[test]
    fn use_is_a_lemma_hint() {
        // a row-major index bound, written in a cut with its variable names
        let src =
            "cut L 0x1000 R 0x2000\n  vars p oc\n  use rowMajor p, a2, oc, a3, 2**16, 2**16\n";
        let c = text_to_cert(src, None, None, None, None).unwrap();
        assert!(
            c.contains("lemmas := [{ lem := .rowMajor, args := ["),
            "{c}"
        );
        // printed back as a `use` line, and the same certificate again
        let back = cert_to_text(&c, None, None).unwrap();
        assert!(back.contains("use rowMajor "), "{back}");
        assert_eq!(text_to_cert(&back, None, None, None, None).unwrap(), c);
        assert!(text_to_cert("use mulBound a0, a1, 256, 256\n", None, None, None, None).is_ok());
        assert!(text_to_cert("use mulLe a0, a1, a2, a3, 8, 8\n", None, None, None, None).is_ok());
        for bad in [
            // unknown lemma, wrong number of terms
            "use rowMajr a0, a1, a2, a3, 8, 8",
            "use rowMajor a0, a1, a2, a3, 8",
            "use mulBound a0, a1, 256",
            // bounds not constants, or their product overflows
            "use rowMajor a0, a1, a2, a3, a4, 8",
            "use mulBound a0, a1, 2**32, 2**32",
            "use rowMajor",
        ] {
            assert!(text_to_cert(bad, None, None, None, None).is_err(), "{bad}");
        }
    }

    #[test]
    fn separate_cut_memory_round_trips() {
        let input = "entry-mem-r 7\ncut L 0x1000 R 0x2000\n  mem 4\n  mem-r 5\n  keep-mem-l\n  keep-mem-r\n";
        let encoded = text_to_cert(input, None, None, None, None).unwrap();
        assert!(encoded.contains("entryMemR := 7"));
        assert!(encoded.contains("memRight := (.some 5)"));
        let decoded = cert_to_text(&encoded, None, None).unwrap();
        assert!(decoded.contains("  mem 4\n  mem-r 5\n  keep-mem-l\n  keep-mem-r\n"));
        assert_eq!(
            text_to_cert(&decoded, None, None, None, None).unwrap(),
            encoded
        );
    }

    #[test]
    fn exit_addresses_round_trip() {
        let encoded = text_to_cert("exit 0x11120\nexit 0x2000\n", None, None, None, None).unwrap();
        assert!(
            encoded.contains("exits := [0x11120#64, 0x2000#64]"),
            "{encoded}"
        );
        let decoded = cert_to_text(&encoded, None, None).unwrap();
        assert!(decoded.contains("exit 0x11120\nexit 0x2000\n"), "{decoded}");
        assert_eq!(
            text_to_cert(&decoded, None, None, None, None).unwrap(),
            encoded
        );
        // an odd address, a missing or extra operand, an unknown label
        for bad in [
            "exit 0x11121\n",
            "exit\n",
            "exit 0x10 0x20\n",
            "exit nowhere\n",
        ] {
            assert!(text_to_cert(bad, None, None, None, None).is_err(), "{bad}");
        }
    }

    #[test]
    fn literals() {
        assert_eq!(lit_text(5), "5");
        assert_eq!(lit_text(1 << 20), "2**20");
        assert_eq!(lit_text(0x12345), "0x12345");
        assert_eq!(lit_text(u64::MAX), "-1");
    }

    #[test]
    fn lean_terms() {
        let v = LeanParser::new("(.rop NoCompiler.ROp.add (.var 10) (.lit 0x8#64))")
            .value()
            .unwrap();
        assert_eq!(
            text(&tm_of_lean(&v).unwrap(), &BTreeMap::new(), 0),
            "a0 + 8"
        );
        assert_eq!(
            explain_text("bad (.br .bltu (.var 11) (.lit 0x4#64)) here"),
            "bad a1 <u 4 here"
        );
    }

    /// The `reorder` block of `RelTests/Reorder.lean` (forward vs backward `out[i] = in[i] + 1`):
    /// the Lean test checks this literal (`RC`), so the two stay in sync.
    pub(crate) const REORDER_SRC: &str = "\
pre a0 + a2 <=u a1
pre a1 <u 0x1000000000000000
pre a0 <u 0x1000000000000000
pre a2 <u 0x100000000
reorder L 0x1004 exit 0x1020 R 0x2004 exit 0x2020
  vars c
  L t0 = c
  L free t1 t2
  R t0 = c
  R free t1 t2
  fact L c <u a2
  fact R 1 <=u c
  fact R c <=u a2
  rank L t0
  rank R a2 - t0
  count L a2
  count R a2
  cell L a0 + t0
  cell R a0 + t0 - 1
  out a0
  len a2
";

    #[test]
    fn reorder_block() {
        let (_, ros) = text_to_cert_full(REORDER_SRC, None, None, None, None).unwrap();
        assert_eq!(ros.len(), 1);
        println!("{}", ros[0]);
        assert_eq!(ros[0], REORDER_LEAN);
    }

    /// `REORDER_SRC` as a block of the general checker (`RelTests/ReorderBlock.lean`, `BT`):
    /// `block`, a bound variable and the registers the code after the nests reads.
    fn reorder_gen_src() -> String {
        let mut t = REORDER_SRC.to_string() + "  block\n  bind a0 = a0\n";
        for s in ["L", "R"] {
            for r in [
                "ra", "sp", "s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9",
            ] {
                t += &format!("  exit {s} {r} = {r}\n");
            }
            t += &format!("  exit {s} s10 = s10\n  exit {s} s11 = s11\n");
        }
        t
    }

    #[test]
    fn reorder_gen_block() {
        let (_, ros) = text_to_cert_full(&reorder_gen_src(), None, None, None, None).unwrap();
        assert_eq!(ros.len(), 1);
        assert_eq!(ros[0], REORDER_GEN_LEAN);
    }

    /// Preludes, kept words, write zones and exit variables, as Lean fields.
    #[test]
    fn reorder_block_parts() {
        let src = REORDER_SRC.to_string()
            + "  block\n  bind sp = sp - 32\n  keep L sp + 24 = s0\n  wzone R 16 0\n\
               \x20 prelude L at 0x1000\n  prelude L free t0\n  prelude L fact a2 <u 9\n\
               \x20 exit vars e\n  exit L t0 = e\n  exit L fact e == a2\n  exit R sp = sp\n";
        let (_, ros) = text_to_cert_full(&src, None, None, None, None).unwrap();
        let b = &ros[0];
        for part in [
            "bind := [((2 : Nat), ((.rop .sub (.var 2) (.lit 0x20#64)) : Tm))]",
            "keepL := [(((.rop .add (.var 2) (.lit 0x18#64)) : Tm), ((.var 8) : Tm))]",
            "wzone := some (16, 0)",
            "preL := some { C := { pcL := 0x1000#64",
            "rank := (.lit 0x0#64), N := (.lit 0x1#64), cells := []",
            "exitC := some { pcL := 0x1020#64, pcR := 0x1020#64, vars := [64], regsL := [((5 : Reg), ((.var 64) : Tm))]",
        ] {
            assert!(b.contains(part), "{part} not in {b}");
        }
        assert!(!b.contains("preR"));
        // `block` needs both exits
        let bad = REORDER_SRC.to_string() + "  block\n  exit L sp = sp\n";
        assert!(text_to_cert_full(&bad, None, None, None, None).is_err());
    }

    /// The slot and cut-variable block of `RelTests/Reorder.lean` (`RC2`): `out` kept at
    /// `sp - 8` on the left, the right rank `N - c` over the cut variable `c`.
    pub(crate) const REORDER2_SRC: &str = "\
pre a0 + a2 <=u a1
pre a1 <u 0x1000000000000000
pre a0 <u 0x1000000000000000
pre a2 <u 0x100000000
pre a0 + a2 <=u sp - 8
pre a1 + a2 + 8 <=u sp - 8
pre 8 <=u sp
pre sp <u 0x4000000000000000
zone 8
reorder L 0x5008 exit 0x5028 R 0x2004 exit 0x2020
  vars c
  L t0 = c
  L free t1 t2 t3
  slot L sp - 8 8 = a0
  R t0 = c
  R free t1 t2
  fact L c <u a2
  fact R 1 <=u c
  fact R c <=u a2
  rank L t0
  rank R a2 - c
  count L a2
  count R a2
  cell L ld(M0, sp - 8) + t0
  cell R a0 + t0 - 1
  out a0
  len a2
";

    #[test]
    fn reorder_slot_cvar() {
        let (_, ros) = text_to_cert_full(REORDER2_SRC, None, None, None, None).unwrap();
        println!("{}", ros[0]);
        assert!(
            ros[0].contains("(.slot 2 0xfffffffffffffff8#64)"),
            "{}",
            ros[0]
        );
        assert!(ros[0].contains("(.cvar 32)"), "{}", ros[0]);
        assert_eq!(ros[0], REORDER2_LEAN);
    }

    #[test]
    fn reorder_rejects() {
        for bad in [
            // a cell that is not affine in the registers
            "reorder L 0x1004 exit 0x1020 R 0x2004 exit 0x2020\n  rank L t0\n  rank R t0\n  count L a2\n  count R a2\n  cell L a0 & t0\n  cell R a0\n  out a0\n  len a2\n",
            // no cells on one side
            "reorder L 0x1004 exit 0x1020 R 0x2004 exit 0x2020\n  rank L t0\n  rank R t0\n  count L a2\n  count R a2\n  cell L a0\n  out a0\n  len a2\n",
            // a cut variable in a cell
            "reorder L 0x1004 exit 0x1020 R 0x2004 exit 0x2020\n  vars c\n  rank L c\n  rank R t0\n  count L a2\n  count R a2\n  cell L a0 + c\n  cell R a0\n  out a0\n  len a2\n",
            // a slot not at a register plus a constant
            "reorder L 0x1004 exit 0x1020 R 0x2004 exit 0x2020\n  rank L t0\n  rank R t0\n  count L a2\n  count R a2\n  cell L ld(M0, a0 + t0)\n  cell R a0\n  out a0\n  len a2\n",
            // missing exit
            "reorder L 0x1004 R 0x2004\n",
        ] {
            assert!(
                text_to_cert_full(bad, None, None, None, None).is_err(),
                "{bad}"
            );
        }
    }

    /// The `sum` block of `RelTests/SumRule.lean` (`f`: a byte sum with a 64-bit accumulator);
    /// the Lean test checks the literal this writes (`SC`).
    pub(crate) const SUM_SRC: &str = "\
sum L 0x1008 exit 0x101c
  vars k a s
  head t0 = k
  head a3 = a
  head free t1 t2
  exit a3 = s
  exit free t0 t1 t2
  fact k <u a2
  fact a2 <u 0x100000000
  counter k
  acc a
  result s
  term lbu(M1, a1 + k)
  bound a2
  fuel 16
";

    #[test]
    fn sum_block() {
        let ct = text_to_cert_all(SUM_SRC, None, None, None, None).unwrap();
        assert_eq!(ct.sums.len(), 1);
        println!("{}", ct.sums[0].1);
        assert_eq!(ct.sums[0], (0, SUM_LEAN.to_string()));
    }

    /// The packing loop of the conv candidate (`RelTests/MapRule.lean`, `MK`): with the counter
    /// `k = a2` from `w = a6`, iteration `k` stores `(lb[k + D] << 24) + lb[k]` at
    /// `buf + 8(k - w)`.
    pub(crate) const MAP_SRC: &str = "\
pre s10 <u 0x100000000
pre a6 + s10 + s10 <=u a5
pre a5 <u 0x1000000000000000
pre a6 <u 0x1000000000000000
map L 0xc00c exit 0xc034
  vars k
  head a0 = a5 + 8 * (k - a6)
  head a1 = s10 - (k - a6)
  head a2 = k
  head free a3 a4
  exit free a0 a1 a2 a3 a4
  fact a6 <=u k
  fact k <u a6 + s10
  counter k
  start a6
  base a5
  store slli(lb(M1, k + s10), 24) + lb(M1, k)
  bound a6 + s10
  fuel 16
";

    #[test]
    fn map_block() {
        let ct = text_to_cert_all(MAP_SRC, None, None, None, None).unwrap();
        println!("{}", ct.sums[0].1);
        assert_eq!(ct.sums[0], (0, MAP_LEAN.to_string()));
    }

    /// `MK` in `RelTests/MapRule.lean`.
    const MAP_LEAN: &str = r#"{ C := { pcL := 0xc00c#64, pcR := 0xc00c#64, vars := [32], regsL := [((10 : Reg), ((.rop .add (.var 15) (.rop .mul (.lit 0x8#64) (.rop .sub (.var 32) (.var 16)))) : Tm)), ((11 : Reg), ((.rop .sub (.var 26) (.rop .sub (.var 32) (.var 16))) : Tm)), ((12 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((5 : Reg), ((.var 5) : Tm)), ((6 : Reg), ((.var 6) : Tm)), ((7 : Reg), ((.var 7) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((10 : Reg), ((.rop .add (.var 15) (.rop .mul (.lit 0x8#64) (.rop .sub (.var 32) (.var 16)))) : Tm)), ((11 : Reg), ((.rop .sub (.var 26) (.rop .sub (.var 32) (.var 16))) : Tm)), ((12 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((5 : Reg), ((.var 5) : Tm)), ((6 : Reg), ((.var 6) : Tm)), ((7 : Reg), ((.var 7) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.br .bltu (.var 26) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 15) (.rop .add (.rop .add (.var 16) (.var 26)) (.var 26)))) : Tm), ((.br .bltu (.var 15) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 16) (.lit 0x1000000000000000#64)) : Tm), ((.bnot (.br .bltu (.var 32) (.var 16))) : Tm), ((.br .bltu (.var 32) (.rop .add (.var 16) (.var 26))) : Tm)] }, E := { pcL := 0xc034#64, pcR := 0xc034#64, vars := [], regsL := [((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((5 : Reg), ((.var 5) : Tm)), ((6 : Reg), ((.var 6) : Tm)), ((7 : Reg), ((.var 7) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((5 : Reg), ((.var 5) : Tm)), ((6 : Reg), ((.var 6) : Tm)), ((7 : Reg), ((.var 7) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [] }, k := 32, k0 := ((.var 16) : Tm), fixed := [], base := ((.var 15) : Tm), h := ((.rop .add (.sh .slli (.ld .lb (.mvar 1) (.rop .add (.var 32) (.var 26))) 24) (.ld .lb (.mvar 1) (.var 32))) : Tm), N := ((.rop .add (.var 16) (.var 26)) : Tm), fuel := 16 }"#;

    #[test]
    fn sum_rejects() {
        for bad in [
            // no exit
            "sum L 0x1008\n",
            // a counter that is not a declared variable
            "sum L 0x1008 exit 0x101c\n  vars a s\n  counter k\n",
            // no term
            "sum L 0x1008 exit 0x101c\n  vars k a s\n  counter k\n  acc a\n  result s\n  bound a2\n",
            // an unknown line
            "sum L 0x1008 exit 0x101c\n  rank L t0\n",
        ] {
            assert!(
                text_to_cert_all(bad, None, None, None, None).is_err(),
                "{bad}"
            );
        }
    }

    /// A reorder block whose left cells go through `mulw` (`RelTests/ReorderHint.lean`, `RH`):
    /// the `mulwExact` hint makes `mulw(c, 2) == c * 2` known inside the unit.
    pub(crate) const REORDER_HINT_SRC: &str = "\
pre a0 + 2 * a2 <=u a1
pre a1 <u 0x1000000000000000
pre a0 <u 0x1000000000000000
pre a2 <u 0x40000000
reorder L 0x6004 exit 0x602c R 0x7004 exit 0x7028
  vars c
  L t0 = c
  L free t1 t2 t3 t4
  R t0 = c
  R free t1 t2 t3
  fact L c <u a2
  fact R c <u a2
  rank L t0
  rank R t0
  count L a2
  count R a2
  cell L a0 + mulw(t0, 2)
  cell L a0 + mulw(t0, 2) + 1
  cell R a0 + t0 * 2
  cell R a0 + t0 * 2 + 1
  out a0
  len 2 * a2
  use mulwExact c, 2, 0x3fffffff, 2
";

    #[test]
    fn reorder_hint_block() {
        let (_, ros) = text_to_cert_full(REORDER_HINT_SRC, None, None, None, None).unwrap();
        println!("{}", ros[0]);
        assert_eq!(ros[0], REORDER_HINT_LEAN);
        // a bound over the 32-bit limit is rejected
        let bad = REORDER_HINT_SRC.replace("0x3fffffff, 2", "0x3fffffff, 3");
        assert!(text_to_cert_full(&bad, None, None, None, None).is_err());
    }

    /// `RH` in `RelTests/ReorderHint.lean`.
    const REORDER_HINT_LEAN: &str = r#"{ left := { C := { pcL := 0x6004#64, pcR := 0x6004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.rop .mul (.lit 0x2#64) (.var 12))))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x40000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0x602c#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.rw .mulw (.reg 5) (.lit 0x2#64))), (.add (.add (.reg 10) (.rw .mulw (.reg 5) (.lit 0x2#64))) (.lit 0x1#64))], zone := 0, fuel := 64 }, right := { C := { pcL := 0x7004#64, pcR := 0x7004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.rop .mul (.lit 0x2#64) (.var 12))))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x40000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0x7028#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.mul (.reg 5) (.lit 0x2#64))), (.add (.add (.reg 10) (.mul (.reg 5) (.lit 0x2#64))) (.lit 0x1#64))], zone := 0, fuel := 64 }, out := ((.var 10) : Tm), len := ((.rop .mul (.lit 0x2#64) (.var 12)) : Tm), lemmas := [{ lem := .mulwExact, args := [((.var 32) : Tm), ((.lit 0x2#64) : Tm), ((.lit 0x3fffffff#64) : Tm), ((.lit 0x2#64) : Tm)] }] }"#;

    /// A reorder whose left units pass an inner summing loop (`RelTests/ReorderJump.lean`, `RJ`):
    /// the left side's `sum` block is its jump.
    pub(crate) const REORDER_JUMP_SRC: &str = "\
pre a0 + a2 <=u a1
pre a1 <u 0x1000000000000000
pre a0 <u 0x1000000000000000
pre a2 <u 0x100000000
pre 0 <u a3
pre a3 <u 0x100000000
reorder L 0x8004 exit 0x803c R 0x2004 exit 0x2020
  vars c
  L t0 = c
  L free t1 t2 t4 t5 t6
  R t0 = c
  R free t1 t2
  fact L c <u a2
  fact R 1 <=u c
  fact R c <=u a2
  rank L t0
  rank R a2 - t0
  count L a2
  count R a2
  cell L a0 + t0
  cell R a0 + t0 - 1
  out a0
  len a2
sum L 0x800c exit 0x8020
  vars k a f s
  head t4 = k
  head t5 = a
  head t0 = f
  head free t1 t2 t6
  exit t0 = f
  exit t5 = s
  exit free t1 t2 t4 t6
  fact k <u a3
  counter k
  acc a
  result s
  fixed f
  term lbu(M1, a1 + k)
  bound a3
  fuel 16
";

    #[test]
    fn reorder_jump_block() {
        let (_, ros) = text_to_cert_full(REORDER_JUMP_SRC, None, None, None, None).unwrap();
        println!("{}", ros[0]);
        assert_eq!(ros[0], REORDER_JUMP_LEAN);
    }

    /// Both sides' units sum `a3` bytes at `a4` and add the sum to the copied byte
    /// (`RelTests/ReorderLink.lean`, `RK`): each side's jump has a declared summary over the
    /// unit's start, and the link equates the two results.
    pub(crate) const REORDER_LINK_SRC: &str = "\
pre a0 + a2 <=u a1
pre a1 <u 0x1000000000000000
pre a0 <u 0x1000000000000000
pre a2 <u 0x100000000
pre 0 <u a3
pre a3 <u 0x100000000
pre a4 + a3 <=u a0
pre a4 <u 0x1000000000000000
reorder L 0x9004 exit 0x903c R 0xa004 exit 0xa03c
  vars c
  L t0 = c
  L free t1 t2 t4 t5 t6
  R t0 = c
  R free t1 t2 t4 t5 t6
  fact L c <u a2
  fact R 1 <=u c
  fact R c <=u a2
  rank L t0
  rank R a2 - t0
  count L a2
  count R a2
  cell L a0 + t0
  cell R a0 + t0 - 1
  out a0
  len a2
  declare L 0 counter i from 0 at 0 count a3 term lbu(M1, a4 + i)
  declare R 0 counter i from 0 at 0 count a3 term lbu(M1, a4 + i)
  link sum L 0 == sum R 0
sum L 0x900c exit 0x9020
  vars k a f s
  head t4 = k
  head t5 = a
  head t0 = f
  head free t1 t2 t6
  exit t0 = f
  exit t5 = s
  exit free t1 t2 t4 t6
  fact k <u a3
  counter k
  acc a
  result s
  fixed f
  term lbu(M1, a4 + k)
  bound a3
  fuel 16
sum R 0xa010 exit 0xa024
  vars k a f s
  head t4 = k
  head t5 = a
  head t0 = f
  head free t1 t2 t6
  exit t0 = f
  exit t5 = s
  exit free t1 t2 t4 t6
  fact k <u a3
  counter k
  acc a
  result s
  fixed f
  term lbu(M1, a4 + k)
  bound a3
  fuel 16
";

    #[test]
    fn reorder_link_block() {
        let (_, ros) = text_to_cert_full(REORDER_LINK_SRC, None, None, None, None).unwrap();
        println!("{}", ros[0]);
        assert_eq!(ros[0], REORDER_LINK_LEAN);
    }

    /// A link conditional on the compared cells: `¬(cL = cR) ∨ sumR = sumL`, both relabelled
    /// into the joint valuation (entry variables shared, cut variables `2v` / `2v + 1`).
    #[test]
    fn reorder_link_if() {
        let src = REORDER_LINK_SRC.replace(
            "link sum L 0 == sum R 0",
            "link if L a0 + c == R a0 + c - 1 then R sum0 == L sum0",
        );
        let (_, ros) = text_to_cert_full(&src, None, None, None, None).unwrap();
        let want = "links := [((.ite (.bnot (.br .beq (.rop .add (.var 20) (.var 64)) \
            (.rop .sub (.rop .add (.var 20) (.var 65)) (.lit 0x1#64)))) (.blit true) \
            (.br .beq (.var 2097153) (.var 2097152))) : Tm)]";
        assert!(ros[0].contains(want), "{}", ros[0]);
        assert!(
            text_to_cert_full(
                &REORDER_LINK_SRC.replace(
                    "link sum L 0 == sum R 0",
                    "link if L c == R c then L sum0 == R sum0"
                ),
                None,
                None,
                None,
                None
            )
            .is_err()
        );
    }

    /// `RK` in `RelTests/ReorderLink.lean`.
    const REORDER_LINK_LEAN: &str = r#"{ left := { C := { pcL := 0x9004#64, pcR := 0x9004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.lit 0x0#64) (.var 13)) : Tm), ((.br .bltu (.var 13) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 10) (.rop .add (.var 14) (.var 13)))) : Tm), ((.br .bltu (.var 14) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0x903c#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.reg 5))], zone := 0, fuel := 64, jumps := [{ C := { pcL := 0x900c#64, pcR := 0x900c#64, vars := [32, 33, 34], regsL := [((29 : Reg), ((.var 32) : Tm)), ((30 : Reg), ((.var 33) : Tm)), ((5 : Reg), ((.var 34) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], regsR := [((29 : Reg), ((.var 32) : Tm)), ((30 : Reg), ((.var 33) : Tm)), ((5 : Reg), ((.var 34) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.lit 0x0#64) (.var 13)) : Tm), ((.br .bltu (.var 13) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 10) (.rop .add (.var 14) (.var 13)))) : Tm), ((.br .bltu (.var 14) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 32) (.var 13)) : Tm)] }, E := { pcL := 0x9020#64, pcR := 0x9020#64, vars := [34, 35], regsL := [((5 : Reg), ((.var 34) : Tm)), ((30 : Reg), ((.var 35) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], regsR := [((5 : Reg), ((.var 34) : Tm)), ((30 : Reg), ((.var 35) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], facts := [] }, k := 32, a := 33, s := 35, fixed := [34], g := ((.ld .lbu (.mvar 1) (.rop .add (.var 14) (.var 32))) : Tm), N := ((.var 13) : Tm), fuel := 16, w32 := false }], jdepth := 1 }, right := { C := { pcL := 0xa004#64, pcR := 0xa004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.lit 0x0#64) (.var 13)) : Tm), ((.br .bltu (.var 13) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 10) (.rop .add (.var 14) (.var 13)))) : Tm), ((.br .bltu (.var 14) (.lit 0x1000000000000000#64)) : Tm), ((.bnot (.br .bltu (.var 32) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.var 12) (.var 32))) : Tm)] }, exit := 0xa03c#64, rank := (.add (.reg 12) (.mul (.lit 0xffffffffffffffff#64) (.reg 5))), N := (.reg 12), cells := [(.add (.add (.reg 10) (.reg 5)) (.mul (.lit 0xffffffffffffffff#64) (.lit 0x1#64)))], zone := 0, fuel := 64, jumps := [{ C := { pcL := 0xa010#64, pcR := 0xa010#64, vars := [32, 33, 34], regsL := [((29 : Reg), ((.var 32) : Tm)), ((30 : Reg), ((.var 33) : Tm)), ((5 : Reg), ((.var 34) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], regsR := [((29 : Reg), ((.var 32) : Tm)), ((30 : Reg), ((.var 33) : Tm)), ((5 : Reg), ((.var 34) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.lit 0x0#64) (.var 13)) : Tm), ((.br .bltu (.var 13) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 10) (.rop .add (.var 14) (.var 13)))) : Tm), ((.br .bltu (.var 14) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 32) (.var 13)) : Tm)] }, E := { pcL := 0xa024#64, pcR := 0xa024#64, vars := [34, 35], regsL := [((5 : Reg), ((.var 34) : Tm)), ((30 : Reg), ((.var 35) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], regsR := [((5 : Reg), ((.var 34) : Tm)), ((30 : Reg), ((.var 35) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], facts := [] }, k := 32, a := 33, s := 35, fixed := [34], g := ((.ld .lbu (.mvar 1) (.rop .add (.var 14) (.var 32))) : Tm), N := ((.var 13) : Tm), fuel := 16, w32 := false }], jdepth := 1 }, out := ((.var 10) : Tm), len := ((.var 12) : Tm), declL := [{ idx := 0, A0 := ((.lit 0x0#64) : Tm), k0 := ((.lit 0x0#64) : Tm), cnt := ((.var 13) : Tm), cv := 4194304, term := ((.ld .lbu (.mvar 1) (.rop .add (.var 14) (.var 4194304))) : Tm) }], declR := [{ idx := 0, A0 := ((.lit 0x0#64) : Tm), k0 := ((.lit 0x0#64) : Tm), cnt := ((.var 13) : Tm), cv := 4194304, term := ((.ld .lbu (.mvar 1) (.rop .add (.var 14) (.var 4194304))) : Tm) }], links := [((.br .beq (.var 2097152) (.var 2097153)) : Tm)] }"#;

    /// The forward copy also stores its counter to the frame slot `8(sp)`, above `sp`
    /// (`RelTests/ReorderZoneHi.lean`, `RZ`): the zone covers `[sp, sp + 16)`.
    pub(crate) const REORDER_ZONEHI_SRC: &str = "\
pre a0 + a2 <=u a1
pre a1 <u 0x1000000000000000
pre a0 <u 0x1000000000000000
pre a2 <u 0x100000000
pre a1 + a2 + 8 <=u sp
pre sp <u 0x1000000000000000
reorder L 0xb004 exit 0xb024 R 0x2004 exit 0x2020
  vars c
  L t0 = c
  L free t1 t2
  R t0 = c
  R free t1 t2
  fact L c <u a2
  fact R 1 <=u c
  fact R c <=u a2
  rank L t0
  rank R a2 - t0
  count L a2
  count R a2
  cell L a0 + t0
  cell R a0 + t0 - 1
  out a0
  len a2
  zone-hi 16
";

    /// A unit with a map loop inside (`RelTests/ReorderMap.lean`, `RM`): after each cell the
    /// forward copy fills `[sp, sp + 8·a3)` (`a3 ≤ 2048`) with input bytes; the buffer is in the
    /// zone.
    pub(crate) const REORDER_MAP_SRC: &str = "\
pre a0 + a2 <=u a1
pre a1 <u 0x1000000000000000
pre a0 <u 0x1000000000000000
pre a2 <u 0x100000000
pre a1 + a2 + 8 <=u sp
pre sp <u 0x1000000000000000
pre a1 + 2048 <=u sp
pre 1 <=u a3
pre a3 <=u 2048
reorder L 0xe004 exit 0xe040 R 0x2004 exit 0x2020
  vars c
  L t0 = c
  L free t1 t2 t3 t4 t5
  R t0 = c
  R free t1 t2
  fact L c <u a2
  fact R 1 <=u c
  fact R c <=u a2
  rank L t0
  rank R a2 - t0
  count L a2
  count R a2
  cell L a0 + t0
  cell R a0 + t0 - 1
  out a0
  len a2
  zone-hi 16384
map L 0xe020 exit 0xe038
  vars k i
  head t4 = k
  head t3 = sp + 8 * k
  head t0 = i
  head free t1 t2 t5
  exit t0 = i
  exit free t1 t2 t3 t4 t5
  fact k <u a3
  counter k
  start 0
  fixed i
  base sp
  store lbu(M1, a1 + k)
  bound a3
  fuel 16
";

    /// `RB` in `RelTests/ReorderBuf.lean`: `REORDER_MAP_SRC` with the buffer the map fills as a
    /// head invariant of L.
    fn reorder_buf_src() -> String {
        REORDER_MAP_SRC.replace(
            "  zone-hi 16384\n",
            "  zone-hi 16384\n  buf L index j base sp count a3 word lbu(M1, a1 + j)\n",
        )
    }

    #[test]
    fn reorder_buf_block() {
        let (_, ros) = text_to_cert_full(&reorder_buf_src(), None, None, None, None).unwrap();
        println!("{}", ros[0]);
        assert!(ros[0].contains(
            "bufs := [{ base := ((.var 2) : Tm), N := ((.var 13) : Tm), cv := 8388608, \
             h := ((.ld .lbu (.mvar 1) (.rop .add (.var 11) (.var 8388608))) : Tm) }]"
        ));
    }

    #[test]
    fn reorder_map_block() {
        let (_, ros) = text_to_cert_full(REORDER_MAP_SRC, None, None, None, None).unwrap();
        println!("{}", ros[0]);
        assert_eq!(ros[0], REORDER_MAP_LEAN);
    }

    /// `RM` in `RelTests/ReorderMap.lean`.
    const REORDER_MAP_LEAN: &str = r#"{ left := { C := { pcL := 0xe004#64, pcR := 0xe004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 2) (.rop .add (.rop .add (.var 11) (.var 12)) (.lit 0x8#64)))) : Tm), ((.br .bltu (.var 2) (.lit 0x1000000000000000#64)) : Tm), ((.bnot (.br .bltu (.var 2) (.rop .add (.var 11) (.lit 0x800#64)))) : Tm), ((.bnot (.br .bltu (.var 13) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.lit 0x800#64) (.var 13))) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0xe040#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.reg 5))], zone := 0, zoneHi := 16384, fuel := 64, maps := [{ C := { pcL := 0xe020#64, pcR := 0xe020#64, vars := [32, 33], regsL := [((29 : Reg), ((.var 32) : Tm)), ((28 : Reg), ((.rop .add (.var 2) (.rop .mul (.lit 0x8#64) (.var 32))) : Tm)), ((5 : Reg), ((.var 33) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((29 : Reg), ((.var 32) : Tm)), ((28 : Reg), ((.rop .add (.var 2) (.rop .mul (.lit 0x8#64) (.var 32))) : Tm)), ((5 : Reg), ((.var 33) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 2) (.rop .add (.rop .add (.var 11) (.var 12)) (.lit 0x8#64)))) : Tm), ((.br .bltu (.var 2) (.lit 0x1000000000000000#64)) : Tm), ((.bnot (.br .bltu (.var 2) (.rop .add (.var 11) (.lit 0x800#64)))) : Tm), ((.bnot (.br .bltu (.var 13) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.lit 0x800#64) (.var 13))) : Tm), ((.br .bltu (.var 32) (.var 13)) : Tm)] }, E := { pcL := 0xe038#64, pcR := 0xe038#64, vars := [33], regsL := [((5 : Reg), ((.var 33) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 33) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [] }, k := 32, k0 := ((.lit 0x0#64) : Tm), fixed := [33], base := ((.var 2) : Tm), h := ((.ld .lbu (.mvar 1) (.rop .add (.var 11) (.var 32))) : Tm), N := ((.var 13) : Tm), fuel := 16 }], jdepth := 1 }, right := { C := { pcL := 0x2004#64, pcR := 0x2004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 2) (.rop .add (.rop .add (.var 11) (.var 12)) (.lit 0x8#64)))) : Tm), ((.br .bltu (.var 2) (.lit 0x1000000000000000#64)) : Tm), ((.bnot (.br .bltu (.var 2) (.rop .add (.var 11) (.lit 0x800#64)))) : Tm), ((.bnot (.br .bltu (.var 13) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.lit 0x800#64) (.var 13))) : Tm), ((.bnot (.br .bltu (.var 32) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.var 12) (.var 32))) : Tm)] }, exit := 0x2020#64, rank := (.add (.reg 12) (.mul (.lit 0xffffffffffffffff#64) (.reg 5))), N := (.reg 12), cells := [(.add (.add (.reg 10) (.reg 5)) (.mul (.lit 0xffffffffffffffff#64) (.lit 0x1#64)))], zone := 0, zoneHi := 16384, fuel := 64 }, out := ((.var 10) : Tm), len := ((.var 12) : Tm) }"#;

    #[test]
    fn reorder_zonehi_block() {
        let (_, ros) = text_to_cert_full(REORDER_ZONEHI_SRC, None, None, None, None).unwrap();
        println!("{}", ros[0]);
        assert_eq!(ros[0], REORDER_ZONEHI_LEAN);
    }

    /// `RZ` in `RelTests/ReorderZoneHi.lean`.
    const REORDER_ZONEHI_LEAN: &str = r#"{ left := { C := { pcL := 0xb004#64, pcR := 0xb004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 2) (.rop .add (.rop .add (.var 11) (.var 12)) (.lit 0x8#64)))) : Tm), ((.br .bltu (.var 2) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0xb024#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.reg 5))], zone := 0, zoneHi := 16, fuel := 64 }, right := { C := { pcL := 0x2004#64, pcR := 0x2004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 2) (.rop .add (.rop .add (.var 11) (.var 12)) (.lit 0x8#64)))) : Tm), ((.br .bltu (.var 2) (.lit 0x1000000000000000#64)) : Tm), ((.bnot (.br .bltu (.var 32) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.var 12) (.var 32))) : Tm)] }, exit := 0x2020#64, rank := (.add (.reg 12) (.mul (.lit 0xffffffffffffffff#64) (.reg 5))), N := (.reg 12), cells := [(.add (.add (.reg 10) (.reg 5)) (.mul (.lit 0xffffffffffffffff#64) (.lit 0x1#64)))], zone := 0, zoneHi := 16, fuel := 64 }, out := ((.var 10) : Tm), len := ((.var 12) : Tm) }"#;

    /// `RJ` in `RelTests/ReorderJump.lean`.
    const REORDER_JUMP_LEAN: &str = r#"{ left := { C := { pcL := 0x8004#64, pcR := 0x8004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.lit 0x0#64) (.var 13)) : Tm), ((.br .bltu (.var 13) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0x803c#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.reg 5))], zone := 0, fuel := 64, jumps := [{ C := { pcL := 0x800c#64, pcR := 0x800c#64, vars := [32, 33, 34], regsL := [((29 : Reg), ((.var 32) : Tm)), ((30 : Reg), ((.var 33) : Tm)), ((5 : Reg), ((.var 34) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], regsR := [((29 : Reg), ((.var 32) : Tm)), ((30 : Reg), ((.var 33) : Tm)), ((5 : Reg), ((.var 34) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.lit 0x0#64) (.var 13)) : Tm), ((.br .bltu (.var 13) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.var 32) (.var 13)) : Tm)] }, E := { pcL := 0x8020#64, pcR := 0x8020#64, vars := [34, 35], regsL := [((5 : Reg), ((.var 34) : Tm)), ((30 : Reg), ((.var 35) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], regsR := [((5 : Reg), ((.var 34) : Tm)), ((30 : Reg), ((.var 35) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], facts := [] }, k := 32, a := 33, s := 35, fixed := [34], g := ((.ld .lbu (.mvar 1) (.rop .add (.var 11) (.var 32))) : Tm), N := ((.var 13) : Tm), fuel := 16, w32 := false }], jdepth := 1 }, right := { C := { pcL := 0x2004#64, pcR := 0x2004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.lit 0x0#64) (.var 13)) : Tm), ((.br .bltu (.var 13) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 32) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.var 12) (.var 32))) : Tm)] }, exit := 0x2020#64, rank := (.add (.reg 12) (.mul (.lit 0xffffffffffffffff#64) (.reg 5))), N := (.reg 12), cells := [(.add (.add (.reg 10) (.reg 5)) (.mul (.lit 0xffffffffffffffff#64) (.lit 0x1#64)))], zone := 0, fuel := 64 }, out := ((.var 10) : Tm), len := ((.var 12) : Tm) }"#;

    /// `SC` in `RelTests/SumRule.lean`.
    const SUM_LEAN: &str = r#"{ C := { pcL := 0x1008#64, pcR := 0x1008#64, vars := [32, 33], regsL := [((5 : Reg), ((.var 32) : Tm)), ((13 : Reg), ((.var 33) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((13 : Reg), ((.var 33) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.br .bltu (.var 32) (.var 12)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm)] }, E := { pcL := 0x101c#64, pcR := 0x101c#64, vars := [34], regsL := [((13 : Reg), ((.var 34) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((13 : Reg), ((.var 34) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [] }, k := 32, a := 33, s := 34, fixed := [], g := ((.ld .lbu (.mvar 1) (.rop .add (.var 11) (.var 32))) : Tm), N := ((.var 12) : Tm), fuel := 16, w32 := false }"#;

    /// `RC2` in `RelTests/Reorder.lean`.
    const REORDER2_LEAN: &str = r#"{ left := { C := { pcL := 0x5008#64, pcR := 0x5008#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], slotsL := [(((.rop .sub (.var 2) (.lit 0x8#64)) : Tm), 8, ((.var 10) : Tm))], slotsR := [(((.rop .sub (.var 2) (.lit 0x8#64)) : Tm), 8, ((.var 10) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.rop .sub (.var 2) (.lit 0x8#64)) (.rop .add (.var 10) (.var 12)))) : Tm), ((.bnot (.br .bltu (.rop .sub (.var 2) (.lit 0x8#64)) (.rop .add (.rop .add (.var 11) (.var 12)) (.lit 0x8#64)))) : Tm), ((.bnot (.br .bltu (.var 2) (.lit 0x8#64))) : Tm), ((.br .bltu (.var 2) (.lit 0x4000000000000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0x5028#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.slot 2 0xfffffffffffffff8#64) (.reg 5))], zone := 8, fuel := 64 }, right := { C := { pcL := 0x2004#64, pcR := 0x2004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.rop .sub (.var 2) (.lit 0x8#64)) (.rop .add (.var 10) (.var 12)))) : Tm), ((.bnot (.br .bltu (.rop .sub (.var 2) (.lit 0x8#64)) (.rop .add (.rop .add (.var 11) (.var 12)) (.lit 0x8#64)))) : Tm), ((.bnot (.br .bltu (.var 2) (.lit 0x8#64))) : Tm), ((.br .bltu (.var 2) (.lit 0x4000000000000000#64)) : Tm), ((.bnot (.br .bltu (.var 32) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.var 12) (.var 32))) : Tm)] }, exit := 0x2020#64, rank := (.add (.reg 12) (.mul (.lit 0xffffffffffffffff#64) (.cvar 32))), N := (.reg 12), cells := [(.add (.add (.reg 10) (.reg 5)) (.mul (.lit 0xffffffffffffffff#64) (.lit 0x1#64)))], zone := 8, fuel := 64 }, out := ((.var 10) : Tm), len := ((.var 12) : Tm) }"#;

    /// `RC` in `RelTests/Reorder.lean`.
    const REORDER_GEN_LEAN: &str = r#"{ R := { left := { C := { pcL := 0x1004#64, pcR := 0x1004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0x1020#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.reg 5))], zone := 0, fuel := 64, exitC := some { pcL := 0x1020#64, pcR := 0x1020#64, vars := [], regsL := [((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm))], regsR := [((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm))], facts := [] } }, right := { C := { pcL := 0x2004#64, pcR := 0x2004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 32) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.var 12) (.var 32))) : Tm)] }, exit := 0x2020#64, rank := (.add (.reg 12) (.mul (.lit 0xffffffffffffffff#64) (.reg 5))), N := (.reg 12), cells := [(.add (.add (.reg 10) (.reg 5)) (.mul (.lit 0xffffffffffffffff#64) (.lit 0x1#64)))], zone := 0, fuel := 64, exitC := some { pcL := 0x2020#64, pcR := 0x2020#64, vars := [], regsL := [((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm))], regsR := [((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm))], facts := [] } }, out := ((.var 10) : Tm), len := ((.var 12) : Tm) }, bind := [((10 : Nat), ((.var 10) : Tm))] }"#;
    const REORDER_LEAN: &str = r#"{ left := { C := { pcL := 0x1004#64, pcR := 0x1004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0x1020#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.reg 5))], zone := 0, fuel := 64 }, right := { C := { pcL := 0x2004#64, pcR := 0x2004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 32) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.var 12) (.var 32))) : Tm)] }, exit := 0x2020#64, rank := (.add (.reg 12) (.mul (.lit 0xffffffffffffffff#64) (.reg 5))), N := (.reg 12), cells := [(.add (.add (.reg 10) (.reg 5)) (.mul (.lit 0xffffffffffffffff#64) (.lit 0x1#64)))], zone := 0, fuel := 64 }, out := ((.var 10) : Tm), len := ((.var 12) : Tm) }"#;
}
