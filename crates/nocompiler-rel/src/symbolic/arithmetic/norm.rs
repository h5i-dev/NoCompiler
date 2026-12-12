//! Lean's normaliser (Rel/Symbolic/Arithmetic/Norm.lean), definition for definition: the same
//! canonical terms, so the queries built from them are Lean's.

use crate::symbolic::term::*;
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

/// `LinW`: `c + Σ k·a`, the atoms sorted by [`cmp`], no zero coefficient.
#[derive(Clone, Debug)]
pub struct LinW {
    pub c: u64,
    pub ts: Vec<(u64, P)>,
}

/// `LinW.ins`: add `k·a` to a sorted sum.
fn ins(k: u64, a: &P, ts: &[(u64, P)]) -> Vec<(u64, P)> {
    let mut out = Vec::with_capacity(ts.len() + 1);
    let mut i = 0;
    while i < ts.len() {
        let (k2, a2) = &ts[i];
        if Rc::ptr_eq(a, a2) {
            let s = k.wrapping_add(*k2);
            if s != 0 {
                out.push((s, a2.clone()));
            }
            out.extend_from_slice(&ts[i + 1..]);
            return out;
        }
        if cmp(a, a2) == std::cmp::Ordering::Less {
            if k != 0 {
                out.push((k, a.clone()));
            }
            out.extend_from_slice(&ts[i..]);
            return out;
        }
        out.push((*k2, a2.clone()));
        i += 1;
    }
    if k != 0 {
        out.push((k, a.clone()));
    }
    out
}

impl LinW {
    pub fn lit(c: u64) -> LinW {
        LinW { c, ts: Vec::new() }
    }
    pub fn atom(a: &P) -> LinW {
        LinW {
            c: 0,
            ts: ins(1, a, &[]),
        }
    }
    pub fn add(&self, y: &LinW) -> LinW {
        let mut ts = self.ts.clone();
        for (k, a) in y.ts.iter().rev() {
            ts = ins(*k, a, &ts);
        }
        LinW {
            c: self.c.wrapping_add(y.c),
            ts,
        }
    }
    pub fn smul(&self, k: u64) -> LinW {
        let mut ts = Vec::new();
        for (k2, a) in self.ts.iter().rev() {
            ts = ins(k.wrapping_mul(*k2), a, &ts);
        }
        LinW {
            c: k.wrapping_mul(self.c),
            ts,
        }
    }
    pub fn neg(&self) -> LinW {
        self.smul(u64::MAX)
    }
    pub fn sub(&self, y: &LinW) -> LinW {
        self.add(&y.neg())
    }
    pub fn constant(&self) -> Option<u64> {
        self.ts.is_empty().then_some(self.c)
    }
    pub fn to_tm(&self) -> P {
        let Some(((k, a), r)) = self.ts.split_first() else {
            return lit(self.c);
        };
        let s = r
            .iter()
            .fold(term(*k, a), |acc, (k, a)| rop(ROp::Add, &acc, &term(*k, a)));
        if self.c == 0 {
            s
        } else {
            rop(ROp::Add, &s, &lit(self.c))
        }
    }
    /// `x · y`: `mulT` per summand of `x`.
    fn mul_l(&self, y: &LinW) -> LinW {
        let mut acc = LinW::lit(0);
        for (k, a) in self.ts.iter().rev() {
            acc = mul_t(*k, a, y).add(&acc);
        }
        y.smul(self.c).add(&acc)
    }
}

fn term(k: u64, a: &P) -> P {
    if k == 1 && a.is_w() {
        a.clone()
    } else {
        rop(ROp::Mul, &lit(k), a)
    }
}

fn mul_t(k: u64, a: &P, y: &LinW) -> LinW {
    let mut ts = ins(k.wrapping_mul(y.c), a, &[]);
    for (k2, u) in y.ts.iter().rev() {
        ts = ins(k.wrapping_mul(*k2), &pmul(a, u), &ts);
    }
    LinW { c: 0, ts }
}

fn pow2(n: u64) -> u64 {
    if n >= 64 { 0 } else { 1 << n }
}

/// `lin`: the linear form of a term whose operands are canonical.
pub fn lin(t: &P) -> LinW {
    match &**t {
        Tm::Lit(c) => LinW::lit(*c),
        Tm::Rop(ROp::Add, a, b) => lin(a).add(&lin(b)),
        Tm::Rop(ROp::Sub, a, b) => lin(a).sub(&lin(b)),
        Tm::Rop(ROp::Mul, a, b) => {
            let (la, lb) = (lin(a), lin(b));
            match (la.constant(), lb.constant()) {
                (Some(k), _) => lb.smul(k),
                (_, Some(k)) => la.smul(k),
                _ => LinW::atom(t),
            }
        }
        Tm::Rop(ROp::Sh1add, a, b) => lin(a).smul(2).add(&lin(b)),
        Tm::Rop(ROp::Sh2add, a, b) => lin(a).smul(4).add(&lin(b)),
        Tm::Rop(ROp::Sh3add, a, b) => lin(a).smul(8).add(&lin(b)),
        Tm::Sh(ShOp::Slli, a, n) => lin(a).smul(pow2(*n)),
        _ => LinW::atom(t),
    }
}

fn nf_lin(t: &P) -> P {
    lin(t).to_tm()
}

/// `order`: two operands sorted.
pub fn order(a: &P, b: &P) -> (P, P) {
    if cmp(b, a) == std::cmp::Ordering::Less {
        (b.clone(), a.clone())
    } else {
        (a.clone(), b.clone())
    }
}

fn pmul(a: &P, b: &P) -> P {
    let (x, y) = order(a, b);
    rop(ROp::Mul, &x, &y)
}

pub fn nf_not(c: &P) -> P {
    match &**c {
        Tm::Blit(b) => blit(!b),
        Tm::Bnot(d) => {
            if d.is_b() {
                d.clone()
            } else {
                bnot(c)
            }
        }
        _ => bnot(c),
    }
}

fn eqz(d: &LinW) -> P {
    match d.ts.as_slice() {
        [] => blit(d.c == 0),
        [(k, a)] if matches!(&**a, Tm::B2w(_)) => {
            let Tm::B2w(c) = &**a else { unreachable!() };
            if c.is_b() {
                match (d.c == 0, d.c.wrapping_add(*k) == 0) {
                    (true, true) => blit(true),
                    (true, false) => nf_not(c),
                    (false, true) => c.clone(),
                    (false, false) => blit(false),
                }
            } else {
                br(BrOp::Beq, &d.to_tm(), &lit(0))
            }
        }
        [(k, _), ..] => {
            let d2 = if *k >= 1 << 63 { d.neg() } else { d.clone() };
            br(BrOp::Beq, &d2.to_tm(), &lit(0))
        }
    }
}

fn nf_br(op: BrOp, a: &P, b: &P) -> P {
    if let (Some(x), Some(y)) = (a.as_lit(), b.as_lit()) {
        return blit(eval_br(op, x, y));
    }
    match op {
        BrOp::Beq => eqz(&lin(a).sub(&lin(b))),
        BrOp::Bne => nf_not(&eqz(&lin(a).sub(&lin(b)))),
        BrOp::Blt => br(BrOp::Blt, a, b),
        BrOp::Bge => nf_not(&br(BrOp::Blt, a, b)),
        BrOp::Bltu => match (a.as_lit(), b.as_lit()) {
            (_, Some(0)) => blit(false),
            (_, Some(1)) => eqz(&lin(a)),
            (Some(0), _) => nf_not(&eqz(&lin(b))),
            _ => br(BrOp::Bltu, a, b),
        },
        BrOp::Bgeu => match (a.as_lit(), b.as_lit()) {
            (_, Some(0)) => blit(true),
            (_, Some(1)) => nf_not(&eqz(&lin(a))),
            (Some(0), _) => eqz(&lin(b)),
            _ => nf_not(&br(BrOp::Bltu, a, b)),
        },
    }
}

fn nf_sh(op: ShOp, a: &P, n: u64) -> P {
    if let Some(x) = a.as_lit() {
        return lit(eval_sh(op, x, n));
    }
    match op {
        ShOp::Slli => nf_lin(&sh(ShOp::Slli, a, n)),
        ShOp::Srli => {
            if n == 0 && a.is_w() {
                return a.clone();
            }
            match &**a {
                Tm::Sh(ShOp::Srli, x, m) => sh(ShOp::Srli, x, m + n),
                _ => sh(ShOp::Srli, a, n),
            }
        }
        ShOp::Srai | ShOp::Rori => {
            if n == 0 && a.is_w() {
                a.clone()
            } else {
                sh(op, a, n)
            }
        }
        ShOp::Slliuw => sh(ShOp::Slliuw, a, n),
    }
}

fn nf_ite(c: &P, a: &P, b: &P) -> P {
    match &**c {
        Tm::Blit(true) => return a.clone(),
        Tm::Blit(false) => return b.clone(),
        _ => {}
    }
    if Rc::ptr_eq(a, b) {
        return a.clone();
    }
    if a.is_w() && b.is_w() {
        if let Some(k) = lin(a).sub(&lin(b)).constant() {
            let kc = rop(ROp::Mul, &lit(k), &b2w(c));
            return nf_lin(&rop(ROp::Add, b, &kc));
        }
    }
    mk(Tm::Ite(c.clone(), a.clone(), b.clone()))
}

fn and_lit_view(t: &P) -> Option<(u64, P)> {
    match &**t {
        Tm::Rop(ROp::And, k, u) if k.as_lit().is_some() => Some((k.as_lit()?, u.clone())),
        Tm::Rop(ROp::And, u, k) if k.as_lit().is_some() => Some((k.as_lit()?, u.clone())),
        _ => None,
    }
}

fn mask_t(m: u64, y: &P, d: &P) -> P {
    if let Some((k, u)) = and_lit_view(y) {
        return if m & k == k {
            y.clone()
        } else if u.is_w() {
            rop(ROp::And, &lit(m & k), &u)
        } else {
            d.clone()
        };
    }
    if let Tm::B2w(c) = &**y {
        return if m & 1 == 1 { b2w(c) } else { d.clone() };
    }
    if let Tm::Rwop(RWOp::Addw, u, z) = &**y {
        if z.as_lit() == Some(0) {
            return if m & !0xffff_ffff == 0 && u.is_w() {
                rop(ROp::And, &lit(m), u)
            } else {
                d.clone()
            };
        }
    }
    if let Tm::Sh(ShOp::Srli, z, n) = &**y {
        return match and_lit_view(z) {
            Some((k, u)) => {
                let ms = if *n >= 64 { 0 } else { m << n };
                if ms & !k == 0 {
                    rop(ROp::And, &lit(m), &sh(ShOp::Srli, &u, *n))
                } else {
                    d.clone()
                }
            }
            None => d.clone(),
        };
    }
    d.clone()
}

fn and_ord(x: &P, y: &P) -> P {
    let zero = lit(0);
    let ones = lit(u64::MAX);
    if Rc::ptr_eq(x, y) && x.is_w() {
        x.clone()
    } else if Rc::ptr_eq(x, &zero) || Rc::ptr_eq(y, &zero) {
        zero
    } else if Rc::ptr_eq(x, &ones) && y.is_w() {
        y.clone()
    } else if Rc::ptr_eq(y, &ones) && x.is_w() {
        x.clone()
    } else if let Some(m) = x.as_lit() {
        mask_t(m, y, &rop(ROp::And, x, y))
    } else if let Some(m) = y.as_lit() {
        mask_t(m, x, &rop(ROp::And, x, y))
    } else {
        rop(ROp::And, x, y)
    }
}

fn or_ord(x: &P, y: &P) -> P {
    let zero = lit(0);
    if Rc::ptr_eq(x, y) && x.is_w() {
        x.clone()
    } else if Rc::ptr_eq(x, &zero) && y.is_w() {
        y.clone()
    } else if Rc::ptr_eq(y, &zero) && x.is_w() {
        x.clone()
    } else {
        rop(ROp::Or, x, y)
    }
}

fn xor_ord(x: &P, y: &P) -> P {
    let zero = lit(0);
    if Rc::ptr_eq(x, y) {
        return zero;
    }
    if Rc::ptr_eq(x, &zero) && y.is_w() {
        return y.clone();
    }
    if Rc::ptr_eq(y, &zero) && x.is_w() {
        return x.clone();
    }
    match (&**x, &**y) {
        (Tm::B2w(c), Tm::Lit(1)) | (Tm::Lit(1), Tm::B2w(c)) => b2w(&nf_not(c)),
        (Tm::Lit(m), _) => {
            if *m == u64::MAX && y.is_w() {
                nf_lin(&rop(ROp::Sub, &lit(u64::MAX), y))
            } else {
                rop(ROp::Xor, x, y)
            }
        }
        (_, Tm::Lit(m)) => {
            if *m == u64::MAX && x.is_w() {
                nf_lin(&rop(ROp::Sub, &lit(u64::MAX), x))
            } else {
                rop(ROp::Xor, x, y)
            }
        }
        _ => rop(ROp::Xor, x, y),
    }
}

fn strip_with(f: &dyn Fn(&P) -> LinW, l: &LinW) -> LinW {
    let mut acc = LinW::lit(l.c);
    for (k, a) in l.ts.iter().rev() {
        acc = acc.add(&f(a).smul(*k));
    }
    acc
}

fn low32f(n: u32, t: &P) -> LinW {
    match &**t {
        Tm::Rwop(RWOp::Addw, u, z) if z.as_lit() == Some(0) => lin(u),
        Tm::Rop(ROp::And, u, m) if m.as_lit() == Some(0xffff_ffff) => lin(u),
        Tm::Rop(ROp::And, m, u) if m.as_lit() == Some(0xffff_ffff) => lin(u),
        Tm::Rop(ROp::And, a, b) if n > 0 => {
            let a2 = strip_with(&|x| low32f(n - 1, x), &lin(a)).to_tm();
            let b2 = strip_with(&|x| low32f(n - 1, x), &lin(b)).to_tm();
            let (x, y) = order(&a2, &b2);
            LinW::atom(&and_ord(&x, &y))
        }
        _ => LinW::atom(t),
    }
}

fn strip32(l: &LinW) -> LinW {
    strip_with(&|x| low32f(2, x), l)
}

fn mask_low(a: &P, b: &P) -> (P, P) {
    match (&**a, &**b) {
        (Tm::Lit(m), _) => {
            if m & !0xffff_ffff == 0 && b.is_w() {
                (a.clone(), strip32(&lin(b)).to_tm())
            } else {
                (a.clone(), b.clone())
            }
        }
        (_, Tm::Lit(m)) => {
            if m & !0xffff_ffff == 0 && a.is_w() {
                (strip32(&lin(a)).to_tm(), b.clone())
            } else {
                (a.clone(), b.clone())
            }
        }
        _ => (a.clone(), b.clone()),
    }
}

fn nf_rop(op: ROp, a: &P, b: &P) -> P {
    if let (Some(x), Some(y)) = (a.as_lit(), b.as_lit()) {
        return lit(eval_r(op, x, y));
    }
    use ROp::*;
    match op {
        Add | Sub | Sh1add | Sh2add | Sh3add => nf_lin(&rop(op, a, b)),
        Mul => {
            if a.as_lit().is_some() || b.as_lit().is_some() {
                return nf_lin(&rop(Mul, a, b));
            }
            let (la, lb) = (lin(a), lin(b));
            if la.ts.len() * lb.ts.len() <= 16 {
                la.mul_l(&lb).to_tm()
            } else {
                pmul(a, b)
            }
        }
        Slt => b2w(&nf_br(BrOp::Blt, a, b)),
        Sltu => b2w(&nf_br(BrOp::Bltu, a, b)),
        Sll => match b.as_lit() {
            Some(y) => nf_sh(ShOp::Slli, a, y % 64),
            None => {
                let b2 = strip32(&lin(b)).to_tm();
                match a.as_lit() {
                    Some(1) => rop(Sll, a, &b2),
                    Some(c) => nf_lin(&rop(Mul, &lit(c), &rop(Sll, &lit(1), &b2))),
                    None => rop(Sll, a, &b2),
                }
            }
        },
        Srl => match b.as_lit() {
            Some(y) => nf_sh(ShOp::Srli, a, y % 64),
            None => rop(Srl, a, b),
        },
        Sra => match b.as_lit() {
            Some(y) => nf_sh(ShOp::Srai, a, y % 64),
            None => rop(Sra, a, b),
        },
        And => {
            let (p1, p2) = mask_low(a, b);
            let (x, y) = order(&p1, &p2);
            and_ord(&x, &y)
        }
        Or => {
            let (x, y) = order(a, b);
            or_ord(&x, &y)
        }
        Xor => {
            let (x, y) = order(a, b);
            xor_ord(&x, &y)
        }
        Max => {
            if a.is_w() && b.is_w() {
                nf_ite(&nf_br(BrOp::Blt, a, b), b, a)
            } else {
                rop(Max, a, b)
            }
        }
        Min => {
            if a.is_w() && b.is_w() {
                nf_ite(&nf_br(BrOp::Blt, a, b), a, b)
            } else {
                rop(Min, a, b)
            }
        }
        Maxu => {
            if a.is_w() && b.is_w() {
                nf_ite(&nf_br(BrOp::Bltu, a, b), b, a)
            } else {
                rop(Maxu, a, b)
            }
        }
        Minu => {
            if a.is_w() && b.is_w() {
                nf_ite(&nf_br(BrOp::Bltu, a, b), a, b)
            } else {
                rop(Minu, a, b)
            }
        }
        _ => rop(op, a, b),
    }
}

fn sext32_t(t: &P) -> P {
    match t.as_lit() {
        Some(x) => lit(eval_rw(RWOp::Addw, x, 0)),
        None => rwop(RWOp::Addw, t, &lit(0)),
    }
}

fn nf_rw(op: RWOp, a: &P, b: &P) -> P {
    if let (Some(x), Some(y)) = (a.as_lit(), b.as_lit()) {
        return lit(eval_rw(op, x, y));
    }
    use RWOp::*;
    let s = |t: &P| strip32(&lin(t)).to_tm();
    match op {
        Addw => sext32_t(&strip32(&lin(&rop(ROp::Add, a, b))).to_tm()),
        Subw => sext32_t(&strip32(&lin(&rop(ROp::Sub, a, b))).to_tm()),
        Sllw => match b.as_lit() {
            Some(k) => sext32_t(&strip32(&lin(&rop(ROp::Mul, a, &lit(1 << (k % 32))))).to_tm()),
            None => rwop(op, &s(a), &s(b)),
        },
        Mulw => match (a.as_lit(), b.as_lit()) {
            (_, Some(k)) => sext32_t(&strip32(&lin(&rop(ROp::Mul, a, &lit(k)))).to_tm()),
            (Some(k), _) => sext32_t(&strip32(&lin(&rop(ROp::Mul, &lit(k), b))).to_tm()),
            _ => rwop(op, &s(a), &s(b)),
        },
        Srlw | Sraw | Divw | Divuw | Remw | Remuw | Rolw | Rorw => rwop(op, &s(a), &s(b)),
        _ => rwop(op, a, b),
    }
}

fn nf_u(op: UOp, a: &P) -> P {
    match a.as_lit() {
        Some(x) => lit(eval_u(op, x)),
        None => mk(Tm::Uop(op, a.clone())),
    }
}

fn nf_shw(op: ShWOp, a: &P, n: u64) -> P {
    match a.as_lit() {
        Some(x) => lit(eval_shw(op, x, n)),
        None => mk(Tm::Shw(op, a.clone(), n)),
    }
}

fn nf_b2w(c: &P) -> P {
    match &**c {
        Tm::Blit(b) => lit(bool64(*b)),
        _ => b2w(c),
    }
}

fn extract(op: LdOp, k: u64, v: &P) -> P {
    let vk = if k == 0 {
        v.clone()
    } else {
        nf_sh(ShOp::Srli, v, 8 * k)
    };
    match op {
        LdOp::Ld => vk,
        LdOp::Lbu => nf_rop(ROp::And, &vk, &lit(255)),
        LdOp::Lhu => nf_rop(ROp::And, &vk, &lit(65535)),
        LdOp::Lwu => nf_rop(ROp::And, &vk, &lit(0xffff_ffff)),
        LdOp::Lb => nf_u(UOp::Sextb, &vk),
        LdOp::Lh => nf_u(UOp::Sexth, &vk),
        LdOp::Lw => nf_rw(RWOp::Addw, &vk, &lit(0)),
    }
}

fn resolve(op: LdOp, m: &P, a: &P) -> P {
    if let Tm::St(w, m2, b, v) = &**m {
        if let Some(k) = lin(a).sub(&lin(b)).constant() {
            let (k, w, wd) = (k as u128, *w as u128, op.width() as u128);
            if k + wd <= w && w <= 8 && v.is_w() {
                return extract(op, k as u64, v);
            } else if w <= k && k + wd <= 1 << 64 {
                return resolve(op, m2, a);
            }
        }
    }
    mk(Tm::Ld(op, m.clone(), a.clone()))
}

fn nf(t: &P) -> P {
    match &**t {
        Tm::Rop(op, a, b) => nf_rop(*op, a, b),
        Tm::Rwop(op, a, b) => nf_rw(*op, a, b),
        Tm::Uop(op, a) => nf_u(*op, a),
        Tm::Sh(op, a, n) => nf_sh(*op, a, *n),
        Tm::Shw(op, a, n) => nf_shw(*op, a, *n),
        Tm::Ld(op, m, a) => resolve(*op, m, a),
        Tm::B2w(c) => nf_b2w(c),
        Tm::Br(op, a, b) => nf_br(*op, a, b),
        Tm::Bnot(c) => nf_not(c),
        Tm::Ite(c, a, b) => nf_ite(c, a, b),
        _ => t.clone(),
    }
}

thread_local! {
    static NORM: RefCell<HashMap<*const Tm, P>> = RefCell::new(HashMap::new());
}

/// `norm`: bottom-up (shared subterms once).
pub fn norm(t: &P) -> P {
    if let Some(r) = NORM.with(|m| m.borrow().get(&Rc::as_ptr(t)).cloned()) {
        return r;
    }
    let r = match &**t {
        Tm::Rop(op, a, b) => nf(&rop(*op, &norm(a), &norm(b))),
        Tm::Rwop(op, a, b) => nf(&rwop(*op, &norm(a), &norm(b))),
        Tm::Uop(op, a) => nf(&mk(Tm::Uop(*op, norm(a)))),
        Tm::Sh(op, a, n) => nf(&sh(*op, &norm(a), *n)),
        Tm::Shw(op, a, n) => nf(&mk(Tm::Shw(*op, norm(a), *n))),
        Tm::Ld(op, m, a) => nf(&mk(Tm::Ld(*op, norm(m), norm(a)))),
        Tm::B2w(c) => nf(&b2w(&norm(c))),
        Tm::Br(op, a, b) => nf(&br(*op, &norm(a), &norm(b))),
        Tm::Bnot(c) => nf(&bnot(&norm(c))),
        Tm::Ite(c, a, b) => nf(&mk(Tm::Ite(norm(c), norm(a), norm(b)))),
        Tm::St(w, m, a, v) => mk(Tm::St(*w, norm(m), norm(a), norm(v))),
        Tm::Uf(k, a, b, c) => mk(Tm::Uf(*k, norm(a), norm(b), norm(c))),
        _ => t.clone(),
    };
    NORM.with(|m| m.borrow_mut().insert(Rc::as_ptr(t), r.clone()));
    r
}

/// `litOf`: a condition as an atom and a polarity.
pub fn lit_of(c: &P) -> (P, bool) {
    match &**c {
        Tm::Bnot(d) => {
            let (a, p) = lit_of(d);
            (a, !p)
        }
        _ => (c.clone(), true),
    }
}

/// `normLit`.
pub fn norm_lit(q: &(P, bool)) -> (P, bool) {
    let (a, p) = lit_of(&norm(&q.0));
    (a, if q.1 { p } else { !p })
}
