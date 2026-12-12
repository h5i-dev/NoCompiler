//! Lean's `NoCompiler.Rel.Tm` (Rel/Symbolic/Term.lean), hash-consed, with the RV64 operations'
//! values (isa/rv64/NoCompiler/ISA/RV64/Machine.lean: `evalR`, `evalRW`, `evalU`, `evalSh`,
//! `evalShW`, `evalBr`) for the normaliser's constant folding.

use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::HashSet;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

macro_rules! ops {
    ($name:ident { $($v:ident = $s:literal),* $(,)? }) => {
        /// In the Lean declaration's order (`ctorIdx`, which `Tm.cmp` compares).
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
        pub enum $name { $($v),* }
        impl $name {
            pub fn parse(s: &str) -> Option<Self> {
                match s { $($s => Some(Self::$v),)* _ => None }
            }
        }
    };
}

ops!(ROp {
    Add = "add", Sub = "sub", Sll = "sll", Slt = "slt", Sltu = "sltu", Xor = "xor",
    Srl = "srl", Sra = "sra", Or = "or", And = "and", Mul = "mul", Mulh = "mulh",
    Mulhsu = "mulhsu", Mulhu = "mulhu", Div = "div", Divu = "divu", Rem = "rem", Remu = "remu",
    Sh1add = "sh1add", Sh2add = "sh2add", Sh3add = "sh3add", Andn = "andn", Orn = "orn",
    Xnor = "xnor", Max = "max", Maxu = "maxu", Min = "min", Minu = "minu", Rol = "rol",
    Ror = "ror",
});
ops!(RWOp {
    Addw = "addw", Subw = "subw", Sllw = "sllw", Srlw = "srlw", Sraw = "sraw", Mulw = "mulw",
    Divw = "divw", Divuw = "divuw", Remw = "remw", Remuw = "remuw", Adduw = "adduw",
    Sh1adduw = "sh1adduw", Sh2adduw = "sh2adduw", Sh3adduw = "sh3adduw", Rolw = "rolw",
    Rorw = "rorw",
});
ops!(UOp {
    Clz = "clz", Ctz = "ctz", Cpop = "cpop", Clzw = "clzw", Ctzw = "ctzw", Cpopw = "cpopw",
    Sextb = "sextb", Sexth = "sexth", Zexth = "zexth", Rev8 = "rev8", Orcb = "orcb",
});
ops!(ShOp { Slli = "slli", Srli = "srli", Srai = "srai", Rori = "rori", Slliuw = "slliuw" });
ops!(ShWOp { Slliw = "slliw", Srliw = "srliw", Sraiw = "sraiw", Roriw = "roriw" });
ops!(LdOp { Lb = "lb", Lh = "lh", Lw = "lw", Ld = "ld", Lbu = "lbu", Lhu = "lhu", Lwu = "lwu" });
ops!(BrOp { Beq = "beq", Bne = "bne", Blt = "blt", Bge = "bge", Bltu = "bltu", Bgeu = "bgeu" });

impl LdOp {
    pub fn width(self) -> u64 {
        match self {
            LdOp::Lb | LdOp::Lbu => 1,
            LdOp::Lh | LdOp::Lhu => 2,
            LdOp::Lw | LdOp::Lwu => 4,
            LdOp::Ld => 8,
        }
    }
}

/// A shared term. Every term is made by [`mk`], so equal terms are the same allocation.
pub type P = Rc<Tm>;

#[derive(Clone, Debug)]
pub enum Tm {
    Var(u64),
    Hv(bool, u64),
    Lit(u64),
    Rop(ROp, P, P),
    Rwop(RWOp, P, P),
    Uop(UOp, P),
    Sh(ShOp, P, u64),
    Shw(ShWOp, P, u64),
    Ld(LdOp, P, P),
    Uf(u64, P, P, P),
    B2w(P),
    Blit(bool),
    Br(BrOp, P, P),
    Bnot(P),
    Ite(P, P, P),
    Mvar(u64),
    St(u64, P, P, P),
}

/// Shallow: the children are compared as allocations (equal terms are shared, [`mk`]).
impl PartialEq for Tm {
    fn eq(&self, o: &Tm) -> bool {
        use Tm::*;
        let p = Rc::ptr_eq;
        match (self, o) {
            (Var(a), Var(b)) | (Lit(a), Lit(b)) | (Mvar(a), Mvar(b)) => a == b,
            (Hv(s, r), Hv(s2, r2)) => s == s2 && r == r2,
            (Rop(o1, a, b), Rop(o2, c, d)) => o1 == o2 && p(a, c) && p(b, d),
            (Rwop(o1, a, b), Rwop(o2, c, d)) => o1 == o2 && p(a, c) && p(b, d),
            (Uop(o1, a), Uop(o2, c)) => o1 == o2 && p(a, c),
            (Sh(o1, a, n), Sh(o2, c, m)) => o1 == o2 && p(a, c) && n == m,
            (Shw(o1, a, n), Shw(o2, c, m)) => o1 == o2 && p(a, c) && n == m,
            (Ld(o1, a, b), Ld(o2, c, d)) => o1 == o2 && p(a, c) && p(b, d),
            (Uf(k, a, b, c), Uf(k2, d, e, f)) => k == k2 && p(a, d) && p(b, e) && p(c, f),
            (B2w(a), B2w(c)) | (Bnot(a), Bnot(c)) => p(a, c),
            (Blit(a), Blit(b)) => a == b,
            (Br(o1, a, b), Br(o2, c, d)) => o1 == o2 && p(a, c) && p(b, d),
            (Ite(a, b, c), Ite(d, e, f)) => p(a, d) && p(b, e) && p(c, f),
            (St(w, a, b, c), St(w2, d, e, f)) => w == w2 && p(a, d) && p(b, e) && p(c, f),
            _ => false,
        }
    }
}
impl Eq for Tm {}

impl Hash for Tm {
    fn hash<H: Hasher>(&self, h: &mut H) {
        use Tm::*;
        let q = |x: &P, h: &mut H| (Rc::as_ptr(x) as usize).hash(h);
        std::mem::discriminant(self).hash(h);
        match self {
            Var(a) | Lit(a) | Mvar(a) => a.hash(h),
            Hv(s, r) => (s, r).hash(h),
            Blit(b) => b.hash(h),
            Rop(o, a, b) => (o.hash(h), q(a, h), q(b, h)).0,
            Rwop(o, a, b) => (o.hash(h), q(a, h), q(b, h)).0,
            Uop(o, a) => (o.hash(h), q(a, h)).0,
            Sh(o, a, n) => (o.hash(h), q(a, h), n.hash(h)).0,
            Shw(o, a, n) => (o.hash(h), q(a, h), n.hash(h)).0,
            Ld(o, a, b) => (o.hash(h), q(a, h), q(b, h)).0,
            Br(o, a, b) => (o.hash(h), q(a, h), q(b, h)).0,
            Uf(k, a, b, c) => (k.hash(h), q(a, h), q(b, h), q(c, h)).0,
            St(w, a, b, c) => (w.hash(h), q(a, h), q(b, h), q(c, h)).0,
            B2w(a) | Bnot(a) => q(a, h),
            Ite(a, b, c) => (q(a, h), q(b, h), q(c, h)).0,
        }
    }
}

thread_local! {
    static TERMS: RefCell<HashSet<P>> = RefCell::new(HashSet::new());
}

/// The shared term for `t` (whose children are shared terms).
pub fn mk(t: Tm) -> P {
    TERMS.with(|s| {
        let mut s = s.borrow_mut();
        if let Some(p) = s.get(&t) {
            return p.clone();
        }
        let p = Rc::new(t);
        s.insert(p.clone());
        p
    })
}

pub fn lit(x: u64) -> P {
    mk(Tm::Lit(x))
}
pub fn blit(b: bool) -> P {
    mk(Tm::Blit(b))
}
pub fn rop(o: ROp, a: &P, b: &P) -> P {
    mk(Tm::Rop(o, a.clone(), b.clone()))
}
pub fn rwop(o: RWOp, a: &P, b: &P) -> P {
    mk(Tm::Rwop(o, a.clone(), b.clone()))
}
pub fn br(o: BrOp, a: &P, b: &P) -> P {
    mk(Tm::Br(o, a.clone(), b.clone()))
}
pub fn bnot(c: &P) -> P {
    mk(Tm::Bnot(c.clone()))
}
pub fn b2w(c: &P) -> P {
    mk(Tm::B2w(c.clone()))
}
pub fn sh(o: ShOp, a: &P, n: u64) -> P {
    mk(Tm::Sh(o, a.clone(), n))
}

impl Tm {
    /// `Tm.isW`.
    pub fn is_w(&self) -> bool {
        use Tm::*;
        matches!(
            self,
            Var(_)
                | Hv(..)
                | Lit(_)
                | Rop(..)
                | Rwop(..)
                | Uop(..)
                | Sh(..)
                | Shw(..)
                | Ld(..)
                | Uf(..)
                | B2w(_)
        )
    }
    /// `Tm.isB`.
    pub fn is_b(&self) -> bool {
        matches!(self, Tm::Blit(_) | Tm::Br(..) | Tm::Bnot(_))
    }
    pub fn as_lit(&self) -> Option<u64> {
        match self {
            Tm::Lit(x) => Some(*x),
            _ => None,
        }
    }
    fn tag(&self) -> u8 {
        use Tm::*;
        match self {
            Var(_) => 0,
            Hv(..) => 1,
            Lit(_) => 2,
            Rop(..) => 3,
            Rwop(..) => 4,
            Uop(..) => 5,
            Sh(..) => 6,
            Shw(..) => 7,
            Ld(..) => 8,
            B2w(_) => 9,
            Blit(_) => 10,
            Br(..) => 11,
            Bnot(_) => 12,
            Mvar(_) => 13,
            St(..) => 14,
            Ite(..) => 15,
            Uf(..) => 16,
        }
    }
}

/// `Tm.cmp`: the order of sums and of commutative operands.
pub fn cmp(a: &P, b: &P) -> Ordering {
    use Tm::*;
    if Rc::ptr_eq(a, b) {
        return Ordering::Equal;
    }
    match (&**a, &**b) {
        (Var(i), Var(j)) => i.cmp(j),
        (Hv(s, r), Hv(s2, r2)) => s.cmp(s2).then(r.cmp(r2)),
        (Lit(x), Lit(y)) => x.cmp(y),
        (Rop(o, x, y), Rop(o2, x2, y2)) => {
            o.cmp(o2).then_with(|| cmp(x, x2)).then_with(|| cmp(y, y2))
        }
        (Rwop(o, x, y), Rwop(o2, x2, y2)) => {
            o.cmp(o2).then_with(|| cmp(x, x2)).then_with(|| cmp(y, y2))
        }
        (Uop(o, x), Uop(o2, x2)) => o.cmp(o2).then_with(|| cmp(x, x2)),
        (Sh(o, x, n), Sh(o2, x2, n2)) => o.cmp(o2).then(n.cmp(n2)).then_with(|| cmp(x, x2)),
        (Shw(o, x, n), Shw(o2, x2, n2)) => o.cmp(o2).then(n.cmp(n2)).then_with(|| cmp(x, x2)),
        (Ld(o, m, x), Ld(o2, m2, x2)) => {
            o.cmp(o2).then_with(|| cmp(x, x2)).then_with(|| cmp(m, m2))
        }
        (Uf(k, x, y, z), Uf(k2, x2, y2, z2)) => k
            .cmp(k2)
            .then_with(|| cmp(x, x2))
            .then_with(|| cmp(y, y2))
            .then_with(|| cmp(z, z2)),
        (B2w(c), B2w(c2)) | (Bnot(c), Bnot(c2)) => cmp(c, c2),
        (Blit(x), Blit(y)) => x.cmp(y),
        (Br(o, x, y), Br(o2, x2, y2)) => {
            o.cmp(o2).then_with(|| cmp(x, x2)).then_with(|| cmp(y, y2))
        }
        (Ite(c, x, y), Ite(c2, x2, y2)) => {
            cmp(c, c2).then_with(|| cmp(x, x2)).then_with(|| cmp(y, y2))
        }
        (Mvar(i), Mvar(j)) => i.cmp(j),
        (St(w, m, x, v), St(w2, m2, x2, v2)) => w
            .cmp(w2)
            .then_with(|| cmp(x, x2))
            .then_with(|| cmp(v, v2))
            .then_with(|| cmp(m, m2)),
        (x, y) => x.tag().cmp(&y.tag()),
    }
}

// ---- values (Machine.lean) ----

fn shl(x: u64, n: u64) -> u64 {
    if n >= 64 { 0 } else { x << n }
}
fn shr(x: u64, n: u64) -> u64 {
    if n >= 64 { 0 } else { x >> n }
}
fn sar(x: u64, n: u64) -> u64 {
    ((x as i64) >> n.min(63)) as u64
}
fn sext32(x: u32) -> u64 {
    x as i32 as i64 as u64
}
fn zext32(x: u64) -> u64 {
    x & 0xffff_ffff
}
pub fn bool64(b: bool) -> u64 {
    b as u64
}

pub fn eval_r(op: ROp, x: u64, y: u64) -> u64 {
    use ROp::*;
    let (sx, sy) = (x as i64, y as i64);
    let s = (y % 64) as u32;
    match op {
        Add => x.wrapping_add(y),
        Sub => x.wrapping_sub(y),
        Sll => x << s,
        Slt => bool64(sx < sy),
        Sltu => bool64(x < y),
        Xor => x ^ y,
        Srl => x >> s,
        Sra => (sx >> s) as u64,
        Or => x | y,
        And => x & y,
        Mul => x.wrapping_mul(y),
        Mulh => ((sx as i128 * sy as i128) >> 64) as u64,
        Mulhsu => ((sx as i128 * y as i128) >> 64) as u64,
        Mulhu => ((x as u128 * y as u128) >> 64) as u64,
        Div => {
            if y == 0 {
                u64::MAX
            } else {
                sx.wrapping_div(sy) as u64
            }
        }
        Divu => x.checked_div(y).unwrap_or(u64::MAX),
        Rem => {
            if y == 0 {
                x
            } else {
                sx.wrapping_rem(sy) as u64
            }
        }
        Remu => {
            if y == 0 {
                x
            } else {
                x % y
            }
        }
        Sh1add => (x << 1).wrapping_add(y),
        Sh2add => (x << 2).wrapping_add(y),
        Sh3add => (x << 3).wrapping_add(y),
        Andn => x & !y,
        Orn => x | !y,
        Xnor => !(x ^ y),
        Max => {
            if sx < sy {
                y
            } else {
                x
            }
        }
        Maxu => {
            if x < y {
                y
            } else {
                x
            }
        }
        Min => {
            if sx < sy {
                x
            } else {
                y
            }
        }
        Minu => {
            if x < y {
                x
            } else {
                y
            }
        }
        Rol => x.rotate_left(s),
        Ror => x.rotate_right(s),
    }
}

pub fn eval_rw(op: RWOp, x: u64, y: u64) -> u64 {
    use RWOp::*;
    let (a, b) = (x as u32, y as u32);
    let (sa, sb) = (a as i32, b as i32);
    let s = b % 32;
    match op {
        Addw => sext32(a.wrapping_add(b)),
        Subw => sext32(a.wrapping_sub(b)),
        Sllw => sext32(a << s),
        Srlw => sext32(a >> s),
        Sraw => sext32((sa >> s) as u32),
        Mulw => sext32(a.wrapping_mul(b)),
        Divw => sext32(if b == 0 {
            u32::MAX
        } else {
            sa.wrapping_div(sb) as u32
        }),
        Divuw => sext32(a.checked_div(b).unwrap_or(u32::MAX)),
        Remw => sext32(if b == 0 {
            a
        } else {
            sa.wrapping_rem(sb) as u32
        }),
        Remuw => sext32(if b == 0 { a } else { a % b }),
        Adduw => zext32(x).wrapping_add(y),
        Sh1adduw => (zext32(x) << 1).wrapping_add(y),
        Sh2adduw => (zext32(x) << 2).wrapping_add(y),
        Sh3adduw => (zext32(x) << 3).wrapping_add(y),
        Rolw => sext32(a.rotate_left(s)),
        Rorw => sext32(a.rotate_right(s)),
    }
}

pub fn eval_u(op: UOp, x: u64) -> u64 {
    use UOp::*;
    match op {
        Clz => x.leading_zeros() as u64,
        Ctz => x.trailing_zeros() as u64,
        Cpop => x.count_ones() as u64,
        Clzw => (x as u32).leading_zeros() as u64,
        Ctzw => (x as u32).trailing_zeros() as u64,
        Cpopw => (x as u32).count_ones() as u64,
        Sextb => x as u8 as i8 as i64 as u64,
        Sexth => x as u16 as i16 as i64 as u64,
        Zexth => x & 0xffff,
        Rev8 => x.swap_bytes(),
        Orcb => (0..8).fold(0, |acc, i| {
            if (x >> (8 * i)) & 0xff == 0 {
                acc
            } else {
                acc | (0xff << (8 * i))
            }
        }),
    }
}

pub fn eval_sh(op: ShOp, x: u64, n: u64) -> u64 {
    match op {
        ShOp::Slli => shl(x, n),
        ShOp::Srli => shr(x, n),
        ShOp::Srai => sar(x, n),
        ShOp::Rori => x.rotate_right((n % 64) as u32),
        ShOp::Slliuw => shl(zext32(x), n),
    }
}

pub fn eval_shw(op: ShWOp, x: u64, n: u64) -> u64 {
    let a = x as u32;
    let r = match op {
        ShWOp::Slliw => {
            if n >= 32 {
                0
            } else {
                a << n
            }
        }
        ShWOp::Srliw => {
            if n >= 32 {
                0
            } else {
                a >> n
            }
        }
        ShWOp::Sraiw => ((a as i32) >> n.min(31)) as u32,
        ShWOp::Roriw => a.rotate_right((n % 32) as u32),
    };
    sext32(r)
}

pub fn eval_br(op: BrOp, x: u64, y: u64) -> bool {
    let (sx, sy) = (x as i64, y as i64);
    match op {
        BrOp::Beq => x == y,
        BrOp::Bne => x != y,
        BrOp::Blt => sx < sy,
        BrOp::Bge => sx >= sy,
        BrOp::Bltu => x < y,
        BrOp::Bgeu => x >= y,
    }
}
