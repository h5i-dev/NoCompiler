//! Terms (`Rel.Tm` as [`T`]) and the parsed certificate's parts.

use crate::certificate::*;

pub(in crate::certificate) const ROPS: [&str; 30] = [
    "add", "sub", "sll", "slt", "sltu", "xor", "srl", "sra", "or", "and", "mul", "mulh", "mulhsu",
    "mulhu", "div", "divu", "rem", "remu", "sh1add", "sh2add", "sh3add", "andn", "orn", "xnor",
    "max", "maxu", "min", "minu", "rol", "ror",
];

pub(in crate::certificate) const RWOPS: [&str; 16] = [
    "addw", "subw", "sllw", "srlw", "sraw", "mulw", "divw", "divuw", "remw", "remuw", "adduw",
    "sh1adduw", "sh2adduw", "sh3adduw", "rolw", "rorw",
];

pub(in crate::certificate) const UOPS: [&str; 11] = [
    "clz", "ctz", "cpop", "clzw", "ctzw", "cpopw", "sextb", "sexth", "zexth", "rev8", "orcb",
];

pub(in crate::certificate) const SHOPS: [&str; 5] = ["slli", "srli", "srai", "rori", "slliuw"];

pub(in crate::certificate) const SHWOPS: [&str; 4] = ["slliw", "srliw", "sraiw", "roriw"];

pub(in crate::certificate) const LDOPS: [&str; 7] = ["lb", "lh", "lw", "ld", "lbu", "lhu", "lwu"];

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

pub(in crate::certificate) fn b(t: T) -> Box<T> {
    Box::new(t)
}

pub type Labels = BTreeMap<String, u64>;

#[derive(Default)]
pub(in crate::certificate) struct Cut {
    pub(in crate::certificate) pc_l: u64,
    pub(in crate::certificate) ret_l: bool,
    pub(in crate::certificate) pc_r: u64,
    pub(in crate::certificate) kl: u64,
    pub(in crate::certificate) kr: u64,
    pub(in crate::certificate) vars: Vec<u64>,
    pub(in crate::certificate) mem: u64,
    pub(in crate::certificate) mem_right: Option<u64>,
    pub(in crate::certificate) keep_mem_l: bool,
    pub(in crate::certificate) keep_mem_r: bool,
    pub(in crate::certificate) regs: [Vec<(u64, T)>; 2],
    pub(in crate::certificate) free: [Vec<u64>; 2],
    pub(in crate::certificate) slots: [Vec<(T, u64, T)>; 2],
    pub(in crate::certificate) facts: Vec<T>,
    pub(in crate::certificate) uni: [Vec<T>; 2],
    pub(in crate::certificate) base_r: bool,
    pub(in crate::certificate) base_c: bool,
    pub(in crate::certificate) step_l: bool,
    pub(in crate::certificate) step_r: bool,
    pub(in crate::certificate) carry: Vec<(u64, T)>,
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
pub(in crate::certificate) const DECL_CV: u64 = 1 << 22;

/// The index variable of buffer invariants (Lean `BufInv.cv`): above the jumps' fresh variables
/// (`fb d`, `d` below 7) and `DECL_CV`.
pub(in crate::certificate) const BUF_CV: u64 = 1 << 23;

/// A certificate text, read: the certificate, its `reorder` blocks (Lean `ReorderCert` values)
/// and its `sum` blocks (`(side, SumSpec)`, side 0 = L).
pub struct CertText {
    pub cert: String,
    pub reorders: Vec<String>,
    pub sums: Vec<(usize, String)>,
    /// The blocks as read (for the Rust explorer, `reorder::explore`).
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

/// The nonlinear lemmas a `use` line may name (`NLemma`, `lean/NoCompiler/Rel/Symbolic/Lemma.lean`):
/// the name, the number of terms, and the positions of the two constant bounds whose product
/// must be below 2^64 (the lemma's no-overflow condition; Lean's `NLemma.bounds`), or for the
/// 32-bit lemmas (`LEMMAS31`) whose sum or product must be below 2^31 (`NLemma.bounds31`).
pub(in crate::certificate) const LEMMAS: [(&str, usize, usize, usize, &str); 5] = [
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
