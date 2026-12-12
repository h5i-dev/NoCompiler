//! The explorer's state: a path's symbolic state, the explorer (`Ctx`) and the per-exploration
//! context (`ExplorationContext`).

use super::*;

#[derive(Clone)]
pub(super) struct St8 {
    pub(super) regs: Vec<T>,
    pub(super) mem: T,
    pub(super) map_frames: Vec<MapFrame>,
}

#[derive(Clone)]
pub(super) struct MapFrame {
    pub(super) fresh: u64,
    pub(super) before: T,
    pub(super) base: T,
    pub(super) size: T,
}

/// One explored path.
pub struct PathEnd {
    pub end: String,
    pub pc: u64,
    pub branches: Vec<String>,
    /// at a stop: the state and the path's facts
    pub(super) state: Option<(St8, Vec<T>)>,
}

pub(super) struct Ctx<'a> {
    pub(super) fetch: &'a dyn Fn(u64) -> Option<Instr>,
    pub(super) calls: &'a [u64],
    /// this side's contracts: entry, result registers and their function numbers
    pub(super) ccs: Vec<(u64, Vec<(u8, u64)>)>,
    pub(super) contract_pre: Vec<(u64, T)>,
    pub(super) stops: Vec<u64>,
    pub(super) sums: Vec<&'a SumBlock>,
    pub(super) names: BTreeMap<u64, String>,
    pub(super) fresh: u64,
    pub(super) tags: BTreeMap<String, u64>,
    pub(super) budget: usize,
    pub(super) out: Vec<PathEnd>,
    pub(super) depth: usize,
    pub(super) emit_values: bool,
    pub(super) emit_replay: bool,
    pub(super) unproved_contract_pre: bool,
    pub(super) replay_facts: BTreeSet<String>,
    pub(super) replay_branches: BTreeSet<String>,
    pub(super) replay_hints: BTreeSet<String>,
    pub(super) replay_word32: BTreeSet<String>,
    pub(super) replay_calls: BTreeSet<String>,
    pub(super) replay_call_entries: BTreeSet<String>,
    pub(super) replay_jump_entries: BTreeSet<String>,
}

pub(super) fn show(t: &T, names: &BTreeMap<u64, String>) -> String {
    let s = text(t, names, 0);
    if s.len() > 300 {
        format!("{}…", &s[..300])
    } else {
        s
    }
}

/// A map jump keeps pending stores above the memory supplied by its contract.
pub(super) fn rebase_mem(mem: &T, fresh: u64) -> T {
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
pub(super) fn split(t: &T) -> (T, u64) {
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

pub(super) fn ld_width(op: &str) -> (u64, bool) {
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
pub(super) struct ReadReplay {
    pub(super) facts: BTreeSet<String>,
    pub(super) hints: BTreeSet<String>,
}

/// The state of one exploration ([`explore`]): the current path, the decisions it obliges, the
/// replay rows it collects and the memo tables of its SMT queries. [`explore`] starts each
/// exploration from a fresh one, so nothing carries over from an earlier exploration; the
/// functions below reach it through one accessor per part.
#[derive(Default)]
pub(super) struct ExplorationContext {
    /// sound mode (`NC_EXPLORE_SOUND`): loads past stores decided by SMT under the path facts,
    /// every decision recorded as an obligation
    pub(super) sound: std::cell::Cell<bool>,
    /// the current path's facts
    pub(super) facts: std::cell::RefCell<Vec<T>>,
    /// the decisions the Lean check must accept: claim (Lean syntax) -> uses
    pub(super) obligations: std::cell::RefCell<BTreeMap<String, usize>>,
    /// replay output: a load passes a store only with certificate rows (`load_with`)
    pub(super) replaying: std::cell::Cell<bool>,
    /// the region lemmas the current decision may use (`with_lems`)
    pub(super) lemmas: std::cell::RefCell<Vec<T>>,
    /// `holds`: entailments by SMT
    pub(super) memo: std::cell::RefCell<BTreeMap<String, bool>>,
    /// `replay_smt_fact`: the certificate row per premises and goal
    pub(super) replay_memo: std::cell::RefCell<BTreeMap<String, String>>,
    /// `replay_disjoint`: the disjointness literals found per path facts, store and load
    pub(super) disjoint_memo: std::cell::RefCell<BTreeMap<String, Vec<T>>>,
    /// the certificate rows of the loads passed by a disjointness (replay output)
    pub(super) replay_reads: std::cell::RefCell<Option<ReadReplay>>,
    /// `replay_gap`: the Lean `GapRow`s of loads separated from stores by modular gaps
    pub(super) replay_gaps: std::cell::RefCell<BTreeSet<String>>,
    /// `replay_gap` per path, store and load: the row with the entries and hints it added
    pub(super) gap_memo: std::cell::RefCell<GapMemo>,
    /// the block's `out` array base (`split` of the certificate's `out`)
    pub(super) out: std::cell::RefCell<Option<T>>,
    /// `poly_with`: the atoms of index polynomials by their printed form
    pub(super) atoms: std::cell::RefCell<BTreeMap<String, T>>,
}

thread_local! {
    static EXPLORATION: std::cell::RefCell<std::rc::Rc<ExplorationContext>> =
        std::cell::RefCell::new(std::rc::Rc::default());
}

/// Start an exploration from a fresh context.
pub(super) fn begin_exploration() {
    let cx = ExplorationContext::default();
    cx.sound.set(std::env::var_os("NC_EXPLORE_SOUND").is_some());
    EXPLORATION.with(|e| *e.borrow_mut() = std::rc::Rc::new(cx));
}

pub(super) fn context() -> std::rc::Rc<ExplorationContext> {
    EXPLORATION.with(|e| e.borrow().clone())
}

/// The accessors of [`ExplorationContext`]'s parts (the shape of `LocalKey::with`).
macro_rules! part {
    ($($name:ident: $ty:ty),* $(,)?) => {
        pub(super) mod part {
            use super::*;
            $(pub(in crate::reorder) fn $name<R>(f: impl FnOnce(&$ty) -> R) -> R {
                f(&context().$name)
            })*
        }
    };
}
part! {
    facts: std::cell::RefCell<Vec<T>>,
    obligations: std::cell::RefCell<BTreeMap<String, usize>>,
    replaying: std::cell::Cell<bool>,
    lemmas: std::cell::RefCell<Vec<T>>,
    memo: std::cell::RefCell<BTreeMap<String, bool>>,
    replay_memo: std::cell::RefCell<BTreeMap<String, String>>,
    disjoint_memo: std::cell::RefCell<BTreeMap<String, Vec<T>>>,
    replay_reads: std::cell::RefCell<Option<ReadReplay>>,
    replay_gaps: std::cell::RefCell<BTreeSet<String>>,
    gap_memo: std::cell::RefCell<GapMemo>,
    out: std::cell::RefCell<Option<T>>,
    atoms: std::cell::RefCell<BTreeMap<String, T>>,
}

pub(super) fn with_lems<R>(l: &[T], f: impl FnOnce() -> R) -> R {
    part::lemmas(|x| *x.borrow_mut() = l.to_vec());
    let r = f();
    part::lemmas(|x| x.borrow_mut().clear());
    r
}

pub(super) fn sound() -> bool {
    context().sound.get()
}

/// The head state an exploration starts from: the state, the head's facts, and their number
/// (the facts a path adds come after them).
pub(super) struct Start {
    pub(super) state: St8,
    pub(super) facts: Vec<T>,
    pub(super) nstart: usize,
}
