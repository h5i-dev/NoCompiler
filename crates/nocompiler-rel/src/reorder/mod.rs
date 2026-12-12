//! The Rust explorer of a `reorder` block's side: the paths from the loop head to the next head
//! visit, the exit or a `sum`/`map` jump (and on from the jump's exit), as the Lean checker
//! explores them (`Reorder.Spec.go`), with every undecided branch decided by the SMT solvers
//! under the head's facts and the path. It reports, per path, its end and its branches, and stops
//! a path at once at a pc it revisits within a segment (a loop the certificate does not summarize)
//! instead of unrolling it. A diagnosis tool: Lean's check is what proves.

mod diagnostics;
mod explore;
mod memory;
mod obligations;
mod rank;
mod replay;
mod state;
mod summary;
mod terms;

use crate::certificate::SubCut;
use crate::certificate::{Raw, Reorder, SumBlock, T, text};
use crate::smt::term::{sat, smt_script};
use diagnostics::*;
pub(crate) use explore::{explore, head_as_exit};
use memory::*;
use nocompiler_rv::isa::{IOp, Instr, LdOp, ShOp, ShWOp, StOp};
use obligations::*;
use rank::*;
use replay::*;
use state::*;
use std::collections::{BTreeMap, BTreeSet};
use summary::map::*;
use summary::sum::*;
use terms::*;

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
