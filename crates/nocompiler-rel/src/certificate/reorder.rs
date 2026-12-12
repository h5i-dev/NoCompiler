//! `reorder` and `sum` blocks: their parsed form and their Lean export.

use crate::certificate::*;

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

/// The Lean `SumSpec` of a `sum` block.
pub(in crate::certificate) fn sum_lean(sb: &SumBlock, pre: &[T]) -> Result<String, String> {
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
