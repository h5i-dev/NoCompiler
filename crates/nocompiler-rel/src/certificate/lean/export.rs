//! Trees and certificate parts as Lean source.

use crate::certificate::*;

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

/// A side's term in the joint valuation (Lean `Tm.relabel labL`/`labR`): word variables `2v`
/// (`2v + 1` on the right, except the shared entry variables below 32), memories `2m`/`2m + 1`.
pub(in crate::certificate) fn relabel(t: &T, right: bool) -> T {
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
pub(in crate::certificate) fn jump_res(d: u64) -> u64 {
    (1 << 20) * (d + 1)
}

/// A rank, count or cell (Lean `Reorder.AExp`): literals, registers at the head visit, the
/// 8-byte word `ld(M0, r + k)` at a register plus a constant (`slot`), `+`, `-`, `*`, the 32-bit
/// operations (`addw(a, b)`, `mulw(a, b)`, …), and, in ranks and counts only (`cv`), the head's
/// cut variables (`cvar`).
pub(in crate::certificate) fn aexp(t: &T, cv: bool) -> Result<String, String> {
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

/// The cut variables (`≥ 32`) a term mentions.
pub(in crate::certificate) fn cut_vars(t: &T, out: &mut Vec<u64>) {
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
