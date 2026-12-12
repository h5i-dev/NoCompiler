//! The refutation queries of table rows, as Lean's `rowQueries` writes them
//! (Rel/Symbolic/Decision/Table/Certificate.lean), for `cert refute`: so the rows' cutting-plane
//! certificates are found without evaluating anything in Lean. Each piece mirrors its Lean
//! definition (term order, normal forms, atom tables, constraint order), because Lean's
//! `certRowsOk` recomputes the queries and checks the certificates against its own.

use super::arithmetic::{decide, norm};
use super::term::*;
use crate::certificate::{LVal, LeanParser};
use nocompiler_logic::integer::presburger;
use std::fmt::Write as _;

/// A row of a `TabN`: premises, claim, value.
type Row = (Vec<(P, bool)>, P, bool);

fn tm_of(v: &LVal) -> Result<P, String> {
    let v = match v {
        LVal::Tuple(xs) if xs.len() == 1 => &xs[0],
        v => v,
    };
    let LVal::Tm(name, a) = v else {
        return Err(format!("a term expected, got {v:?}"));
    };
    let arg = |k: usize| a.get(k).ok_or(format!("{name}: missing argument"));
    let n = |k: usize| -> Result<u64, String> { Ok(arg(k)?.int()? as u64) };
    let s = |k: usize| tm_of(arg(k)?);
    let op = |k: usize| -> Result<&str, String> { arg(k)?.name() };
    let bad = |k: usize| format!("{name}: unknown operation {:?}", op(k));
    Ok(mk(match name.as_str() {
        "var" => Tm::Var(n(0)?),
        "hv" => Tm::Hv(arg(0)?.boolean().ok_or("hv: side")?, n(1)?),
        "lit" => Tm::Lit(arg(0)?.int()?.rem_euclid(1 << 64) as u64),
        "blit" => Tm::Blit(arg(0)?.boolean().ok_or("blit: bool")?),
        "mvar" => Tm::Mvar(n(0)?),
        "rop" => Tm::Rop(ROp::parse(op(0)?).ok_or_else(|| bad(0))?, s(1)?, s(2)?),
        "rwop" => Tm::Rwop(RWOp::parse(op(0)?).ok_or_else(|| bad(0))?, s(1)?, s(2)?),
        "br" => Tm::Br(BrOp::parse(op(0)?).ok_or_else(|| bad(0))?, s(1)?, s(2)?),
        "uop" => Tm::Uop(UOp::parse(op(0)?).ok_or_else(|| bad(0))?, s(1)?),
        "sh" => Tm::Sh(ShOp::parse(op(0)?).ok_or_else(|| bad(0))?, s(1)?, n(2)?),
        "shw" => Tm::Shw(ShWOp::parse(op(0)?).ok_or_else(|| bad(0))?, s(1)?, n(2)?),
        "ld" => Tm::Ld(LdOp::parse(op(0)?).ok_or_else(|| bad(0))?, s(1)?, s(2)?),
        "b2w" => Tm::B2w(s(0)?),
        "bnot" => Tm::Bnot(s(0)?),
        "ite" => Tm::Ite(s(0)?, s(1)?, s(2)?),
        "st" => Tm::St(n(0)?, s(1)?, s(2)?, s(3)?),
        "uf" => Tm::Uf(n(0)?, s(1)?, s(2)?, s(3)?),
        _ => return Err(format!("unknown term constructor {name}")),
    }))
}

fn lit_of_val(v: &LVal) -> Result<(P, bool), String> {
    match v.list() {
        [t, b] => Ok((
            tm_of(t)?,
            b.boolean().ok_or("a literal's polarity expected")?,
        )),
        _ => Err(format!("a literal (term, bool) expected, got {v:?}")),
    }
}

fn row_of(r: &LVal) -> Result<Row, String> {
    match r.list() {
        [path, claim, val] => Ok((
            path.list()
                .iter()
                .map(lit_of_val)
                .collect::<Result<_, _>>()?,
            tm_of(claim)?,
            val.boolean().ok_or("a row's value expected")?,
        )),
        _ => Err(format!("a row (path, claim, value) expected, got {r:?}")),
    }
}

/// The rows of `def NAME := [...]` in a Lean file (as `cert explore --emit replay` writes it):
/// a `TabN`, or a `List (Word × TabN)` (its tables in order, as `flatMap Prod.snd`).
fn rows_of_def(src: &str, def: &str) -> Result<Vec<Row>, String> {
    let head = format!("def {def} ");
    let start = src
        .lines()
        .position(|l| l.starts_with(&head))
        .ok_or(format!("no `def {def}`"))?;
    let mut body = String::new();
    for (k, l) in src.lines().skip(start).enumerate() {
        if k > 0 && (l.starts_with("def ") || l.starts_with("theorem ") || l.starts_with("end ")) {
            break;
        }
        body.push_str(l);
        body.push('\n');
    }
    let body = body
        .split_once(":=")
        .ok_or(format!("`def {def}` without a body"))?
        .1;
    let LVal::List(items) = LeanParser::new(body).value()? else {
        return Err(format!("`{def}`: a list expected"));
    };
    let mut rows = Vec::new();
    for it in &items {
        match it.list() {
            [_, LVal::List(tab)] => {
                for r in tab {
                    rows.push(row_of(r)?);
                }
            }
            _ => rows.push(row_of(it)?),
        }
    }
    Ok(rows)
}

/// The rows of the definitions `defs`, concatenated.
pub fn rows_of(src: &str, defs: &[String]) -> Result<Vec<Row>, String> {
    let mut rows = Vec::new();
    for d in defs {
        rows.extend(rows_of_def(src, d)?);
    }
    Ok(rows)
}

/// `rowLits`: the negated claim and the premises, normalised; `xMark` first for the extended
/// query.
fn row_lits(x: bool, e: &Row) -> Vec<(P, bool)> {
    let mut l = Vec::new();
    if x {
        l.push((blit(true), true));
    }
    l.push(norm::norm_lit(&(e.1.clone(), !e.2)));
    l.extend(e.0.iter().map(norm::norm_lit));
    l
}

/// `rowQueries tab x 256`, for both query kinds (plain, then extended): the input of
/// `cert refute`.
pub fn row_queries(rows: &[Row]) -> String {
    let mut out: Vec<String> = Vec::new();
    for x in [false, true] {
        for (i, e) in rows.iter().enumerate() {
            let l = row_lits(x, e);
            let hyps = if x {
                decide::refute_query_x(&l)
            } else {
                decide::refute_query(&l)
            };
            let xi = u8::from(x);
            match presburger::branches(&hyps, 256) {
                None => out.push(format!("row {i} {xi} capped")),
                Some(bs) => {
                    out.push(format!("row {i} {xi} {}", bs.len()));
                    for b in &bs {
                        out.push(format!("branch {}", b.len()));
                        out.extend(b.iter().map(presburger::lin_line));
                    }
                }
            }
        }
    }
    let mut s = out.join("\n");
    let _ = writeln!(s);
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normal_forms() {
        let v = |i| mk(Tm::Var(i));
        // (x + 1) + (2·x − 1) = 3·x
        let t = rop(
            ROp::Add,
            &rop(ROp::Add, &v(1), &lit(1)),
            &rop(ROp::Sub, &rop(ROp::Mul, &lit(2), &v(1)), &lit(1)),
        );
        assert!(std::rc::Rc::ptr_eq(
            &norm::norm(&t),
            &rop(ROp::Mul, &lit(3), &v(1))
        ));
        // ¬(a <ᵤ 1) is a ≠ 0
        let c = br(BrOp::Bgeu, &v(2), &lit(1));
        assert!(std::rc::Rc::ptr_eq(
            &norm::norm(&c),
            &bnot(&br(BrOp::Beq, &v(2), &lit(0)))
        ));
    }

    #[test]
    fn a_row_query() {
        // x <ᵤ 4 ⊢ x ≠ 7: one branch, refuted
        let src = "def t : TabN := [([((.br .bltu (.var 1) (.lit 0x4#64)), true)], (.br .beq (.var 1) (.lit 0x7#64)), false)]\n";
        let rows = rows_of(src, &["t".to_string()]).unwrap();
        let q = row_queries(&rows);
        assert!(q.starts_with("row 0 0 1\nbranch "), "{q}");
        let (certs, failed) = nocompiler_logic::integer::certificate::certify(&q).unwrap();
        assert!(failed.is_empty(), "{certs}");
    }
}
