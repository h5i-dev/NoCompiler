//! Trees and Lean certificates as certificate text.

use crate::certificate::*;

pub(in crate::certificate) fn lit_text(w: u64) -> String {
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

pub(in crate::certificate) fn var_text(
    isa: Target,
    i: u64,
    names: &BTreeMap<u64, String>,
) -> String {
    if i < 32 {
        return isa.regname(i as usize).into();
    }
    names.get(&i).cloned().unwrap_or(format!("v{i}"))
}

pub(in crate::certificate) fn infix(op: &str) -> Option<&'static str> {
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

pub(in crate::certificate) fn prec_of(op: &str) -> u32 {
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

pub(in crate::certificate) fn cmp_of(op: &str) -> &'static str {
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
pub(in crate::certificate) fn neg_small(t: &T) -> Option<u64> {
    match t {
        T::Lit(w) if *w >= 1 << 63 && M64 - (*w as i128) <= 1 << 32 => {
            Some((M64 - *w as i128) as u64)
        }
        _ => None,
    }
}

/// `t` as RISC-V certificate text (`text_in` for another ISA).
pub fn text(t: &T, names: &BTreeMap<u64, String>, prec: u32) -> String {
    text_in(Target::Riscv64, t, names, prec)
}

/// `t` as certificate text with `isa`'s register names.
pub fn text_in(isa: Target, t: &T, names: &BTreeMap<u64, String>, prec: u32) -> String {
    let wrap = |s: String, p: u32| if p < prec { format!("({s})") } else { s };
    let tx = |u: &T, p: u32| text_in(isa, u, names, p);
    match t {
        T::Var(i) => var_text(isa, *i, names),
        T::Hv(side, r) => format!(
            "{}{}",
            if *side { "R." } else { "L." },
            isa.regname(*r as usize)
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

/// A program point: its label when it has one, else the address.
pub(in crate::certificate) fn point_text(pc: u64, labels: Option<&Labels>) -> String {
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

/// A Lean `Cert` term (as `Cert.toLean` prints it) as certificate text with `isa`'s register
/// names. The table is left out.
pub fn format_certificate(
    s: &str,
    isa: Target,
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
                .map(|r| isa.regname(r as usize).to_string())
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
                .map(|r| isa.regname(r as usize))
                .collect();
            if !free.is_empty() {
                out.push(format!("  {side} free {}", free.join(" ")));
            }
            for (r, e) in &regs {
                if *e != T::Var(*r) {
                    out.push(format!(
                        "  {side} {} = {}",
                        isa.regname(*r as usize),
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
