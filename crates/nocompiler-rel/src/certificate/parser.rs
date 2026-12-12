//! Certificate text to trees and to the Lean `Cert` term ([`parse_certificate`]).

use crate::certificate::*;

pub(in crate::certificate) fn expr_tokens(s: &str) -> Result<Vec<String>, String> {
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

pub(in crate::certificate) struct ExprParser<'a> {
    pub(in crate::certificate) toks: Vec<String>,
    pub(in crate::certificate) i: usize,
    pub(in crate::certificate) names: &'a BTreeMap<String, u64>,
    pub(in crate::certificate) isa: Target,
}

pub(in crate::certificate) fn is_num(t: &str) -> bool {
    (t.starts_with("0x") && t.len() > 2 && t[2..].chars().all(|c| c.is_ascii_hexdigit()))
        || (!t.is_empty() && t.chars().all(|c| c.is_ascii_digit()))
}

pub(in crate::certificate) fn num(t: &str) -> Result<u128, String> {
    if let Some(h) = t.strip_prefix("0x") {
        u128::from_str_radix(h, 16).map_err(|e| e.to_string())
    } else {
        t.parse::<u128>().map_err(|e| e.to_string())
    }
}

impl<'a> ExprParser<'a> {
    pub(in crate::certificate) fn peek(&self) -> Option<&str> {
        self.toks.get(self.i).map(|s| s.as_str())
    }
    pub(in crate::certificate) fn take(&mut self, t: Option<&str>) -> Result<String, String> {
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
    pub(in crate::certificate) fn parse(&mut self) -> Result<T, String> {
        let e = self.orx()?;
        if let Some(p) = self.peek() {
            return Err(format!("unexpected {p}"));
        }
        Ok(e)
    }
    pub(in crate::certificate) fn orx(&mut self) -> Result<T, String> {
        let mut a = self.andx()?;
        while self.peek() == Some("||") {
            self.take(None)?;
            a = T::Ite(b(a), b(T::Blit(true)), b(self.andx()?));
        }
        Ok(a)
    }
    pub(in crate::certificate) fn andx(&mut self) -> Result<T, String> {
        let mut a = self.notx()?;
        while self.peek() == Some("&&") {
            self.take(None)?;
            let r = self.notx()?;
            a = T::Ite(b(a), b(r), b(T::Blit(false)));
        }
        Ok(a)
    }
    pub(in crate::certificate) fn notx(&mut self) -> Result<T, String> {
        if self.peek() == Some("!") {
            self.take(None)?;
            return Ok(T::Bnot(b(self.notx()?)));
        }
        self.cmp()
    }
    pub(in crate::certificate) fn cmp(&mut self) -> Result<T, String> {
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
    pub(in crate::certificate) fn binl(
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
    pub(in crate::certificate) fn bor(&mut self) -> Result<T, String> {
        self.binl(Self::bxor, &[("|", "or")])
    }
    pub(in crate::certificate) fn bxor(&mut self) -> Result<T, String> {
        self.binl(Self::band, &[("^", "xor")])
    }
    pub(in crate::certificate) fn band(&mut self) -> Result<T, String> {
        self.binl(Self::add, &[("&", "and")])
    }
    pub(in crate::certificate) fn add(&mut self) -> Result<T, String> {
        self.binl(Self::mul, &[("+", "add"), ("-", "sub")])
    }
    pub(in crate::certificate) fn mul(&mut self) -> Result<T, String> {
        self.binl(Self::unary, &[("*", "mul")])
    }
    pub(in crate::certificate) fn unary(&mut self) -> Result<T, String> {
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
    pub(in crate::certificate) fn atom(&mut self) -> Result<T, String> {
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
            let r = self
                .isa
                .regidx(&t[2..])
                .ok_or(format!("unknown register {}", &t[2..]))?;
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
        if let Some(r) = self.isa.regidx(&t) {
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

pub(in crate::certificate) fn call(f: &str, a: Vec<T>) -> Result<T, String> {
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

pub fn parse_expr(s: &str, names: &BTreeMap<String, u64>, isa: Target) -> Result<T, String> {
    ExprParser {
        isa,
        toks: expr_tokens(s)?,
        i: 0,
        names,
    }
    .parse()
}

/// A program point written as a hex address, a label, or label+offset.
pub(in crate::certificate) fn resolve_point(
    tok: &str,
    labels: Option<&Labels>,
) -> Result<u64, String> {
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

pub(in crate::certificate) fn save_names(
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

pub(in crate::certificate) fn side_ix(h: &str) -> usize {
    usize::from(h == "R")
}

/// The entry facts of `sep A, LA, B, LB`: `[A, A+LA)` and `[B, B+LB)` neither wrap nor overlap.
/// Both no-wrap conditions are needed (the checker's disjointness query, `disjP` in
/// `Rel/Certificate.lean`, asks that the accessed range's last byte does not wrap either). They
/// are separate facts, so that the only disjunction is the order of the two ranges: the query
/// splits on a path's disjunctions up to a small depth.
/// The comma-separated parts of `rest`, commas inside parentheses kept.
pub(in crate::certificate) fn top_commas(rest: &str) -> Vec<&str> {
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

pub(in crate::certificate) fn sep_facts(rest: &str) -> Result<[String; 3], String> {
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

/// The bound condition of a lemma's two constants (`NLemma.bounds`, `NLemma.bounds31`).
pub(in crate::certificate) fn bounds_ok(name: &str, x: u64, y: u64) -> bool {
    let (x, y) = (x as u128, y as u128);
    match name {
        "addwExact" => x + y < 1 << 31,
        "mulwExact" => x * y < 1 << 31,
        _ => x * y < 1 << 64,
    }
}

/// A hint: `use NAME t1, t2, …` (a lemma of `LEMMAS` and its terms).
pub(in crate::certificate) fn use_hint(
    rest: &str,
    names: &BTreeMap<String, u64>,
    isa: Target,
) -> Result<(String, Vec<T>), String> {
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
        .map(|a| parse_expr(a, names, isa))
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

/// Certificate text as the Lean `Cert` term only ([`parse_certificate`]).
pub fn parse_certificate_lean(
    isa: Target,
    src: &str,
    outs: Option<Vec<u64>>,
    zone: Option<u64>,
    labels_l: Option<&Labels>,
    labels_r: Option<&Labels>,
) -> Result<String, String> {
    parse_certificate(src, isa, outs, zone, labels_l, labels_r).map(|c| c.cert)
}

/// Certificate text (registers named as on `isa`) as the Lean `Cert` term, its `reorder`
/// blocks and its `sum` blocks. `outs`/`zone` are the defaults when the text has none.
pub fn parse_certificate(
    src: &str,
    isa: Target,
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
            let expr = |s: &str, names: &BTreeMap<String, u64>| parse_expr(s, names, isa);
            match head {
                "outs" => {
                    c_outs = Some(
                        w[1..]
                            .iter()
                            .map(|r| isa.regidx(r).ok_or(format!("unknown register {r}")))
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
                    lemmas.push(use_hint(rest, &names, isa)?);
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
                            if isa.regidx(v).is_some() {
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
                                sb.free[i]
                                    .push(isa.regidx(r).ok_or(format!("unknown register {r}"))?);
                            }
                        } else {
                            let (r, e) = rest.split_once('=').ok_or("REG = EXPR")?;
                            let r = isa
                                .regidx(r.trim())
                                .ok_or(format!("unknown register {}", r.trim()))?;
                            sb.regs[i].push((r, expr(e, &names)?));
                        }
                    }
                    "fact" => sb.facts.push(expr(rest, &names)?),
                    // registers the loop does not change: each a fixed variable, the same at
                    // the head and the exit
                    "keep" => {
                        for r in &w[1..] {
                            let r = isa.regidx(r).ok_or(format!("unknown register {r}"))?;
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
                            if isa.regidx(v).is_some() {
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
                        if isa.regidx(v).is_some() || names.contains_key(*v) {
                            return Err(format!("{v} is already a name"));
                        }
                        let r = isa.regidx(r).ok_or(format!("unknown register {r}"))?;
                        names.insert(v.to_string(), r);
                    }
                    "block" => ro.block = true,
                    "bind" => {
                        let (r, e) = rest.split_once('=').ok_or("bind REG = EXPR")?;
                        let i = *names
                            .get(r.trim())
                            .filter(|i| **i < 32)
                            .or(isa.regidx(r.trim()).as_ref())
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
                            if isa.regidx(v).is_some() || names.contains_key(*v) {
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
                                    sc.free.push(
                                        isa.regidx(r).ok_or(format!("unknown register {r}"))?,
                                    );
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
                                let r = isa
                                    .regidx(r.trim())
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
                                .push(isa.regidx(r).ok_or(format!("unknown register {r}"))?);
                        }
                    }
                    "L" | "R" => {
                        let (r, e) = rest.split_once('=').ok_or("REG = EXPR")?;
                        let r = isa
                            .regidx(r.trim())
                            .ok_or(format!("unknown register {}", r.trim()))?;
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
                        if isa.regidx(v).is_some() {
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
                            .push(isa.regidx(r).ok_or(format!("unknown register {r}"))?);
                    }
                }
                "L" | "R" => {
                    let (r, e) = rest.split_once('=').ok_or("REG = EXPR")?;
                    let r = isa
                        .regidx(r.trim())
                        .ok_or(format!("unknown register {}", r.trim()))?;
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
