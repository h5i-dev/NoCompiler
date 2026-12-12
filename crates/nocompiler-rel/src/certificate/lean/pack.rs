//! `cert pack`: a replay data file (`cert explore --emit replay` output, completed with its
//! header and `smtCerts`) in the shared form of `NoCompiler.Rel.Symbolic.TermTable`: every term
//! once in a DAG table (`TermTable`, children before parents, numbered in order of first use),
//! paths as lists of term indices, rows, hints, word lists and symbolic sides by index, and the
//! row certificates as indices into a table of distinct ones (`RowCert.ofIds`). The defs keep
//! their names and types. Literal defs a hand proof unfolds (`replayValues`, `replayCert`) stay
//! as they are; `replayCert` may instead name a shared definition. The defs no checker reads
//! (`replayExits`, `replayEndGroups`, …) are left out.
//!
//! Nothing here is trusted: the Lean checkers that read the decoded values hold for every input.

use std::collections::HashMap;
use std::fmt::Write as _;

/// The defs no checker reads.
const UNUSED: &[&str] = &[
    "replayExits",
    "replayEndGroups",
    "replayEndChecks",
    "replayBranchChecks",
    "replayArrayUses",
    "replayCalls",
    "replayJumpEntries",
];

/// The constructors of `Tm` (and `TmNode`), with their argument kinds: `t` a term, `a` an atom
/// (operator, number, word, boolean).
const TM: &[(&str, &str)] = &[
    ("var", "a"),
    ("hv", "aa"),
    ("lit", "a"),
    ("rop", "att"),
    ("rwop", "att"),
    ("uop", "at"),
    ("sh", "ata"),
    ("shw", "ata"),
    ("ld", "att"),
    ("uf", "attt"),
    ("b2w", "t"),
    ("blit", "a"),
    ("br", "att"),
    ("bnot", "t"),
    ("ite", "ttt"),
    ("mvar", "a"),
    ("st", "attt"),
];

/// A parsed Lean value: a bracketed group (`(`, `[`, `{`, `#[`) or an atom; `,` is an atom.
#[derive(Clone, Debug)]
enum N {
    G(&'static str, Vec<N>),
    A(String),
}

fn tokens(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let cs: Vec<char> = s.chars().collect();
    let mut i = 0;
    let flush = |cur: &mut String, out: &mut Vec<String>| {
        if !cur.is_empty() {
            out.push(std::mem::take(cur));
        }
    };
    while i < cs.len() {
        let c = cs[i];
        if c == '#' && cs.get(i + 1) == Some(&'[') && cur.is_empty() {
            out.push("#[".into());
            i += 2;
            continue;
        }
        if c.is_whitespace() {
            flush(&mut cur, &mut out);
        } else if "()[]{},".contains(c) {
            flush(&mut cur, &mut out);
            out.push(c.to_string());
        } else {
            cur.push(c);
        }
        i += 1;
    }
    flush(&mut cur, &mut out);
    out
}

fn parse(toks: &[String]) -> Result<Vec<N>, String> {
    fn group(toks: &[String], i: &mut usize, close: Option<&str>) -> Result<Vec<N>, String> {
        let mut xs = Vec::new();
        while *i < toks.len() {
            let t = toks[*i].as_str();
            *i += 1;
            let (open, cl) = match t {
                "(" => ("(", ")"),
                "[" => ("[", "]"),
                "#[" => ("#[", "]"),
                "{" => ("{", "}"),
                ")" | "]" | "}" => {
                    return if close == Some(t) {
                        Ok(xs)
                    } else {
                        Err(format!("unbalanced `{t}`"))
                    };
                }
                _ => {
                    xs.push(N::A(t.to_string()));
                    continue;
                }
            };
            xs.push(N::G(open, group(toks, i, Some(cl))?));
        }
        match close {
            None => Ok(xs),
            Some(c) => Err(format!("missing `{c}`")),
        }
    }
    group(toks, &mut 0, None)
}

/// The items of a list or tuple: the children split at `,`.
fn items(xs: &[N]) -> Vec<&[N]> {
    if xs.is_empty() {
        return Vec::new();
    }
    xs.split(|n| matches!(n, N::A(a) if a == ",")).collect()
}

fn one(xs: &[N]) -> Result<&N, String> {
    match xs {
        [n] => Ok(n),
        _ => Err(format!("one value expected, got {}", show(xs))),
    }
}

fn show(xs: &[N]) -> String {
    let mut s = String::new();
    for (k, n) in xs.iter().enumerate() {
        if k > 0 && !matches!(n, N::A(a) if a == ",") {
            s.push(' ');
        }
        match n {
            N::A(a) => s.push_str(a),
            N::G(o, ys) => {
                let c = match *o {
                    "(" => ")",
                    "{" => "}",
                    _ => "]",
                };
                let _ = write!(s, "{o}{}{c}", show(ys));
            }
        }
    }
    s
}

fn atom(n: &N) -> Result<&str, String> {
    match n {
        N::A(a) => Ok(a),
        N::G(..) => Err(format!(
            "atom expected, got {}",
            show(std::slice::from_ref(n))
        )),
    }
}

fn list(n: &N) -> Result<Vec<&[N]>, String> {
    match n {
        N::G("[", xs) | N::G("#[", xs) => Ok(items(xs)),
        _ => Err(format!(
            "list expected, got {}",
            show(std::slice::from_ref(n))
        )),
    }
}

fn tuple(n: &N) -> Result<Vec<&[N]>, String> {
    match n {
        N::G("(", xs) => Ok(items(xs)),
        _ => Err(format!(
            "tuple expected, got {}",
            show(std::slice::from_ref(n))
        )),
    }
}

/// Size counts for `--stats`.
#[derive(Default)]
pub struct Stats {
    pub term_uses: usize,
    pub path_uses: usize,
}

/// The tables of one file.
#[derive(Default)]
struct Pool {
    nodes: Vec<String>,
    node_ids: HashMap<String, usize>,
    paths: Vec<String>,
    path_ids: HashMap<String, usize>,
    stats: Stats,
}

impl Pool {
    /// The index of a term (`(.ctor args…)`), its subterms numbered first.
    fn term(&mut self, n: &N) -> Result<usize, String> {
        self.stats.term_uses += 1;
        let N::G("(", xs) = n else {
            return Err(format!(
                "term expected, got {}",
                show(std::slice::from_ref(n))
            ));
        };
        // `((t : Tm))`: an ascribed term
        if let [N::G("(", _), N::A(c), N::A(ty)] = &xs[..] {
            if c == ":" && ty == "Tm" {
                return self.term(&xs[0]);
            }
        }
        if let [inner @ N::G("(", _)] = &xs[..] {
            return self.term(inner);
        }
        let ctor = match xs.first() {
            Some(N::A(a)) if a.starts_with('.') => &a[1..],
            _ => return Err(format!("term expected, got ({})", show(xs))),
        };
        let kinds = TM
            .iter()
            .find(|(c, _)| *c == ctor)
            .map(|(_, k)| *k)
            .ok_or_else(|| format!("unknown term constructor .{ctor}"))?;
        let args = &xs[1..];
        if args.len() != kinds.len() {
            return Err(format!(
                "({}): {} arguments expected",
                show(xs),
                kinds.len()
            ));
        }
        let mut node = format!(".{ctor}");
        for (a, k) in args.iter().zip(kinds.chars()) {
            if k == 't' {
                let i = self.term(a)?;
                let _ = write!(node, " {i}");
            } else {
                let _ = write!(node, " {}", atom(a)?);
            }
        }
        Ok(self.intern_node(node))
    }

    fn intern_node(&mut self, node: String) -> usize {
        if let Some(&i) = self.node_ids.get(&node) {
            return i;
        }
        let i = self.nodes.len();
        self.node_ids.insert(node.clone(), i);
        self.nodes.push(node);
        i
    }

    /// The index of a path (`[(t, b), …]`).
    fn path(&mut self, n: &N) -> Result<usize, String> {
        self.stats.path_uses += 1;
        let mut lits = Vec::new();
        for it in list(n)? {
            let [t, b] = &tuple(one(it)?)?[..] else {
                return Err(format!("path literal expected, got {}", show(it)));
            };
            let t = self.term(one(t)?)?;
            lits.push(format!("({t}, {})", atom(one(b)?)?));
        }
        let key = format!("[{}]", lits.join(", "));
        if let Some(&i) = self.path_ids.get(&key) {
            return Ok(i);
        }
        let i = self.paths.len();
        self.path_ids.insert(key.clone(), i);
        self.paths.push(key);
        Ok(i)
    }

    /// A table row `(path, t, b)` as `(path, t, b)` by index.
    fn row(&mut self, n: &N) -> Result<String, String> {
        let [p, t, b] = &tuple(n)?[..] else {
            return Err(format!(
                "row expected, got {}",
                show(std::slice::from_ref(n))
            ));
        };
        let p = self.path(one(p)?)?;
        let t = self.term(one(t)?)?;
        Ok(format!("({p}, {t}, {})", atom(one(b)?)?))
    }

    fn tab_n(&mut self, n: &N) -> Result<String, String> {
        let rows = list(n)?
            .into_iter()
            .map(|r| self.row(one(r)?))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(format!("[{}]", rows.join(", ")))
    }

    fn tms(&mut self, n: &N) -> Result<String, String> {
        let ids = list(n)?
            .into_iter()
            .map(|t| self.term(one(t)?).map(|i| i.to_string()))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(format!("[{}]", ids.join(", ")))
    }

    /// `[({ lem := .L, args := [t, …] }, row), …]`.
    fn hints(&mut self, n: &N) -> Result<String, String> {
        let mut out = Vec::new();
        for it in list(n)? {
            let [h, r] = &tuple(one(it)?)?[..] else {
                return Err(format!("hinted row expected, got {}", show(it)));
            };
            let N::G("{", fields) = one(h)? else {
                return Err(format!("hint expected, got {}", show(h)));
            };
            let (mut lem, mut args) = (None, None);
            for f in items(fields) {
                match f {
                    [N::A(k), N::A(eq), v @ ..] if eq == ":=" => match k.as_str() {
                        "lem" => lem = Some(show(v)),
                        "args" => args = Some(self.tms(one(v)?)?),
                        _ => return Err(format!("hint field {k}")),
                    },
                    _ => return Err(format!("hint field expected, got {}", show(f))),
                }
            }
            let lem = lem.ok_or("hint without lem")?;
            let args = args.ok_or("hint without args")?;
            out.push(format!("({lem}, {args}, {})", self.row(one(r)?)?));
        }
        Ok(format!("[{}]", out.join(", ")))
    }

    /// `[(pc, tabN), …]`.
    fn by_pc(&mut self, n: &N) -> Result<String, String> {
        let mut out = Vec::new();
        for it in list(n)? {
            let [pc, t] = &tuple(one(it)?)?[..] else {
                return Err(format!("(pc, table) expected, got {}", show(it)));
            };
            out.push(format!("({}, {})", show(pc), self.tab_n(one(t)?)?));
        }
        Ok(format!("[{}]", out.join(", ")))
    }

    /// `[(k, { pc := some PC, regs := fun r => (#[t, …] : Array Tm)[r]?.getD (.var r),
    /// mem := t }, (path : Path).map normLit), …]`.
    fn entries(&mut self, n: &N) -> Result<String, String> {
        let mut out = Vec::new();
        for it in list(n)? {
            let [k, side, path] = &tuple(one(it)?)?[..] else {
                return Err(format!("entry expected, got {}", show(it)));
            };
            let N::G("{", fields) = one(side)? else {
                return Err(format!("side expected, got {}", show(side)));
            };
            let (mut pc, mut regs, mut mem) = (None, None, None);
            for f in items(fields) {
                match f {
                    [N::A(k), N::A(eq), v @ ..] if eq == ":=" => match k.as_str() {
                        "pc" => pc = Some(show(v)),
                        "regs" => {
                            // fun r => (#[…] : Array Tm)[r]?.getD (.var r)
                            let arr = v
                                .iter()
                                .find_map(|x| match x {
                                    N::G("(", ys) => match ys.first() {
                                        Some(N::G("#[", _)) => Some(&ys[0]),
                                        _ => None,
                                    },
                                    _ => None,
                                })
                                .ok_or("regs: no array")?;
                            let rest = show(&v[v.len().saturating_sub(3)..]);
                            if rest != "[r] ?.getD (.var r)" {
                                return Err(format!("regs: unexpected default `{rest}`"));
                            }
                            let ids = list(arr)?
                                .into_iter()
                                .map(|t| self.term(one(t)?).map(|i| i.to_string()))
                                .collect::<Result<Vec<_>, _>>()?;
                            regs = Some(format!("#[{}]", ids.join(", ")));
                        }
                        "mem" => mem = Some(self.term(one(v)?)?),
                        _ => return Err(format!("side field {k}")),
                    },
                    _ => return Err(format!("side field expected, got {}", show(f))),
                }
            }
            let (pc, regs, mem) = (
                pc.ok_or("side without pc")?,
                regs.ok_or("side without regs")?,
                mem.ok_or("side without mem")?,
            );
            // (path : Path).map normLit
            let p = match path {
                [N::G("(", ys), N::A(m), N::A(f)] if m == ".map" && f == "normLit" => match &ys[..]
                {
                    [p, N::A(c), N::A(ty)] if c == ":" && ty == "Path" => self.path(p)?,
                    _ => return Err(format!("entry path expected, got {}", show(path))),
                },
                _ => return Err(format!("entry path expected, got {}", show(path))),
            };
            out.push(format!("({}, {pc}, {regs}, {mem}, {p})", show(k)));
        }
        Ok(format!("[{}]", out.join(", ")))
    }
}

/// One `def NAME : TYPE := BODY` of the input, with its text.
struct Def {
    name: String,
    ty: String,
    body: String,
}

/// The input: what comes before the first `def`, the defs, and what follows the last one
/// (`end …`).
fn split_defs(src: &str) -> (String, Vec<Def>, String) {
    let mut head = String::new();
    let mut defs: Vec<Def> = Vec::new();
    let mut tail = String::new();
    for line in src.split_inclusive('\n') {
        if let Some(rest) = line.strip_prefix("def ") {
            let (name, rest) = rest.split_once(' ').unwrap_or((rest.trim_end(), ""));
            let (ty, body) = match rest.split_once(":=") {
                Some((ty, body)) => (ty.trim().trim_start_matches(':').trim(), body),
                None => (rest.trim(), ""),
            };
            defs.push(Def {
                name: name.to_string(),
                ty: ty.to_string(),
                body: body.to_string(),
            });
        } else if line.starts_with("end ") || !tail.is_empty() {
            tail.push_str(line);
        } else if let Some(d) = defs.last_mut() {
            d.body.push_str(line);
        } else {
            head.push_str(line);
        }
    }
    (head, defs, tail)
}

/// Options of the packed output.
pub struct PackOptions {
    /// `replayCert` names this shared definition (and the header imports `cert_module`).
    pub cert_def: Option<String>,
    pub cert_module: Option<String>,
}

/// The packed file and its counts.
pub fn pack(src: &str, opts: &PackOptions) -> Result<(String, String), String> {
    let (mut head, defs, tail) = split_defs(src);
    let mut pool = Pool::default();
    let mut certs: Vec<String> = Vec::new();
    let mut cert_ids: HashMap<String, usize> = HashMap::new();
    let mut out_defs: Vec<String> = Vec::new();
    let mut cert_uses = 0;
    // `dataValid`'s conjuncts after `pool.valid`: each index list in range
    let mut checks: Vec<String> = Vec::new();
    for d in &defs {
        if UNUSED.contains(&d.name.as_str()) {
            continue;
        }
        let body = d.body.trim();
        if d.name == "replayGapRows" && body == "[]" {
            continue;
        }
        let parsed = || -> Result<N, String> {
            let ns = parse(&tokens(body))?;
            one(&ns).cloned().map_err(|e| format!("{}: {e}", d.name))
        };
        let ctx = |e: String| format!("{}: {e}", d.name);
        let ids = format!("{}Ids", d.name);
        // an index list `ids : ty`, the definition from it, and its range check
        let mut indexed = |ty: &str, body: String, def: String, check: String| {
            out_defs.push(format!("def {ids} : {ty} := {body}\n"));
            checks.push(check);
            def
        };
        let new_body = match (d.name.as_str(), d.ty.as_str()) {
            ("replayCert", _) if opts.cert_def.is_some() => opts.cert_def.clone().unwrap(),
            (_, "TabN") => indexed(
                "List RowIds",
                pool.tab_n(&parsed()?).map_err(ctx)?,
                format!("pool.tabN {ids}"),
                format!("pool.rowsOk {ids}"),
            ),
            (_, "List (Hint × (Path × Tm × Bool))") => indexed(
                "List (NLemma × List Nat × RowIds)",
                pool.hints(&parsed()?).map_err(ctx)?,
                format!("pool.hints {ids}"),
                format!("pool.hintsOk {ids}"),
            ),
            (_, "List (Word × TabN)") => indexed(
                "List (Word × List RowIds)",
                pool.by_pc(&parsed()?).map_err(ctx)?,
                format!("{ids}.map fun (pc, rows) => (pc, pool.tabN rows)"),
                format!("({ids}.all fun (_, rows) => pool.rowsOk rows)"),
            ),
            (_, "List Tm") if d.name != "replayValues" => indexed(
                "List Nat",
                pool.tms(&parsed()?).map_err(ctx)?,
                format!("pool.tms {ids}"),
                format!("pool.idsOk {ids}"),
            ),
            (_, t) if t.starts_with("List (Nat × NoCompiler.Rel.Side × Path)") => indexed(
                "List (Nat × Option Word × Array Nat × Nat × Nat)",
                pool.entries(&parsed()?).map_err(ctx)?,
                format!(
                    "{ids}.map fun (k, pc, regs, mem, p) => (k, pool.side pc regs mem, (pool.path p).map normLit)"
                ),
                format!(
                    "({ids}.all fun (_, _, regs, mem, p) => pool.sideOk regs mem && decide (p < pool.paths.size))"
                ),
            ),
            ("smtCerts", _) => {
                let mut ids = Vec::new();
                for it in list(&parsed()?).map_err(ctx)? {
                    cert_uses += 1;
                    match it {
                        [N::A(n)] if n == "none" => ids.push("none".to_string()),
                        [N::A(s), c] if s == "some" => {
                            let key = show(std::slice::from_ref(c));
                            let next = certs.len();
                            let i = *cert_ids.entry(key.clone()).or_insert(next);
                            if i == next {
                                certs.push(key);
                            }
                            ids.push(format!("some {i}"));
                        }
                        _ => return Err(format!("smtCerts: unexpected item {}", show(it))),
                    }
                }
                out_defs.push(format!(
                    "def smtCertTable : Array RowCert := #[{}]\n",
                    certs.join(", ")
                ));
                out_defs.push(format!(
                    "def smtCertsIds : List (Option Nat) := [{}]\n",
                    ids.join(", ")
                ));
                checks.push("RowCert.idsOk smtCertTable smtCertsIds".into());
                "RowCert.ofIds smtCertTable smtCertsIds".into()
            }
            _ => {
                out_defs.push(if d.ty.is_empty() {
                    format!("def {} :={}", d.name, d.body)
                } else {
                    format!("def {} : {} :={}", d.name, d.ty, d.body)
                });
                continue;
            }
        };
        out_defs.push(if d.ty.is_empty() {
            format!("def {} := {new_body}\n", d.name)
        } else {
            format!("def {} : {} := {new_body}\n", d.name, d.ty)
        });
    }
    let import = "import NoCompiler.Rel.Symbolic.TermTable\n";
    let mut imports = String::from(import);
    if let Some(m) = &opts.cert_module {
        imports.push_str(&format!("import {m}\n"));
    }
    if let Some(at) = head.find("import ") {
        head.insert_str(at, &imports);
    } else {
        head.insert_str(0, &imports);
    }
    let nodes = pool
        .nodes
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .join(", ");
    let paths = pool.paths.join(", ");
    let mut out = head;
    let _ = writeln!(out, "def pool : Pool := Pool.ofTable #[{nodes}] #[{paths}]");
    for d in out_defs {
        out.push_str(&d);
    }
    // the indices are in range and the table well formed (Lean `Pool.checked`)
    let _ = writeln!(
        out,
        "def dataValid : Bool := {}",
        std::iter::once("pool.valid".to_string())
            .chain(checks)
            .collect::<Vec<_>>()
            .join(" && ")
    );
    out.push_str(&tail);
    let stats = format!(
        "terms: {} uses, {} distinct; paths: {} uses, {} distinct; certificates: {} uses, {} distinct; bytes: {} -> {}\n",
        pool.stats.term_uses,
        pool.nodes.len(),
        pool.stats.path_uses,
        pool.paths.len(),
        cert_uses,
        certs.len(),
        src.len(),
        out.len()
    );
    Ok((out, stats))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn terms_are_shared_and_children_come_first() {
        let src = "import X\nnamespace A\ndef replayFacts : TabN := [([((.br .beq (.var 32) (.lit 0x0#64)), true)], (.br .beq (.var 32) (.lit 0x0#64)), true)]\ndef replayExits : List Word := [0x1#64]\ndef replayValues : List Tm := [(.var 1)]\ndef smtCerts : List (Option RowCert) := [some (false, [[.hyp 0]]), none, some (false, [[.hyp 0]])]\nend A\n";
        let (out, _) = pack(
            src,
            &PackOptions {
                cert_def: None,
                cert_module: None,
            },
        )
        .unwrap();
        assert!(out.contains(
            "def pool : Pool := Pool.ofTable #[.var 32, .lit 0x0#64, .br .beq 0 1] #[[(2, true)]]"
        ));
        assert!(out.contains("def replayFactsIds : List RowIds := [(0, 2, true)]"));
        assert!(out.contains("def replayFacts : TabN := pool.tabN replayFactsIds"));
        assert!(out.contains(
            "def dataValid : Bool := pool.valid && pool.rowsOk replayFactsIds && RowCert.idsOk smtCertTable smtCertsIds"
        ));
        assert!(!out.contains("replayExits"));
        assert!(out.contains("def replayValues : List Tm := [(.var 1)]"));
        assert!(out.contains("def smtCertTable : Array RowCert := #[(false, [[.hyp 0]])]"));
        assert!(out.contains("def smtCertsIds : List (Option Nat) := [some 0, none, some 0]"));
        assert!(out.contains("RowCert.ofIds smtCertTable smtCertsIds"));
        assert!(out.starts_with("import NoCompiler.Rel.Symbolic.TermTable\nimport X\n"));
        assert!(out.ends_with("end A\n"));
    }
}
