//! Lean terms (as `Cert.toLean` prints them) back to trees.

use crate::certificate::*;

/// A value of the Lean subset `Cert.toLean` prints.
#[derive(Clone, Debug, PartialEq)]
pub enum LVal {
    Rec(Vec<(String, LVal)>),
    List(Vec<LVal>),
    Tuple(Vec<LVal>),
    Tm(String, Vec<LVal>),
    Int(i128),
    Bool(bool),
    Name(String),
}

impl LVal {
    pub(in crate::certificate) fn get(&self, k: &str) -> Option<&LVal> {
        match self {
            LVal::Rec(kv) => kv.iter().find(|(n, _)| n == k).map(|(_, v)| v),
            _ => None,
        }
    }
    pub(in crate::certificate) fn int(&self) -> Result<i128, String> {
        match self {
            LVal::Int(i) => Ok(*i),
            v => Err(format!("integer expected, got {v:?}")),
        }
    }
    pub(in crate::certificate) fn list(&self) -> &[LVal] {
        match self {
            LVal::List(xs) | LVal::Tuple(xs) => xs,
            _ => &[],
        }
    }
    pub(in crate::certificate) fn name(&self) -> Result<&str, String> {
        match self {
            LVal::Name(n) => Ok(n),
            v => Err(format!("name expected, got {v:?}")),
        }
    }
    pub(in crate::certificate) fn boolean(&self) -> Option<bool> {
        match self {
            LVal::Bool(b) => Some(*b),
            _ => None,
        }
    }
}

pub(in crate::certificate) fn lean_tokens(s: &str) -> Vec<String> {
    let c: Vec<char> = s.chars().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < c.len() {
        let ch = c[i];
        if ch == '0' && i + 1 < c.len() && c[i + 1] == 'x' {
            let mut j = i + 2;
            while j < c.len() && c[j].is_ascii_hexdigit() {
                j += 1;
            }
            if j + 2 < c.len() && c[j] == '#' && c[j + 1] == '6' && c[j + 2] == '4' {
                out.push(c[i..j + 3].iter().collect());
                i = j + 3;
                continue;
            }
        }
        if ch == ':' && i + 1 < c.len() && c[i + 1] == '=' {
            out.push(":=".into());
            i += 2;
            continue;
        }
        if "{}[](),:".contains(ch) {
            out.push(ch.to_string());
            i += 1;
            continue;
        }
        if ch.is_ascii_alphabetic() || ch == '_' || ch == '.' {
            let mut j = i + 1;
            while j < c.len()
                && (c[j].is_ascii_alphanumeric() || c[j] == '_' || c[j] == '.' || c[j] == '\'')
            {
                j += 1;
            }
            out.push(c[i..j].iter().collect());
            i = j;
            continue;
        }
        if ch.is_ascii_digit() || (ch == '-' && i + 1 < c.len() && c[i + 1].is_ascii_digit()) {
            let mut j = i + 1;
            while j < c.len() && c[j].is_ascii_digit() {
                j += 1;
            }
            out.push(c[i..j].iter().collect());
            i = j;
            continue;
        }
        i += 1; // anything else (spaces …) is skipped
    }
    out
}

pub(in crate::certificate) struct LeanParser {
    pub(in crate::certificate) toks: Vec<String>,
    pub(in crate::certificate) i: usize,
}

impl LeanParser {
    pub(in crate::certificate) fn new(s: &str) -> Self {
        LeanParser {
            toks: lean_tokens(s),
            i: 0,
        }
    }
    pub(in crate::certificate) fn peek(&self) -> Option<&str> {
        self.toks.get(self.i).map(|s| s.as_str())
    }
    pub(in crate::certificate) fn take(&mut self, t: Option<&str>) -> Result<String, String> {
        let tok = self.toks.get(self.i).cloned().ok_or("unexpected end")?;
        if let Some(t) = t {
            if tok != t {
                return Err(format!("expected {t}, got {tok}"));
            }
        }
        self.i += 1;
        Ok(tok)
    }
    pub(in crate::certificate) fn value(&mut self) -> Result<LVal, String> {
        let t = self.peek().ok_or("unexpected end")?.to_string();
        match t.as_str() {
            "some" => {
                self.take(Some("some"))?;
                Ok(LVal::Tm("some".into(), vec![self.value()?]))
            }
            "{" => {
                self.take(Some("{"))?;
                let mut rec = Vec::new();
                while self.peek() != Some("}") {
                    let k = self.take(None)?;
                    self.take(Some(":="))?;
                    let v = self.value()?;
                    rec.push((k, v));
                    if self.peek() == Some(",") {
                        self.take(Some(","))?;
                    }
                }
                self.take(Some("}"))?;
                Ok(LVal::Rec(rec))
            }
            "[" => {
                self.take(Some("["))?;
                let mut xs = Vec::new();
                while self.peek() != Some("]") {
                    xs.push(self.value()?);
                    if self.peek() == Some(",") {
                        self.take(Some(","))?;
                    }
                }
                self.take(Some("]"))?;
                Ok(LVal::List(xs))
            }
            "(" => {
                self.take(Some("("))?;
                if self.peek().is_some_and(|p| p.starts_with('.')) {
                    let name = self.take(None)?[1..].to_string();
                    let mut args = Vec::new();
                    while self.peek() != Some(")") {
                        args.push(self.value()?);
                    }
                    self.take(Some(")"))?;
                    return Ok(LVal::Tm(name, args));
                }
                let mut xs = Vec::new();
                let mut ascribed = false;
                while self.peek() != Some(")") {
                    xs.push(self.value()?);
                    // a type ascription `(x : T)` (as `to-lean` writes them): the value alone
                    if self.peek() == Some(":") {
                        self.take(Some(":"))?;
                        while !matches!(self.peek(), Some(")") | Some(",") | None) {
                            self.take(None)?;
                        }
                        ascribed = true;
                    }
                    if self.peek() == Some(",") {
                        self.take(Some(","))?;
                    }
                }
                self.take(Some(")"))?;
                if ascribed && xs.len() == 1 {
                    return Ok(xs.pop().unwrap_or(LVal::Tuple(vec![])));
                }
                Ok(LVal::Tuple(xs))
            }
            _ => {
                self.take(None)?;
                if let Some(h) = t.strip_suffix("#64") {
                    return Ok(LVal::Int(
                        i128::from_str_radix(&h[2..], 16).map_err(|e| e.to_string())?,
                    ));
                }
                if t == "true" || t == "false" {
                    return Ok(LVal::Bool(t == "true"));
                }
                if let Ok(i) = t.parse::<i128>() {
                    return Ok(LVal::Int(i));
                }
                Ok(LVal::Name(t.rsplit('.').next().unwrap_or(&t).to_string())) // NoCompiler.ROp.add -> add
            }
        }
    }
}

pub(in crate::certificate) const M64: i128 = 1 << 64;

pub(in crate::certificate) fn wrap64(i: i128) -> u64 {
    i.rem_euclid(M64) as u64
}

/// A parsed Lean term as a tree.
pub(in crate::certificate) fn tm_raw(v: &LVal) -> Result<T, String> {
    let LVal::Tm(name, a) = v else {
        return Err(format!("a term expected, got {v:?}"));
    };
    let arg = |k: usize| a.get(k).ok_or(format!("{name}: missing argument"));
    let sub = |k: usize| -> Result<Box<T>, String> { Ok(b(tm_raw(arg(k)?)?)) };
    let n = |k: usize| -> Result<String, String> { Ok(arg(k)?.name()?.to_string()) };
    Ok(match name.as_str() {
        "var" => T::Var(arg(0)?.int()? as u64),
        "hv" => T::Hv(arg(0)?.boolean().ok_or("hv: side")?, arg(1)?.int()? as u64),
        "lit" => T::Lit(wrap64(arg(0)?.int()?)),
        "blit" => T::Blit(arg(0)?.boolean().ok_or("blit: bool")?),
        "mvar" => T::Mvar(arg(0)?.int()? as u64),
        "rop" => T::Rop(n(0)?, sub(1)?, sub(2)?),
        "rwop" => T::Rwop(n(0)?, sub(1)?, sub(2)?),
        "br" => T::Br(n(0)?, sub(1)?, sub(2)?),
        "uop" => T::Uop(n(0)?, sub(1)?),
        "sh" => T::Sh(n(0)?, sub(1)?, arg(2)?.int()? as u64),
        "shw" => T::Shw(n(0)?, sub(1)?, arg(2)?.int()? as u64),
        "ld" => T::Ld(n(0)?, sub(1)?, sub(2)?),
        "b2w" => T::B2w(sub(0)?),
        "bnot" => T::Bnot(sub(0)?),
        "ite" => T::Ite(sub(0)?, sub(1)?, sub(2)?),
        "st" => T::St(arg(0)?.int()? as u64, sub(1)?, sub(2)?, sub(3)?),
        "uf" => T::Uf(arg(0)?.int()? as u64, sub(1)?, sub(2)?, sub(3)?),
        _ => return Err(format!("unknown term constructor {name}")),
    })
}

/// Cosmetic: drop `0 +` and `1 *` (the checker normalises anyway).
pub(in crate::certificate) fn tidy(t: T) -> T {
    let t = match t {
        T::Rop(o, x, y) => T::Rop(o, b(tidy(*x)), b(tidy(*y))),
        T::Rwop(o, x, y) => T::Rwop(o, b(tidy(*x)), b(tidy(*y))),
        T::Br(o, x, y) => T::Br(o, b(tidy(*x)), b(tidy(*y))),
        T::Uop(o, x) => T::Uop(o, b(tidy(*x))),
        T::Sh(o, x, n) => T::Sh(o, b(tidy(*x)), n),
        T::Shw(o, x, n) => T::Shw(o, b(tidy(*x)), n),
        T::Ld(o, m, a) => T::Ld(o, b(tidy(*m)), b(tidy(*a))),
        T::B2w(c) => T::B2w(b(tidy(*c))),
        T::Bnot(c) => T::Bnot(b(tidy(*c))),
        T::Ite(c, x, y) => T::Ite(b(tidy(*c)), b(tidy(*x)), b(tidy(*y))),
        T::St(w, m, a, v) => T::St(w, b(tidy(*m)), b(tidy(*a)), b(tidy(*v))),
        T::Uf(k, x, y, z) => T::Uf(k, b(tidy(*x)), b(tidy(*y)), b(tidy(*z))),
        t => t,
    };
    match t {
        T::Rop(o, x, y) if o == "add" && *x == T::Lit(0) => *y,
        T::Rop(o, x, y) if o == "add" && *y == T::Lit(0) => *x,
        T::Rop(o, x, y) if o == "mul" && *x == T::Lit(1) => *y,
        T::Rop(o, x, y) if o == "mul" && *y == T::Lit(1) => *x,
        t => t,
    }
}

pub fn tm_of_lean(v: &LVal) -> Result<T, String> {
    Ok(tidy(tm_raw(v)?))
}
