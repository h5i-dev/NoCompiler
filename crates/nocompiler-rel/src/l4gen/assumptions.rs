//! The hypotheses a generated L4 theorem (`Main.l4_contracts`) keeps, each declared with its
//! kind where the generator writes it: the fixed binders of a `Main` template in that template's
//! table ([`MAIN`], [`MAIN_DEAD`], …), the binders a placeholder adds where the placeholder is
//! filled ([`Declared::add`]). The report's `assumptions` are the binders of the generated
//! theorem, in order, with the declared kind and the Lean statement; a binder nobody declared is
//! a generation error, not a default.
//!
//! The L4 theorem starts from the ELF entry with arbitrary input, so nothing is an input
//! precondition: what the original program's runs must satisfy is an obligation of the original
//! program, not a contract of its inputs.

use nocompiler_proof::report::AssumptionKind as K;
use serde_json::{Value, json};
use std::collections::BTreeMap;

/// One hypothesis of the generated theorem.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Assumption {
    pub(crate) name: String,
    pub(crate) kind: K,
    /// The Lean type of the binder (whitespace collapsed), for reading only.
    pub(crate) statement: String,
}

impl Assumption {
    /// The report's `{name, kind, statement}`.
    pub(crate) fn to_json(&self) -> Value {
        json!({"name": self.name, "kind": self.kind.as_str(), "statement": self.statement})
    }
}

/// The report's `assumptions`.
pub(crate) fn to_json(a: &[Assumption]) -> Value {
    Value::Array(a.iter().map(Assumption::to_json).collect())
}

/// Both processes start from the same input, choices and auxiliary vector.
const COUPLING: [(&str, K); 2] = [("h", K::Deployment), ("aux", K::Deployment)];

/// The scans every single-region template keeps (checked by the Rust tool, `l4gen` precheck).
const SCANS: [(&str, K); 4] = [
    ("hscan_cfi", K::ToolChecked),
    ("hscan_reg", K::ToolChecked),
    ("hscan_calls", K::ToolChecked),
    ("hscan_nosys", K::ToolChecked),
];

/// H-safe, H-term, H-dyn, H-call, H-callsp: about the original's runs.
const RUNS: [(&str, K); 5] = [
    ("hsafe", K::OriginalProgramObligation),
    ("hterm", K::OriginalProgramObligation),
    ("hdyn", K::OriginalProgramObligation),
    ("hcall", K::OriginalProgramObligation),
    ("hcallsp", K::OriginalProgramObligation),
];

/// H-sp, H-miss-rest, the kernel's locality (environment) and H-sysmiss.
const TAIL: [(&str, K); 4] = [
    ("hsp", K::OriginalProgramObligation),
    ("hrest", K::OriginalProgramObligation),
    ("hloc", K::Environment),
    ("hsysmiss", K::OriginalProgramObligation),
];

/// The fixed binders of one template (`l4gen/Main*.lean.in`, `l4multi/Main.lean.in`).
pub(crate) struct Template(&'static [&'static [(&'static str, K)]]);

/// `Main.lean.in` and `MainOop.lean.in`.
pub(crate) const MAIN: Template = Template(&[&COUPLING, &SCANS, &RUNS, &TAIL]);
/// `MainNewSeg.lean.in`: H-phdr, static libc's reads of the rewritten program header entry.
pub(crate) const MAIN_NEW_SEG: Template = Template(&[
    &COUPLING,
    &[("hphdr", K::Environment)],
    &SCANS,
    &RUNS,
    &TAIL,
]);
/// `MainDead.lean.in`.
pub(crate) const MAIN_DEAD: Template = Template(&[
    &COUPLING,
    &SCANS,
    &[
        ("hscan_dead", K::ToolChecked),
        ("hscan_exits", K::ToolChecked),
        ("hscan_ret", K::ToolChecked),
    ],
    &RUNS,
    &TAIL,
    &[("hsysdead", K::OriginalProgramObligation)],
]);
/// `MainStack.lean.in`.
pub(crate) const MAIN_STACK: Template = Template(&[
    &COUPLING,
    &SCANS,
    &[
        ("hscan_deadx", K::ToolChecked),
        ("hscan_stack", K::ToolChecked),
        ("hscan_exits", K::ToolChecked),
        ("hscan_ret", K::ToolChecked),
    ],
    &RUNS,
    &TAIL,
    &[
        ("hret", K::OriginalProgramObligation),
        ("hsysdead", K::OriginalProgramObligation),
        ("hsysstack", K::OriginalProgramObligation),
    ],
]);
/// `l4multi/Main.lean.in` (the regions' binders are added per region).
pub(crate) const MULTI: Template = Template(&[
    &COUPLING,
    &[
        ("hsafe", K::OriginalProgramObligation),
        ("hterm", K::OriginalProgramObligation),
    ],
    &TAIL,
]);

/// The binders of one generated theorem and their kinds.
#[derive(Default)]
pub(crate) struct Declared(BTreeMap<String, K>);

impl Declared {
    pub(crate) fn of(t: &Template) -> Self {
        let mut d = Self::default();
        for (n, k) in t.0.iter().flat_map(|g| g.iter()) {
            d.add(*n, *k);
        }
        d
    }

    /// A binder a placeholder adds.
    pub(crate) fn add(&mut self, name: impl Into<String>, kind: K) {
        self.0.insert(name.into(), kind);
    }

    /// Per region `k` of a multi-region theorem: the scans, H-dyn, H-call, H-callsp (and H-pre
    /// unless the region's precondition is free).
    pub(crate) fn add_region(&mut self, k: usize, pre: bool) {
        for (n, kind) in SCANS.iter().chain(&RUNS[2..]) {
            self.add(format!("{n}{k}"), *kind);
        }
        if pre {
            self.add(format!("hpre{k}"), K::OriginalProgramObligation);
        }
    }

    /// The hypotheses of `theorem NAME` in the generated `text`, in order: every binder `(x : T)`
    /// other than the theorem's parameters (`E`, `fp`, `T`). Each must have been declared, and
    /// every declared binder must occur.
    pub(crate) fn assumptions(&self, text: &str, theorem: &str) -> Result<Vec<Assumption>, String> {
        let head = format!("theorem {theorem} ");
        let start = text
            .find(&head)
            .ok_or_else(|| format!("no theorem {theorem}"))?;
        let end = text[start..].find(":=").map_or(text.len(), |e| start + e);
        let mut out = Vec::new();
        for (name, ty) in binders(&text[start..end]) {
            if matches!(name.as_str(), "E" | "fp" | "T") {
                continue;
            }
            let kind = *self.0.get(&name).ok_or_else(|| {
                format!("{theorem}: hypothesis {name} has no declared kind (l4gen/assumptions.rs)")
            })?;
            out.push(Assumption {
                name,
                kind,
                statement: ty.split_whitespace().collect::<Vec<_>>().join(" "),
            });
        }
        if let Some(missing) = self.0.keys().find(|n| !out.iter().any(|a| &&a.name == n)) {
            return Err(format!(
                "{theorem}: declared hypothesis {missing} is not in the theorem"
            ));
        }
        Ok(out)
    }
}

/// The explicit binders `(name : type)` at the top level of a statement.
fn binders(stmt: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    for ch in stmt.chars() {
        match ch {
            '(' => {
                if depth > 0 {
                    cur.push(ch);
                } else {
                    cur.clear();
                }
                depth += 1;
            }
            ')' => {
                depth -= 1;
                if depth == 0 {
                    if let Some((name, ty)) = cur.split_once(" : ") {
                        out.push((name.trim().to_owned(), ty.to_owned()));
                    }
                } else {
                    cur.push(ch);
                }
            }
            _ if depth > 0 => cur.push(ch),
            _ => {}
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The templates' fixed binders, as each template writes them, against the tables.
    #[test]
    fn tables_match_the_templates() {
        // placeholders out of the way: a hypothesis placeholder adds nothing here
        let fill = |t: &str| {
            let mut s = t.to_owned();
            while let Some(i) = s.match_indices('@').map(|m| m.0).find(|&i| {
                let rest = &s[i + 1..];
                let n = rest
                    .find(|c: char| !(c.is_ascii_uppercase() || c == '_' || c.is_ascii_digit()))
                    .unwrap_or(rest.len());
                n > 0 && rest[n..].starts_with('@')
            }) {
                let j = s[i + 1..].find('@').unwrap() + i + 1;
                s.replace_range(i..=j, "");
            }
            s
        };
        for (t, table) in [
            (include_str!("Main.lean.in"), MAIN),
            (include_str!("MainOop.lean.in"), MAIN),
            (include_str!("MainNewSeg.lean.in"), MAIN_NEW_SEG),
            (include_str!("MainDead.lean.in"), MAIN_DEAD),
            (include_str!("MainStack.lean.in"), MAIN_STACK),
            (include_str!("../l4multi/Main.lean.in"), MULTI),
        ] {
            let a = Declared::of(&table).assumptions(&fill(t), "l4_contracts");
            assert!(a.is_ok(), "{a:?}");
        }
    }

    #[test]
    fn undeclared_hypotheses_are_errors() {
        let d = Declared::of(&MAIN);
        let text = "theorem l4_contracts (E : SysEnv) (h : A) (aux : B) (hnew : C) := x";
        assert!(d.assumptions(text, "l4_contracts").is_err());
        let mut d = Declared::default();
        d.add("h", K::Deployment);
        let a = d
            .assumptions("theorem t (E : SysEnv) (h : A  ∧\n B) : C := x", "t")
            .unwrap();
        assert_eq!(
            a,
            vec![Assumption {
                name: "h".into(),
                kind: K::Deployment,
                statement: "A ∧ B".into()
            }]
        );
    }

    /// The kinds are the ones the reports gave before they were declared (by binder name).
    #[test]
    fn kinds_of_the_named_hypotheses() {
        let all = Declared::of(&MAIN_STACK);
        let k = |n: &str| all.0[n];
        assert_eq!(k("h"), K::Deployment);
        assert_eq!(k("aux"), K::Deployment);
        assert_eq!(k("hloc"), K::Environment);
        assert_eq!(k("hscan_stack"), K::ToolChecked);
        for n in [
            "hsafe", "hterm", "hdyn", "hcall", "hcallsp", "hsp", "hrest", "hret",
        ] {
            assert_eq!(k(n), K::OriginalProgramObligation, "{n}");
        }
        assert_eq!(Declared::of(&MAIN_NEW_SEG).0["hphdr"], K::Environment);
        let mut m = Declared::of(&MULTI);
        m.add_region(2, true);
        assert_eq!(m.0["hscan_nosys2"], K::ToolChecked);
        assert_eq!(m.0["hdyn2"], K::OriginalProgramObligation);
        assert_eq!(m.0["hpre2"], K::OriginalProgramObligation);
    }
}
