//! Lean text of the generated modules: templates, chunked tables, the code words of the linked sides, signature lines and the certificate definitions.

use super::*;

/// The statement a hand-written region proof gives (`--region-proof`), over `L4Gen.<NAME>.R`
/// (`open NoCompiler NoCompiler.ISA.RV64 NoCompiler.Rel NoCompiler.ISA.RV64.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context NoCompiler.Deployment.RV64`
/// and the instance's `R`). `Elf.region_equiv` takes it with `obsV` unfolded.
pub(crate) fn region_obligation(obs: &str) -> String {
    format!(
        "∀ T : Typed.TokEnv,\n    RegionEqV codeL codeR (regionDL fnL []) fnL.entry (sigPreRdV fnL fnR T)\n      (obsOf [{obs}])"
    )
}

/// The opens `region_obligation` needs, for instance `p`.
pub(crate) fn obligation_opens(p: &str) -> String {
    format!(
        "open NoCompiler NoCompiler.ISA.RV64 NoCompiler.Rel NoCompiler.ISA.RV64.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context NoCompiler.Deployment.RV64\nopen {p}.R"
    )
}

/// The template parts shared by several templates (`l4gen/template_parts/`): a line `@PART:NAME@` stands
/// for the part's text. Expanded before `fill`.
const PARTS: [(&str, &str); 3] = [
    (
        "NewSegFile",
        include_str!("template_parts/NewSegFile.lean.in"),
    ),
    (
        "NewSegImage",
        include_str!("template_parts/NewSegImage.lean.in"),
    ),
    (
        "NewSegBytes",
        include_str!("template_parts/NewSegBytes.lean.in"),
    ),
];

/// `template` with each `@PART:NAME@` line replaced by the part's lines.
pub(crate) fn with_parts(template: &str) -> String {
    let mut out = template.to_owned();
    for (name, text) in PARTS {
        out = out.replace(&format!("@PART:{name}@\n"), text);
    }
    assert!(!out.contains("@PART:"), "unknown template part");
    out
}

pub(crate) fn fill(template: &str, vars: &[(&str, String)]) -> String {
    let mut out = template.to_owned();
    for (k, v) in vars {
        out = out.replace(&format!("@{k}@"), v);
    }
    out
}

/// The chunk boundaries `[a, b)` of walks over `[lo, hi)`, at multiples of `c`.
pub(super) fn chunks(lo: u64, hi: u64, c: u64) -> Vec<(u64, u64)> {
    let mut v = Vec::new();
    let mut a = lo;
    while a < hi {
        let b = hi.min((a / c + 1) * c);
        v.push((a, b));
        a = b;
    }
    v
}

/// The by-cases chain picking the walk of a chunk: `walks x h1 h2 : ∃ lo hi, …`.
pub(crate) fn pick_chain(out: &mut String, cs: &[(u64, u64)], walk: &str) {
    let n = cs.len();
    for (i, (a, b)) in cs.iter().enumerate() {
        if i + 1 < n {
            let _ = writeln!(
                out,
                "  by_cases h{i} : x < {}\n  · exact ⟨_, _, (by omega : {} ≤ x), h{i}, {walk}_{i}⟩",
                hex(*b),
                hex(*a)
            );
        } else {
            let _ = writeln!(
                out,
                "  · exact ⟨_, _, (by omega : {} ≤ x), (by omega : x < {}), {walk}_{i}⟩",
                hex(*a),
                hex(*b)
            );
        }
    }
}

/// Recover linked code words from the relational checker's Lean export without asserting size.
pub(super) fn code_words(stage: &str, side: &str, lo: u64) -> Result<Vec<u32>, String> {
    let prefix = format!("def code{side} : Code := ⟨{}#64, #[", hex(lo));
    let body = stage
        .lines()
        .find_map(|line| line.strip_prefix(&prefix))
        .and_then(|line| line.strip_suffix("]⟩"))
        .ok_or_else(|| format!("Stage1.lean: code{side} does not start at {}", hex(lo)))?;
    body.split(',')
        .map(|word| {
            word.trim()
                .strip_prefix("0x")
                .and_then(|w| w.strip_suffix("#32"))
                .and_then(|w| u32::from_str_radix(w, 16).ok())
                .ok_or_else(|| format!("Stage1.lean: malformed code{side} word {word}"))
        })
        .collect::<Result<Vec<_>, _>>()
}

/// Recover exactly the linked code region from the relational checker's Lean export.
pub(super) fn region_words(stage: &str, side: &str, lo: u64, len: u64) -> Result<Vec<u32>, String> {
    let words = code_words(stage, side, lo)?;
    if words.len() as u64 * 4 != len {
        return Err(format!(
            "code{side} has {} bytes; expected {len}",
            words.len() * 4
        ));
    }
    Ok(words)
}

/// The list after `key` (`key` ends with `[`) in `cert`: its items (split at top-level commas),
/// and `cert` with the items replaced by `{name}_k`.
pub(crate) fn split_list(
    cert: &str,
    key: &str,
    name: &str,
) -> Result<(String, Vec<String>), String> {
    let i = cert
        .find(key)
        .ok_or(format!("no `{key}` in the certificate"))?
        + key.len();
    let (mut depth, mut items, mut cur) = (1i32, Vec::new(), String::new());
    let mut end = None;
    for (j, ch) in cert[i..].char_indices() {
        match ch {
            '(' | '[' | '⟨' | '{' => depth += 1,
            ')' | ']' | '⟩' | '}' => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            end = Some(i + j);
            break;
        }
        if depth == 1 && ch == ',' {
            items.push(cur.trim().to_owned());
            cur.clear();
        } else {
            cur.push(ch);
        }
    }
    let end = end.ok_or(format!("unbalanced `{key}` list"))?;
    if !cur.trim().is_empty() {
        items.push(cur.trim().to_owned());
    }
    let names: Vec<String> = (0..items.len()).map(|k| format!("{name}_{k}")).collect();
    Ok((
        format!("{}{}{}", &cert[..i], names.join(", "), &cert[end..]),
        items,
    ))
}

/// The left and the right signature bodies of `Stage1.lean` (either inline after `def sig_… : Sig
/// :=` or on the following line, left export first).
pub(super) fn sig_lines(stage1: &str) -> Result<(String, String), String> {
    let ls: Vec<&str> = stage1.lines().collect();
    let mut v = Vec::new();
    for (i, l) in ls.iter().enumerate() {
        if !l.starts_with("def sig_") {
            continue;
        }
        let Some((_, tail)) = l.split_once(": Sig :=") else {
            continue;
        };
        let tail = tail.trim();
        if !tail.is_empty() {
            v.push(tail.to_owned());
        } else if let Some(next) = ls.get(i + 1) {
            v.push(next.trim().to_owned());
        }
    }
    match v.as_slice() {
        [l, r, ..] => Ok((l.clone(), r.clone())),
        _ => Err("Stage1.lean: no left and right signature".into()),
    }
}

/// Rust mirror of `noFpR` on a signature line: no borrows, no takes, no stack.
pub(super) fn no_fp(sig: &str) -> bool {
    sig.contains("borrow := [], take := []") && sig.trim_end().ends_with("stack := 0 }")
}

/// Rust mirror of `freePre` on a signature line: `noFpR`, precondition `tt`, the input registers
/// distinct plain variables.
pub(super) fn free_pre(sig: &str) -> bool {
    let Some(a) = sig.find("inRegs := [") else {
        return false;
    };
    let Some(b) = sig.find("], borrow := ") else {
        return false;
    };
    let regs = &sig[a + "inRegs := [".len()..b];
    let mut vars = BTreeSet::new();
    for e in regs.split('⟨').skip(1) {
        let Some(e) = e.split('⟩').next() else {
            return false;
        };
        let Some(k) = e
            .strip_prefix("0, [(1, ")
            .and_then(|k| k.strip_suffix(")]"))
        else {
            return false;
        };
        if !vars.insert(k.to_owned()) {
            return false;
        }
    }
    no_fp(sig) && sig.contains("take := [], pre := .tt,")
}

/// The certificate's definitions (`pre_k`, `ref_k`, `cert`) and its number of table entries.
pub(super) fn cert_defs(cert: &str) -> Result<(String, usize), String> {
    let (main, ents) = crate::prove::split_table(cert)?;
    let (main, pres) = split_list(&main, "pre := [", "pre")?;
    let mut t = String::new();
    for (k, e) in pres.iter().enumerate() {
        t += &format!("def pre_{k} : Tm := {e}\n");
    }
    for (k, e) in ents.iter().enumerate() {
        t += &format!("def ref_{k} : List (Tm × Bool) × List Logic.Cert := {e}\n");
    }
    t += &format!("def cert : Cert := {main}\n");
    Ok((t, ents.len()))
}

pub(super) fn table_thms(cert: &str) -> Result<String, String> {
    let dec = nocompiler_proof::axioms::decide_tactic();
    let (mut t, n) = cert_defs(cert)?;
    let ents = 0..n;
    let mut v = Vec::new();
    for k in ents.clone() {
        t += &format!(
            "theorem tab_{k} : (refuteQuery ref_{k}.1).check ref_{k}.2 = true := by {dec}\n"
        );
        v.push(format!("tab_{k}"));
    }
    v.push("trivial".into());
    let tab = if n == 0 {
        "trivial".to_string()
    } else {
        format!("⟨{}⟩", v.join(", "))
    };
    t += &format!("theorem tab_ok : TableOk cert.table := {tab}");
    Ok(t)
}

/// `target` relative to the directory `from`, for `file_tree`, which reads a relative path from the
/// module's directory: the generated modules move with the checkout.
pub(crate) fn relative(target: &Path, from: &Path) -> String {
    let from = std::env::current_dir().map_or(from.to_path_buf(), |c| c.join(from));
    let from: Vec<_> = from
        .components()
        .filter(|c| !matches!(c, std::path::Component::CurDir))
        .collect();
    let to: Vec<_> = target.components().collect();
    let n = from.iter().zip(&to).take_while(|(a, b)| a == b).count();
    if n <= 1 {
        return target.display().to_string();
    }
    let mut r = PathBuf::new();
    for _ in n..from.len() {
        r.push("..");
    }
    for c in &to[n..] {
        r.push(c);
    }
    r.display().to_string()
}

pub(crate) fn sha256_hex(b: &[u8]) -> String {
    use sha2::Digest;
    sha2::Sha256::digest(b)
        .iter()
        .map(|x| format!("{x:02x}"))
        .collect()
}

#[cfg(test)]
mod tests {
    #[test]
    fn parts_expand() {
        for t in [
            include_str!("ElfNewSeg.lean.in"),
            include_str!("ElfHotPatch.lean.in"),
        ] {
            let e = super::with_parts(t);
            assert!(e.contains("noncomputable def origTree") && e.contains("theorem zone_below"));
        }
    }
}
