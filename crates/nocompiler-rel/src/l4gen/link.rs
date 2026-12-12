//! Linking the candidate against the original: the linked words, the `ld` wrapper at the region address, the callees bound by symbol, `nc_fallback`.

use super::*;

/// Read the candidate's actual relocations after linking, with the exact shared context.
pub(super) fn linked_candidate_words(
    path: &Path,
    original: &ElfFile,
    text: &Seg,
    lo: u64,
    hi: u64,
    isa: &dyn isa::L4Isa,
) -> Result<Vec<u32>, String> {
    let candidate = parse_elf(fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?)?;
    if candidate.machine != original.machine
        || candidate.segs != original.segs
        || candidate.entry != original.entry
        || candidate.phdr != original.phdr
        || candidate.phnum != original.phnum
    {
        return Err("linked candidate changed the ELF load layout".into());
    }
    let from = text.off + lo - text.vaddr;
    let to = from + hi - lo;
    for seg in &original.segs {
        let end = seg
            .off
            .checked_add(seg.filesz)
            .ok_or("ELF segment size overflow")?;
        if end > original.bytes.len() as u64 || end > candidate.bytes.len() as u64 {
            return Err("linked context has a truncated load segment".into());
        }
        for offset in seg.off..end {
            // The separately linked file can place its section headers differently. The output
            // ELF is patched from the original and retains every original ELF metadata byte.
            if !(from..to).contains(&offset)
                && !(40..48).contains(&offset)
                && original.bytes[offset as usize] != candidate.bytes[offset as usize]
            {
                return Err(format!(
                    "linked candidate changed loaded bytes at {}",
                    hex(offset)
                ));
            }
        }
    }
    let image = Text {
        bytes: &candidate.bytes,
        base: text.vaddr,
        off: text.off,
        size: text.filesz,
    };
    isa.check_linked_region(&image, lo, hi)
}

/// Write an `LD_LLD` wrapper that links `left.elf` at `left_va` and `right.elf` at `right_va`.
pub(super) fn write_ld_wrapper(
    wrapper: &Path,
    ld: &str,
    left_va: u64,
    right_va: u64,
    fallback: Option<u64>,
    callees: &[(String, u64)],
) -> Result<(), String> {
    let mut defsym = fallback.map_or(String::new(), |a| {
        format!(" --defsym={FALLBACK}={}", hex(a))
    });
    for (n, a) in callees {
        let _ = write!(defsym, " --defsym={n}={}", hex(*a));
    }
    let body = if left_va == right_va && defsym.is_empty() {
        format!("#!/bin/sh\nexec {ld} -Ttext={} \"$@\"\n", hex(left_va))
    } else {
        format!(
            "#!/bin/sh\ncase \"$*\" in\n  *right.elf*) exec {ld} -Ttext={}{defsym} \"$@\" ;;\n  *)           exec {ld} -Ttext={} \"$@\" ;;\nesac\n",
            hex(right_va),
            hex(left_va)
        )
    };
    fs::write(wrapper, body).map_err(|e| e.to_string())?;
    set_exec(wrapper)
}

/// The symbol a hot-patch candidate jumps to for the original's behaviour; the tool binds it to
/// the trampoline (the displaced prologue, then a jump back into the original).
pub(crate) const FALLBACK: &str = "nc_fallback";

/// Whether the candidate's assembly jumps to `nc_fallback` without defining it.
pub(super) fn uses_fallback(src: &str) -> bool {
    let word = |l: &str| {
        l.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
            .any(|w| w == FALLBACK)
    };
    let code = |l: &str| l.split('#').next().unwrap_or("").trim().to_string();
    let lines: Vec<String> = src.lines().map(code).collect();
    let defined = lines.iter().any(|l| {
        l.starts_with(&format!("{FALLBACK}:"))
            || l.starts_with(&format!(".set {FALLBACK},"))
            || l.starts_with(&format!(".equ {FALLBACK},"))
    });
    !defined && lines.iter().any(|l| word(l))
}

/// The original's functions the candidate calls by name (`call`/`tail` operands it does not
/// define, `nc_fallback` aside) and their addresses in the original ELF.
pub(super) fn original_callees(src: &str, elf: &[u8]) -> Vec<(String, u64)> {
    let code = |l: &str| l.split('#').next().unwrap_or("").trim().to_string();
    let lines: Vec<String> = src.lines().map(code).collect();
    let defined = |n: &str| {
        lines.iter().any(|l| {
            l.starts_with(&format!("{n}:"))
                || l.starts_with(&format!(".set {n},"))
                || l.starts_with(&format!(".equ {n},"))
        })
    };
    let mut out: Vec<(String, u64)> = Vec::new();
    for l in &lines {
        let mut it = l.split_whitespace();
        let (Some(m), Some(op)) = (it.next(), it.next()) else {
            continue;
        };
        if (m == "call" || m == "tail")
            && op != FALLBACK
            && !defined(op)
            && !out.iter().any(|(n, _)| n == op)
        {
            if let Ok((a, _)) = find_symbol(elf, op) {
                out.push((op.to_owned(), a));
            }
        }
    }
    out
}

/// The ELF symbol `name` (`.symtab`, a function): its address and size.
pub(crate) fn find_symbol(b: &[u8], name: &str) -> Result<(u64, u64), String> {
    let (shoff, shnum) = (rd(b, 40, 8)?, rd(b, 60, 2)?);
    for i in 0..shnum {
        let s = (shoff + 64 * i) as usize;
        if rd(b, s + 4, 4)? != 2 {
            continue;
        }
        let (off, size, link) = (rd(b, s + 24, 8)?, rd(b, s + 32, 8)?, rd(b, s + 40, 4)?);
        let strs = rd(b, (shoff + 64 * link) as usize + 24, 8)? as usize;
        for k in 0..size / 24 {
            let e = (off + 24 * k) as usize;
            let n = strs + rd(b, e, 4)? as usize;
            let end = b[n..].iter().position(|&c| c == 0).map_or(n, |z| n + z);
            if &b[n..end] == name.as_bytes() && b[e + 4] & 0xf == 2 {
                let (v, sz) = (rd(b, e + 8, 8)?, rd(b, e + 16, 8)?);
                if sz == 0 {
                    return Err(format!("symbol {name} has size 0: give START:END"));
                }
                return Ok((v, sz));
            }
        }
    }
    Err(format!(
        "no function symbol {name} in .symtab (give START:END)"
    ))
}

#[cfg(unix)]
pub(super) fn set_exec(p: &Path) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;
    fs::set_permissions(p, fs::Permissions::from_mode(0o755)).map_err(|e| e.to_string())
}

#[cfg(not(unix))]
pub(super) fn set_exec(_: &Path) -> Result<(), String> {
    Ok(())
}
