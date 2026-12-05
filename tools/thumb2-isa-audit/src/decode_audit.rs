use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;

use crate::lean::{LeanDecodeResult, LeanRunner};

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed)
    }
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn next_u32(&mut self) -> u32 {
        self.next_u64() as u32
    }
    fn next_u16(&mut self) -> u16 {
        (self.next_u64() >> 16) as u16
    }
    fn pick(&mut self, xs: &[u32]) -> u32 {
        xs[(self.next_u64() as usize) % xs.len()]
    }
}

/// Write a minimal 32-bit ARM relocatable ELF (.o) containing a `.text` section
/// with the given bytes, so `llvm-objdump -d --triple=thumbv7em-none-eabi` can
/// disassemble thousands of instructions in a single invocation.
fn write_text_elf_obj(path: &Path, text: &[u8]) -> Result<(), String> {
    // Sections:
    // 0: NULL
    // 1: .text (SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR)
    // 2: .shstrtab (SHT_STRTAB)
    let shstrtab: &[u8] = b"\0.text\0.shstrtab\0";
    let text_off: u32 = 52;
    let shstr_off: u32 = text_off + text.len() as u32;
    let sh_off_unaligned: u32 = shstr_off + shstrtab.len() as u32;
    let sh_off: u32 = (sh_off_unaligned + 3) & !3;

    let total_len = sh_off as usize + 3 * 40;
    let mut buf = vec![0u8; total_len];

    // ELF header
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 1; // ELFCLASS32
    buf[5] = 1; // ELFDATA2LSB
    buf[6] = 1; // EV_CURRENT
    buf[16..18].copy_from_slice(&1u16.to_le_bytes()); // ET_REL
    buf[18..20].copy_from_slice(&40u16.to_le_bytes()); // EM_ARM
    buf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    buf[32..36].copy_from_slice(&sh_off.to_le_bytes()); // e_shoff
    buf[36..40].copy_from_slice(&0x0500_0000u32.to_le_bytes()); // EABI5
    buf[40..42].copy_from_slice(&52u16.to_le_bytes()); // e_ehsize
    buf[46..48].copy_from_slice(&40u16.to_le_bytes()); // e_shentsize
    buf[48..50].copy_from_slice(&3u16.to_le_bytes()); // e_shnum
    buf[50..52].copy_from_slice(&2u16.to_le_bytes()); // e_shstrndx

    // .text
    buf[text_off as usize..text_off as usize + text.len()].copy_from_slice(text);
    // .shstrtab
    buf[shstr_off as usize..shstr_off as usize + shstrtab.len()].copy_from_slice(shstrtab);

    // Section header 1: .text
    let s1 = sh_off as usize + 40;
    buf[s1..s1 + 4].copy_from_slice(&1u32.to_le_bytes()); // sh_name = ".text"
    buf[s1 + 4..s1 + 8].copy_from_slice(&1u32.to_le_bytes()); // SHT_PROGBITS
    buf[s1 + 8..s1 + 12].copy_from_slice(&6u32.to_le_bytes()); // SHF_ALLOC | SHF_EXECINSTR
    buf[s1 + 16..s1 + 20].copy_from_slice(&text_off.to_le_bytes()); // sh_offset
    buf[s1 + 20..s1 + 24].copy_from_slice(&(text.len() as u32).to_le_bytes()); // sh_size
    buf[s1 + 32..s1 + 36].copy_from_slice(&2u32.to_le_bytes()); // sh_addralign

    // Section header 2: .shstrtab
    let s2 = sh_off as usize + 80;
    buf[s2..s2 + 4].copy_from_slice(&7u32.to_le_bytes()); // sh_name = ".shstrtab"
    buf[s2 + 4..s2 + 8].copy_from_slice(&3u32.to_le_bytes()); // SHT_STRTAB
    buf[s2 + 16..s2 + 20].copy_from_slice(&shstr_off.to_le_bytes()); // sh_offset
    buf[s2 + 20..s2 + 24].copy_from_slice(&(shstrtab.len() as u32).to_le_bytes()); // sh_size
    buf[s2 + 32..s2 + 36].copy_from_slice(&1u32.to_le_bytes()); // sh_addralign

    fs::write(path, &buf).map_err(|e| format!("write obj: {e}"))
}

#[derive(Debug, Clone)]
struct DisasmEntry {
    width: usize,
    mnemonic: String,
    operands: String,
    raw_line: String,
}

fn disassemble_batch(
    tmp_obj: &Path,
    cpu: &str,
    text: &[u8],
) -> Result<BTreeMap<u32, DisasmEntry>, String> {
    write_text_elf_obj(tmp_obj, text)?;
    let out = Command::new("llvm-objdump")
        .args([
            "-d",
            "--triple=thumbv7em-none-eabi",
            &format!("--mcpu={cpu}"),
            tmp_obj.to_str().unwrap(),
        ])
        .output()
        .map_err(|e| format!("llvm-objdump spawn: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "llvm-objdump failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    let mut map = BTreeMap::new();
    for line in stdout.lines() {
        // Lines look like:
        //        0: f04f 1000    	mov.w	r0, #0
        //        4: 44ff         	add	pc, pc
        let trimmed = line.trim_start();
        let Some((addr_hex, rest)) = trimmed.split_once(':') else {
            continue;
        };
        if addr_hex.is_empty() || !addr_hex.chars().all(|c| c.is_ascii_hexdigit()) {
            continue;
        }
        let Ok(addr) = u32::from_str_radix(addr_hex, 16) else {
            continue;
        };
        let rest = rest.trim_start();
        // Split encoding column and disassembly column by tab
        let (enc_part, dis_part) = match rest.split_once('\t') {
            Some((a, b)) => (a.trim(), b.trim()),
            None => continue,
        };
        let enc_tokens: Vec<&str> = enc_part.split_whitespace().collect();
        let width = match enc_tokens.len() {
            1 if enc_tokens[0].len() == 4 => 2,
            2 if enc_tokens[0].len() == 4 && enc_tokens[1].len() == 4 => 4,
            1 if enc_tokens[0].len() == 8 => 4,
            _ => 0,
        };
        let (mnemonic, operands) = match dis_part.split_once('\t') {
            Some((m, ops)) => (m.trim().to_string(), ops.trim().to_string()),
            None => match dis_part.split_once(' ') {
                Some((m, ops)) => (m.trim().to_string(), ops.trim().to_string()),
                None => (dis_part.trim().to_string(), String::new()),
            },
        };
        map.insert(
            addr,
            DisasmEntry {
                width,
                mnemonic,
                operands,
                raw_line: dis_part.to_string(),
            },
        );
    }
    Ok(map)
}

/// Extract constructor name from Lean `repr` of `NoCompiler.Armv7em.Instr`.
/// Example: `NoCompiler.Armv7em.Instr.addImm 0 1 0x00000005#32 true true 2` -> `addImm`
fn lean_ctor(repr: &str) -> &str {
    let stripped = repr
        .strip_prefix("NoCompiler.Armv7em.Instr.")
        .unwrap_or(repr);
    stripped.split_whitespace().next().unwrap_or(stripped)
}

/// Normalize llvm-objdump mnemonic by removing `.w` / `.n` suffix and lowercasing.
fn base_mnem(m: &str) -> String {
    let m = m.to_ascii_lowercase();
    let m = m.strip_suffix(".w").unwrap_or(&m);
    let m = m.strip_suffix(".n").unwrap_or(m);
    m.to_string()
}

/// Parse register names in llvm-objdump operand text into register indices (0..15).
fn extract_objdump_regs(ops: &str) -> Vec<u32> {
    // Strip trailing comment `@ ...`
    let ops = ops.split('@').next().unwrap_or(ops);
    let mut regs = Vec::new();
    let mut i = 0;
    let bytes = ops.as_bytes();
    while i < bytes.len() {
        // Check token boundaries
        let prev_ok = i == 0 || !bytes[i - 1].is_ascii_alphanumeric();
        if prev_ok {
            let rest = &ops[i..];
            // Check named regs: sp, lr, pc, sb, sl, fp, ip
            let mut matched = None;
            for (name, num) in [
                ("sp", 13u32),
                ("lr", 14),
                ("pc", 15),
                ("sb", 9),
                ("sl", 10),
                ("fp", 11),
                ("ip", 12),
            ] {
                if rest.starts_with(name)
                    && !rest
                        .as_bytes()
                        .get(name.len())
                        .map(|b| b.is_ascii_alphanumeric())
                        .unwrap_or(false)
                {
                    matched = Some((name.len(), num));
                    break;
                }
            }
            if let Some((len, num)) = matched {
                regs.push(num);
                i += len;
                continue;
            }
            if bytes[i] == b'r' && i + 1 < bytes.len() && bytes[i + 1].is_ascii_digit() {
                let mut end = i + 1;
                while end < bytes.len() && bytes[end].is_ascii_digit() {
                    end += 1;
                }
                let next_ok = end == bytes.len() || !bytes[end].is_ascii_alphanumeric();
                if next_ok {
                    if let Ok(n) = ops[i + 1..end].parse::<u32>() {
                        if n < 16 {
                            regs.push(n);
                            i = end;
                            continue;
                        }
                    }
                }
            }
        }
        i += 1;
    }
    regs
}

/// Extract numeric tokens from Lean repr after the constructor name (ignoring BitVec/parens).
fn lean_args(repr: &str) -> Vec<&str> {
    let stripped = repr
        .strip_prefix("NoCompiler.Armv7em.Instr.")
        .unwrap_or(repr);
    stripped.split_whitespace().skip(1).collect()
}

/// Check register & flag/writeback operand consistency between Lean Instr and llvm-objdump.
fn check_operands(repr: &str, entry: &DisasmEntry) -> Result<(), String> {
    let ctor = lean_ctor(repr);
    let args = lean_args(repr);
    let m = base_mnem(&entry.mnemonic);
    let ops = entry.operands.split('@').next().unwrap_or(&entry.operands).trim();
    let regs = extract_objdump_regs(ops);

    // Check writeback `!` on LDR/STR/LDRD/STRD
    if matches!(ctor, "ldr" | "str" | "ldrd" | "strd") {
        let lean_pre = repr.contains(".pre ");
        let lean_post = repr.contains(".post ");
        let obj_wb = ops.contains('!');
        let is_push_pop_alias = matches!(m.as_str(), "push" | "pop");
        if !is_push_pop_alias {
            if lean_pre && !obj_wb {
                return Err(format!("expected pre-index `!` in objdump `{}`", entry.raw_line));
            }
            if !lean_pre && obj_wb {
                return Err(format!("unexpected `!` in objdump `{}` for lean `{repr}`", entry.raw_line));
            }
            // Post-indexed has `], #`
            let obj_post = ops.contains("],");
            if lean_post != obj_post {
                return Err(format!("post-index mismatch: lean_post={lean_post} objdump=`{}`", entry.raw_line));
            }
        }
    }

    // Check 32-bit S flag consistency on DP instructions
    if repr.ends_with(" 4") {
        let has_s_mnem = m.ends_with('s')
            && !matches!(m.as_str(), "mls" | "blx" | "cls" | "mrs" | "cps");
        match ctor {
            "movImm" | "movReg" | "mvnImm" | "mvnReg" | "addImm" | "subImm" | "rsbImm"
            | "addReg" | "subReg" | "rsbReg" | "adcReg" | "sbcReg" | "logImm" | "logReg"
            | "shiftImm" | "shiftReg" => {
                // Skip addw/subw/movw (always S=false)
                if !matches!(m.as_str(), "addw" | "subw" | "movw") {
                    // Find `setFlags` boolean token in Lean repr
                    let lean_sf = match ctor {
                        "movReg" | "movImm" | "mvnImm" => args.get(2) == Some(&"true"),
                        "addImm" | "subImm" | "rsbImm" => args.get(3) == Some(&"true"),
                        "logImm" | "shiftImm" | "shiftReg" | "mvnReg" => {
                            args.get(4) == Some(&"true")
                        }
                        "addReg" | "subReg" | "rsbReg" | "adcReg" | "sbcReg" => {
                            args.get(5) == Some(&"true")
                        }
                        "logReg" => args.get(6) == Some(&"true"),
                        _ => has_s_mnem,
                    };
                    if lean_sf != has_s_mnem {
                        return Err(format!(
                            "32-bit setFlags mismatch: lean_sf={lean_sf} vs objdump `{}` ({repr})",
                            entry.raw_line
                        ));
                    }
                }
            }
            _ => {}
        }
    }

    // Check primary register operands for key 3/4-operand instructions where order bugs are common
    match ctor {
        "qaddsub" => {
            // qaddsub sub dbl rd rm rn -> objdump: `qsub rd, rm, rn`
            if let (Some(rd), Some(rm), Some(rn)) = (
                args.get(2).and_then(|s| s.parse::<u32>().ok()),
                args.get(3).and_then(|s| s.parse::<u32>().ok()),
                args.get(4).and_then(|s| s.parse::<u32>().ok()),
            ) {
                if regs != vec![rd, rm, rn] {
                    return Err(format!(
                        "qaddsub regs mismatch: lean=[{rd},{rm},{rn}] objdump={regs:?} (`{}`)",
                        entry.raw_line
                    ));
                }
            }
        }
        "smlaxy" | "smlad" | "mla" | "mls" => {
            // ctor rd rn rm ra ... -> objdump: `mnem rd, rn, rm, ra`
            if let (Some(rd), Some(rn), Some(rm), Some(ra)) = (
                args.get(0).and_then(|s| s.parse::<u32>().ok()),
                args.get(1).and_then(|s| s.parse::<u32>().ok()),
                args.get(2).and_then(|s| s.parse::<u32>().ok()),
                args.get(3).and_then(|s| s.parse::<u32>().ok()),
            ) {
                if regs != vec![rd, rn, rm, ra] {
                    return Err(format!(
                        "{ctor} regs mismatch: lean=[{rd},{rn},{rm},{ra}] objdump={regs:?} (`{}`)",
                        entry.raw_line
                    ));
                }
            }
        }
        "umull" | "smull" | "umlal" | "smlal" => {
            // ctor rdLo rdHi rn rm -> objdump: `mnem rdLo, rdHi, rn, rm`
            if let (Some(a), Some(b), Some(c), Some(d)) = (
                args.get(0).and_then(|s| s.parse::<u32>().ok()),
                args.get(1).and_then(|s| s.parse::<u32>().ok()),
                args.get(2).and_then(|s| s.parse::<u32>().ok()),
                args.get(3).and_then(|s| s.parse::<u32>().ok()),
            ) {
                if regs != vec![a, b, c, d] {
                    return Err(format!(
                        "{ctor} regs mismatch: lean=[{a},{b},{c},{d}] objdump={regs:?} (`{}`)",
                        entry.raw_line
                    ));
                }
            }
        }
        "div" => {
            // div signed rd rn rm -> objdump: `sdiv/udiv rd, rn, rm`
            if let (Some(rd), Some(rn), Some(rm)) = (
                args.get(1).and_then(|s| s.parse::<u32>().ok()),
                args.get(2).and_then(|s| s.parse::<u32>().ok()),
                args.get(3).and_then(|s| s.parse::<u32>().ok()),
            ) {
                if regs != vec![rd, rn, rm] {
                    return Err(format!(
                        "div regs mismatch: lean=[{rd},{rn},{rm}] objdump={regs:?} (`{}`)",
                        entry.raw_line
                    ));
                }
            }
        }
        "padd16" => {
            // padd16 signed sub rd rn rm -> objdump: `sadd16 rd, rn, rm`
            if let (Some(rd), Some(rn), Some(rm)) = (
                args.get(2).and_then(|s| s.parse::<u32>().ok()),
                args.get(3).and_then(|s| s.parse::<u32>().ok()),
                args.get(4).and_then(|s| s.parse::<u32>().ok()),
            ) {
                if regs != vec![rd, rn, rm] {
                    return Err(format!(
                        "padd16 regs mismatch: lean=[{rd},{rn},{rm}] objdump={regs:?} (`{}`)",
                        entry.raw_line
                    ));
                }
            }
        }
        "ldrd" | "strd" => {
            // ldrd/strd rt rt2 rn mode -> objdump: `ldrd/strd rt, rt2, [rn, ...]`
            if let (Some(rt), Some(rt2), Some(rn)) = (
                args.get(0).and_then(|s| s.parse::<u32>().ok()),
                args.get(1).and_then(|s| s.parse::<u32>().ok()),
                args.get(2).and_then(|s| s.parse::<u32>().ok()),
            ) {
                if regs != vec![rt, rt2, rn] {
                    return Err(format!(
                        "{ctor} regs mismatch: lean=[{rt},{rt2},{rn}] objdump={regs:?} (`{}`)",
                        entry.raw_line
                    ));
                }
            }
        }
        "bfx" => {
            // bfx signed rd rn lsb wm1 -> objdump: `sbfx/ubfx rd, rn, #lsb, #width`
            if let (Some(rd), Some(rn)) = (
                args.get(1).and_then(|s| s.parse::<u32>().ok()),
                args.get(2).and_then(|s| s.parse::<u32>().ok()),
            ) {
                if regs != vec![rd, rn] {
                    return Err(format!(
                        "bfx regs mismatch: lean=[{rd},{rn}] objdump={regs:?} (`{}`)",
                        entry.raw_line
                    ));
                }
            }
        }
        "bfi" => {
            if let (Some(rd), Some(rn)) = (
                args.get(0).and_then(|s| s.parse::<u32>().ok()),
                args.get(1).and_then(|s| s.parse::<u32>().ok()),
            ) {
                if regs != vec![rd, rn] {
                    return Err(format!(
                        "bfi regs mismatch: lean=[{rd},{rn}] objdump={regs:?} (`{}`)",
                        entry.raw_line
                    ));
                }
            }
        }
        "sat" => {
            if let (Some(rd), Some(rn)) = (
                args.get(1).and_then(|s| s.parse::<u32>().ok()),
                args.get(2).and_then(|s| s.parse::<u32>().ok()),
            ) {
                if regs != vec![rd, rn] {
                    return Err(format!(
                        "sat regs mismatch: lean=[{rd},{rn}] objdump={regs:?} (`{}`)",
                        entry.raw_line
                    ));
                }
            }
        }
        _ => {}
    }

    Ok(())
}

/// Check if Lean `Instr` repr is consistent with llvm-objdump mnemonic & operands.
/// Returns `Ok(())` if consistent, `Err(reason)` on mismatch.
fn check_match(repr: &str, width: usize, entry: &DisasmEntry) -> Result<(), String> {
    if entry.width != width {
        return Err(format!(
            "width mismatch: lean={width} objdump={} ({})",
            entry.width, entry.raw_line
        ));
    }
    let m = base_mnem(&entry.mnemonic);
    if m.starts_with('<') || m.starts_with('.') || m == "udf" {
        return Err(format!("objdump rejected/undefined: {}", entry.raw_line));
    }
    let ctor = lean_ctor(repr);
    let ok = match ctor {
        "movImm" => matches!(m.as_str(), "mov" | "movs" | "movw"),
        "movt" => m == "movt",
        "movReg" => matches!(m.as_str(), "mov" | "movs"),
        "mvnImm" | "mvnReg" => matches!(m.as_str(), "mvn" | "mvns"),
        "adr" => matches!(m.as_str(), "adr" | "subw" | "addw"),
        "addImm" | "addReg" => matches!(m.as_str(), "add" | "adds" | "addw"),
        "subImm" | "subReg" => matches!(m.as_str(), "sub" | "subs" | "subw"),
        "rsbImm" | "rsbReg" => matches!(m.as_str(), "rsb" | "rsbs" | "neg" | "negs"),
        "adcReg" => matches!(m.as_str(), "adc" | "adcs"),
        "sbcReg" => matches!(m.as_str(), "sbc" | "sbcs"),
        "cmpImm" | "cmpReg" => m == "cmp",
        "cmnImm" | "cmnReg" => m == "cmn",
        "tstImm" | "tstReg" => m == "tst",
        "logImm" | "logReg" => {
            if repr.contains("LogOp.and_") {
                matches!(m.as_str(), "and" | "ands")
            } else if repr.contains("LogOp.bic") {
                matches!(m.as_str(), "bic" | "bics")
            } else if repr.contains("LogOp.orr") {
                matches!(m.as_str(), "orr" | "orrs")
            } else if repr.contains("LogOp.orn") {
                matches!(m.as_str(), "orn" | "orns")
            } else if repr.contains("LogOp.eor") {
                matches!(m.as_str(), "eor" | "eors")
            } else {
                false
            }
        }
        "shiftImm" | "shiftReg" => {
            if repr.contains("ShiftType.lsl") {
                matches!(m.as_str(), "lsl" | "lsls")
            } else if repr.contains("ShiftType.lsr") {
                matches!(m.as_str(), "lsr" | "lsrs")
            } else if repr.contains("ShiftType.asr") {
                matches!(m.as_str(), "asr" | "asrs")
            } else if repr.contains("ShiftType.ror") {
                matches!(m.as_str(), "ror" | "rors")
            } else {
                false
            }
        }
        "extend" => matches!(m.as_str(), "sxth" | "sxtb" | "uxth" | "uxtb"),
        "bfx" => matches!(m.as_str(), "sbfx" | "ubfx"),
        "bfc" => m == "bfc",
        "bfi" => m == "bfi",
        "sat" => matches!(m.as_str(), "ssat" | "usat"),
        "clz" => m == "clz",
        "rev" => {
            if repr.contains("RevKind.rev16") {
                m == "rev16"
            } else if repr.contains("RevKind.revsh") {
                m == "revsh"
            } else if repr.contains("RevKind.rbit") {
                m == "rbit"
            } else {
                m == "rev"
            }
        }
        "mul" => matches!(m.as_str(), "mul" | "muls"),
        "mla" => m == "mla",
        "mls" => m == "mls",
        "umull" => m == "umull",
        "smull" => m == "smull",
        "umlal" => m == "umlal",
        "smlal" => m == "smlal",
        "div" => {
            if repr.contains("div true") {
                m == "sdiv"
            } else {
                m == "udiv"
            }
        }
        "ldr" | "ldrLit" => {
            if repr.contains("MemWidth.b) true") {
                m == "ldrsb"
            } else if repr.contains("MemWidth.b) false") {
                m == "ldrb"
            } else if repr.contains("MemWidth.h) true") {
                m == "ldrsh"
            } else if repr.contains("MemWidth.h) false") {
                m == "ldrh"
            } else {
                // Single-register POP T3 is LDR.W Rt, [SP], #4
                matches!(m.as_str(), "ldr" | "pop")
            }
        }
        "str" => {
            if repr.contains("MemWidth.b") {
                m == "strb"
            } else if repr.contains("MemWidth.h") {
                m == "strh"
            } else {
                // Single-register PUSH T3 is STR.W Rt, [SP, #-4]!
                matches!(m.as_str(), "str" | "push")
            }
        }
        "ldrd" => m == "ldrd",
        "strd" => m == "strd",
        "push" => matches!(m.as_str(), "push" | "stmdb"),
        "pop" => matches!(m.as_str(), "pop" | "ldm" | "ldmia"),
        "ldm" => matches!(m.as_str(), "ldm" | "ldmia" | "pop"),
        "stm" => matches!(m.as_str(), "stm" | "stmia"),
        "b" => m == "b",
        "bCond" => matches!(
            m.as_str(),
            "beq"
                | "bne"
                | "bhs"
                | "bcs"
                | "blo"
                | "bcc"
                | "bmi"
                | "bpl"
                | "bvs"
                | "bvc"
                | "bhi"
                | "bls"
                | "bge"
                | "blt"
                | "bgt"
                | "ble"
        ),
        "cbz" => matches!(m.as_str(), "cbz" | "cbnz"),
        "bl" => m == "bl",
        "bx" => m == "bx",
        "blx" => m == "blx",
        "it" => m.starts_with("it"),
        "nop" => m == "nop",
        "smlaxy" => matches!(m.as_str(), "smlabb" | "smlabt" | "smlatb" | "smlatt"),
        "smulxy" => matches!(m.as_str(), "smulbb" | "smulbt" | "smultb" | "smultt"),
        "smuad" => matches!(m.as_str(), "smuad" | "smuadx"),
        "smlad" => matches!(m.as_str(), "smlad" | "smladx"),
        "qaddsub" => matches!(m.as_str(), "qadd" | "qdadd" | "qsub" | "qdsub"),
        "padd16" => matches!(m.as_str(), "sadd16" | "ssub16" | "uadd16" | "usub16"),
        _ => false,
    };
    if !ok {
        return Err(format!(
            "mnemonic mismatch: lean={ctor} ({repr}) vs objdump=`{}`",
            entry.raw_line
        ));
    }
    // Additional fine-grained checks on setFlags / signed / op variants
    if ctor == "extend" {
        let expect = if repr.contains("extend true true") {
            "sxth"
        } else if repr.contains("extend true false") {
            "sxtb"
        } else if repr.contains("extend false true") {
            "uxth"
        } else {
            "uxtb"
        };
        if m != expect {
            return Err(format!("extend variant mismatch: lean={expect} vs objdump={m}"));
        }
    }
    if ctor == "bfx" {
        let expect = if repr.contains("bfx true") { "sbfx" } else { "ubfx" };
        if m != expect {
            return Err(format!("bfx variant mismatch: lean={expect} vs objdump={m}"));
        }
    }
    if ctor == "sat" {
        let expect = if repr.contains("sat true") { "ssat" } else { "usat" };
        if m != expect {
            return Err(format!("sat variant mismatch: lean={expect} vs objdump={m}"));
        }
    }
    if ctor == "cbz" {
        let expect = if repr.contains("cbz true") { "cbnz" } else { "cbz" };
        if m != expect {
            return Err(format!("cbz variant mismatch: lean={expect} vs objdump={m}"));
        }
    }
    if ctor == "padd16" {
        let expect = if repr.contains("padd16 true false") {
            "sadd16"
        } else if repr.contains("padd16 true true") {
            "ssub16"
        } else if repr.contains("padd16 false false") {
            "uadd16"
        } else {
            "usub16"
        };
        if m != expect {
            return Err(format!("padd16 variant mismatch: lean={expect} vs objdump={m}"));
        }
    }
    if ctor == "qaddsub" {
        let expect = if repr.contains("qaddsub false false") {
            "qadd"
        } else if repr.contains("qaddsub false true") {
            "qdadd"
        } else if repr.contains("qaddsub true false") {
            "qsub"
        } else {
            "qdsub"
        };
        if m != expect {
            return Err(format!("qaddsub variant mismatch: lean={expect} vs objdump={m}"));
        }
    }
    if ctor == "smuad" {
        let expect = if repr.ends_with("true") { "smuadx" } else { "smuad" };
        if m != expect {
            return Err(format!("smuad variant mismatch: lean={expect} vs objdump={m}"));
        }
    }
    if ctor == "smlad" {
        let expect = if repr.ends_with("true") { "smladx" } else { "smlad" };
        if m != expect {
            return Err(format!("smlad variant mismatch: lean={expect} vs objdump={m}"));
        }
    }
    if ctor == "smlaxy" || ctor == "smulxy" {
        let prefix = if ctor == "smlaxy" { "smla" } else { "smul" };
        let toks: Vec<&str> = repr.split_whitespace().collect();
        let n_top = toks[toks.len() - 2] == "true";
        let m_top = toks[toks.len() - 1] == "true";
        let expect = format!(
            "{prefix}{}{}",
            if n_top { 't' } else { 'b' },
            if m_top { 't' } else { 'b' }
        );
        if m != expect {
            return Err(format!("{ctor} variant mismatch: lean={expect} vs objdump={m}"));
        }
    }
    check_operands(repr, entry)?;
    Ok(())
}

pub fn run_decode_audit(lean: &mut LeanRunner) -> Result<(), String> {
    let tmp_obj = Path::new("/tmp/thumb2_decode_audit.o");
    println!("=== 16-BIT EXHAUSTIVE DECODER AUDIT (0x0000..=0xE7FF, 59392 encodings) ===");
    let all16: Vec<u16> = (0u16..0xE800u16).collect();
    let dec16 = lean.decode16_batch(&all16)?;

    let mut accepted16: Vec<(u16, String, String, usize)> = Vec::new();
    let mut rejected16 = 0usize;
    let mut sys_fp16 = 0usize;
    for (&hw, res) in all16.iter().zip(dec16.iter()) {
        match res {
            LeanDecodeResult::Instr {
                feature,
                width,
                repr,
            } => {
                if feature == "base" || feature == "dsp" {
                    accepted16.push((hw, feature.clone(), repr.clone(), *width));
                } else {
                    sys_fp16 += 1;
                }
            }
            _ => rejected16 += 1,
        }
    }
    println!(
        "16-bit summary: accepted(base/dsp)={}, sys/fp={}, none={}",
        accepted16.len(),
        sys_fp16,
        rejected16
    );

    // Note: an `it` instruction changes how llvm-objdump disassembles subsequent instructions!
    // So disassemble IT instructions separately (padded with NOPs) from non-IT instructions.
    let mut non_it_16 = Vec::new();
    let mut it_16 = Vec::new();
    for item in &accepted16 {
        if lean_ctor(&item.2) == "it" {
            it_16.push(item.clone());
        } else {
            non_it_16.push(item.clone());
        }
    }

    let mut text = Vec::with_capacity(non_it_16.len() * 2);
    for (hw, _, _, _) in &non_it_16 {
        text.extend_from_slice(&hw.to_le_bytes());
    }
    let dis16 = disassemble_batch(tmp_obj, "cortex-m4", &text)?;
    let dis16_m7 = disassemble_batch(tmp_obj, "cortex-m7", &text)?;

    let mut mismatches16 = Vec::new();
    let mut m4_m7_diffs16 = 0usize;
    for (idx, (hw, _feat, repr, width)) in non_it_16.iter().enumerate() {
        let addr = (idx * 2) as u32;
        let Some(e4) = dis16.get(&addr) else {
            mismatches16.push((*hw, repr.clone(), "missing from objdump output".to_string()));
            continue;
        };
        if let Some(e7) = dis16_m7.get(&addr) {
            if e4.raw_line != e7.raw_line {
                m4_m7_diffs16 += 1;
            }
        }
        if let Err(err) = check_match(repr, *width, e4) {
            mismatches16.push((*hw, repr.clone(), err));
        }
    }
    // Check IT instructions padded with 4 NOPs (`bf00`) after each so IT state never bleeds into the next IT
    let mut it_text = Vec::with_capacity(it_16.len() * 10);
    for (hw, _, _, _) in &it_16 {
        it_text.extend_from_slice(&hw.to_le_bytes());
        for _ in 0..4 {
            it_text.extend_from_slice(&0xBF00u16.to_le_bytes());
        }
    }
    let dis_it = disassemble_batch(tmp_obj, "cortex-m4", &it_text)?;
    for (idx, (hw, _feat, repr, width)) in it_16.iter().enumerate() {
        let addr = (idx * 10) as u32;
        let Some(e4) = dis_it.get(&addr) else {
            mismatches16.push((*hw, repr.clone(), "missing IT from objdump".to_string()));
            continue;
        };
        if let Err(err) = check_match(repr, *width, e4) {
            mismatches16.push((*hw, repr.clone(), err));
        }
    }
    println!(
        "16-bit mismatches vs llvm-objdump: {} (M4 vs M7 diffs: {})",
        mismatches16.len(),
        m4_m7_diffs16
    );
    for (hw, repr, err) in mismatches16.iter().take(40) {
        println!("  [16-bit MISMATCH] hw=0x{:04x}: {} | lean={}", hw, err, repr);
    }

    // =========================================================================
    // 32-BIT RANDOMIZED + STRATIFIED DECODER AUDIT
    // =========================================================================
    println!("\n=== 32-BIT RANDOMIZED + STRATIFIED DECODER AUDIT ===");
    let mut rng = Rng::new(0xDEAD_BEEF_CAFE_BABE);
    let mut candidates: Vec<(u16, u16)> = Vec::with_capacity(300_000);

    // 1) 120,000 uniformly random wide encodings (hw1 in 0xE800..=0xFFFF)
    for _ in 0..120_000 {
        let hw1 = 0xE800u16 + (rng.next_u16() % 0x1800);
        let hw2 = rng.next_u16();
        candidates.push((hw1, hw2));
    }

    // 2) Stratified samples targeting every 32-bit family + boundary bit patterns
    let boundary_regs: [u32; 7] = [0, 1, 7, 8, 12, 13, 15];
    let families: &[(u32, u32)] = &[
        // (mask, fixed_bits) over 32-bit w = (hw1 << 16) | hw2
        (0xFE40_0000, 0xE800_0000), // Load/store multiple
        (0xFE40_0000, 0xE840_0000), // Load/store dual / excl / tb
        (0xFE00_8000, 0xEA00_0000), // DP shifted register
        (0xFA00_8000, 0xF000_0000), // DP modified imm
        (0xFA00_8000, 0xF200_0000), // DP plain imm (addw/subw/movw/movt/ssat/usat/bfx/bfc/bfi)
        (0xF800_8000, 0xF000_8000), // Branches and misc control
        (0xFE00_0000, 0xF800_0000), // Load/store single
        (0xFF00_F000, 0xFA00_F000), // DP register (shifts, extend, padd16, qadd, rev, clz)
        (0xFF80_00C0, 0xFB00_0000), // Multiply & DSP halfword/dual
        (0xFF80_0000, 0xFB80_0000), // Long multiply & divide
        // Targeted narrow-bitmask families for high constructor coverage:
        (0xFFEF_F0F0, 0xEA4F_0000), // MOV.W / MOVS.W (T3)
        (0xFFF0_F0C0, 0xFA90_F080), // REV / REV16 / RBIT / REVSH (T2)
        (0xFFF0_F0F0, 0xFAB0_F080), // CLZ
        (0xFFD0_F0F0, 0xFB90_F0F0), // SDIV / UDIV
        (0xFFFF_8020, 0xF36F_0000), // BFC
        (0xFFF0_F0F0, 0xFB00_F000), // MUL.W (T2)
        (0xFFF0_F0C0, 0xFA80_F080), // QADD / QDADD / QSUB / QDSUB
        (0xFF90_F0B0, 0xFA10_F000), // SADD16 / SSUB16 / UADD16 / USUB16
    ];
    for &(mask, fixed) in families {
        for i in 0..12_000 {
            let mut w = (rng.next_u32() & !mask) | fixed;
            // For REV/CLZ, also force Rn == Rm on half the samples
            if fixed == 0xFA90_F080 || fixed == 0xFAB0_F080 {
                let rm = w & 0xF;
                w = (w & !0x000F_0000) | (rm << 16);
            } else if i % 2 == 0 {
                let rn = rng.pick(&boundary_regs);
                let rd = rng.pick(&boundary_regs);
                let rm = rng.pick(&boundary_regs);
                w = (w & !0x000F_0F0F) | (rn << 16) | (rd << 8) | rm;
                if i % 4 == 0 {
                    let rt = rng.pick(&boundary_regs);
                    w = (w & !0x0000_F000) | (rt << 12);
                }
                // Re-apply fixed mask so targeted encodings stay intact
                w = (w & !mask) | fixed;
            }
            let hw1 = (w >> 16) as u16;
            let hw2 = (w & 0xFFFF) as u16;
            if hw1 >= 0xE800 {
                candidates.push((hw1, hw2));
            }
        }
    }

    // 3) Deliberate edge-case encodings in DP modified immediate (`imm8 = 0, op = 1/2/3`)
    for op in [0b0000u32, 0b0001, 0b0010, 0b0011, 0b0100, 0b1000, 0b1101, 0b1110] {
        for imm3 in [1u32, 2, 3] {
            for s in [0u32, 1] {
                let rn = if op == 0b0010 || op == 0b0011 { 15 } else { 1 };
                let hw1 = (0xF000 | (op << 5) | (s << 4) | rn) as u16;
                let hw2 = ((imm3 << 12) | (0 << 8) | 0x00) as u16;
                candidates.push((hw1, hw2));
            }
        }
    }

    // Deduplicate and query Lean in chunks of 20,000
    candidates.sort_unstable();
    candidates.dedup();
    println!("Testing {} unique 32-bit encodings...", candidates.len());

    let mut accepted32: Vec<(u16, u16, String, String, usize)> = Vec::new();
    let mut sys_fp32 = 0usize;
    let mut rejected32 = 0usize;
    let mut ctor_counts: BTreeMap<String, usize> = BTreeMap::new();

    for chunk in candidates.chunks(20_000) {
        let res = lean.decode32_batch(chunk)?;
        for (&(hw1, hw2), r) in chunk.iter().zip(res.iter()) {
            match r {
                LeanDecodeResult::Instr {
                    feature,
                    width,
                    repr,
                } => {
                    if feature == "base" || feature == "dsp" {
                        *ctor_counts.entry(lean_ctor(repr).to_string()).or_default() += 1;
                        accepted32.push((hw1, hw2, feature.clone(), repr.clone(), *width));
                    } else {
                        sys_fp32 += 1;
                    }
                }
                _ => rejected32 += 1,
            }
        }
    }
    println!(
        "32-bit summary: accepted(base/dsp)={}, sys/fp={}, none={}",
        accepted32.len(),
        sys_fp32,
        rejected32
    );
    println!("32-bit accepted constructor coverage ({} ctors):", ctor_counts.len());
    for (k, v) in &ctor_counts {
        print!(" {k}={v}");
    }
    println!();

    // Disassemble all accepted 32-bit encodings via llvm-objdump (M4 & M7)
    let mut text32 = Vec::with_capacity(accepted32.len() * 4);
    for (hw1, hw2, _, _, _) in &accepted32 {
        text32.extend_from_slice(&hw1.to_le_bytes());
        text32.extend_from_slice(&hw2.to_le_bytes());
    }
    let dis32 = disassemble_batch(tmp_obj, "cortex-m4", &text32)?;
    let dis32_m7 = disassemble_batch(tmp_obj, "cortex-m7", &text32)?;

    let mut mismatches32 = Vec::new();
    let mut m4_m7_diffs32 = 0usize;
    let mut mismatch_buckets: BTreeMap<String, Vec<(u16, u16, String, String)>> = BTreeMap::new();

    for (idx, (hw1, hw2, _feat, repr, width)) in accepted32.iter().enumerate() {
        let addr = (idx * 4) as u32;
        let Some(e4) = dis32.get(&addr) else {
            let msg = "missing from objdump output".to_string();
            mismatches32.push((*hw1, *hw2, repr.clone(), msg.clone()));
            mismatch_buckets
                .entry(lean_ctor(repr).to_string())
                .or_default()
                .push((*hw1, *hw2, repr.clone(), msg));
            continue;
        };
        if let Some(e7) = dis32_m7.get(&addr) {
            if e4.raw_line != e7.raw_line {
                m4_m7_diffs32 += 1;
            }
        }
        if let Err(err) = check_match(repr, *width, e4) {
            mismatches32.push((*hw1, *hw2, repr.clone(), err.clone()));
            mismatch_buckets
                .entry(lean_ctor(repr).to_string())
                .or_default()
                .push((*hw1, *hw2, repr.clone(), err));
        }
    }

    println!(
        "32-bit mismatches vs llvm-objdump: {} (M4 vs M7 diffs: {})",
        mismatches32.len(),
        m4_m7_diffs32
    );
    for (bucket, items) in &mismatch_buckets {
        println!("  Bucket `{bucket}`: {} mismatches; samples:", items.len());
        for (hw1, hw2, repr, err) in items.iter().take(5) {
            println!("    hw1=0x{:04x} hw2=0x{:04x}: {} | lean={}", hw1, hw2, err, repr);
        }
    }

    let _ = fs::remove_file(tmp_obj);
    Ok(())
}
