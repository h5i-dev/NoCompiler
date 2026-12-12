//! Candidate RV64 code address origins in a static executable.

use std::{fs, process::ExitCode};

use clap::Args;
use nocompiler_rv::isa::{Instr, Reg, decode};
use serde_json::{Value, json};

use super::rv64::{fetch, low_of, upper_of};
use crate::deployment::elf::{Text, parse_elf, parse_hex};

#[derive(Args)]
pub struct AddrOriginsArgs {
    /// Static RV64 ELF image
    elf: String,
    /// Target interval LO:HI in hex (half open). Defaults to the executable LOAD ranges.
    #[arg(long = "targets", value_parser = parse_range)]
    targets: Vec<(u64, u64)>,
}

fn parse_range(value: &str) -> Result<(u64, u64), String> {
    let (lo, hi) = value.split_once(':').ok_or("expected LO:HI")?;
    let (lo, hi) = (parse_hex(lo)?, parse_hex(hi)?);
    if lo >= hi {
        return Err("expected a nonempty target interval".into());
    }
    Ok((lo, hi))
}

impl AddrOriginsArgs {
    pub(crate) fn run(self) -> ExitCode {
        match self.origins() {
            Ok(result) => {
                println!("{result}");
                ExitCode::SUCCESS
            }
            Err(message) => {
                eprintln!("{}: {message}", self.elf);
                ExitCode::FAILURE
            }
        }
    }

    fn origins(&self) -> Result<Value, String> {
        let elf = parse_elf(fs::read(&self.elf).map_err(|error| error.to_string())?)?;
        if elf.machine != 243 {
            return Err("expected RV64 ELF".into());
        }
        let mut executable = Vec::new();
        for segment in &elf.segs {
            if segment.flags & 1 != 0 {
                let hi = segment
                    .vaddr
                    .checked_add(segment.filesz)
                    .ok_or("virtual range overflows")?;
                executable.push((segment.vaddr, hi));
            }
        }
        let targets = if self.targets.is_empty() {
            &executable
        } else {
            &self.targets
        };
        let selected = |address| {
            targets
                .iter()
                .any(|&(lo, hi)| lo <= address && address < hi)
        };
        let mut uppers = Vec::new();
        let mut consumed_uppers = Vec::new();
        let mut pairs = Vec::new();
        let mut links = Vec::new();
        let mut pointers = Vec::new();
        for segment in &elf.segs {
            let end = segment
                .off
                .checked_add(segment.filesz)
                .ok_or("file range overflows")?;
            let bytes = elf
                .bytes
                .get(segment.off as usize..end as usize)
                .ok_or("truncated LOAD")?;
            let end_address = segment
                .vaddr
                .checked_add(segment.filesz)
                .ok_or("virtual range overflows")?;
            for (offset, value) in bytes.windows(4).enumerate() {
                let value = u32::from_le_bytes(value.try_into().unwrap());
                if selected(u64::from(value) & !1) {
                    pointers.push(json!([segment.off + offset as u64, 4, value]));
                }
            }
            for (offset, value) in bytes.windows(8).enumerate() {
                let value = u64::from_le_bytes(value.try_into().unwrap());
                if selected(value & !1) {
                    pointers.push(json!([segment.off + offset as u64, 8, value]));
                }
            }
            if segment.flags & 1 == 0 {
                continue;
            }
            if segment.filesz == 0 {
                continue;
            }
            let text = Text {
                bytes: &elf.bytes,
                base: segment.vaddr,
                off: segment.off,
                size: segment.filesz,
            };
            for pc in ((segment.vaddr + (segment.vaddr & 1))..end_address).step_by(2) {
                let Some((width, raw)) = fetch(&text, pc) else {
                    continue;
                };
                let next = pc + width;
                if link_ra(width, raw) && selected(next) {
                    links.push(json!([pc, next]));
                }
                let Some((reg, upper)) = upper_of(&text, pc).filter(|&(reg, _)| reg != 0) else {
                    continue;
                };
                let upper_selected = selected(upper & !1);
                if upper_selected {
                    uppers.push(json!([pc, upper]));
                }
                if let Some((base, offset, dest, jump)) = low_of(&text, next)
                    && reg == base
                    && let Some((low_width, low_raw)) = fetch(&text, next)
                {
                    let sum = upper.wrapping_add_signed(offset);
                    let (target, kind) = pair_result(low_width, low_raw, sum, jump);
                    if selected(target & !1) {
                        pairs.push(json!([pc, next, target, kind]));
                    }
                    if jump && dest == reg && (upper_selected || selected(target)) {
                        consumed_uppers.push(json!({
                            "upper_pc": pc,
                            "jump_pc": next,
                            "register": reg,
                            "upper_value": upper,
                            "target": target,
                            "link": next + low_width,
                        }));
                    }
                }
            }
        }
        Ok(json!({
            "targets": targets,
            "upper_immediates": uppers,
            "consumed_upper_immediates": consumed_uppers,
            "immediate_pairs": pairs,
            "ra_links": links,
            "file_pointer_candidates": pointers,
        }))
    }
}

fn pair_result(width: u64, raw: u32, sum: u64, jump: bool) -> (u64, &'static str) {
    if jump {
        return (sum & !1, "jump");
    }
    let sign_extended_word = || (sum as i32 as i64) as u64;
    if width == 4 {
        match decode(raw) {
            Some(Instr::Addiw(..)) => (sign_extended_word(), "address"),
            Some(Instr::Load(..)) => (sum, "load_address"),
            _ => (sum, "address"),
        }
    } else if raw & 3 == 1 && raw >> 13 == 1 {
        (sign_extended_word(), "address")
    } else {
        (sum, "address")
    }
}

fn link_ra(width: u64, raw: u32) -> bool {
    if width == 4 {
        matches!(
            decode(raw),
            Some(Instr::Jal(Reg(1), _) | Instr::Jalr(Reg(1), _, _))
        )
    } else {
        // c.jalr, excluding c.ebreak and c.add.
        raw & 0xf07f == 0x9002 && raw & 0x0f80 != 0
    }
}
