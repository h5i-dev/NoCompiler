//! Finite candidates for word-width RV64 register calls. The emitted graph still needs a
//! reached-edge proof. In particular, seeing a callee address in the ELF is not such a proof.

use std::collections::{BTreeMap, BTreeSet};

use nocompiler_rv::isa::{Instr, Reg, decode};

use super::{
    dead::returns_to,
    rv64::{fetch, upper},
};
use crate::deployment::elf::{Text, parse_hex};

#[derive(Default)]
pub(crate) struct IndirectCalls {
    by_site: BTreeMap<u64, BTreeSet<u64>>,
    returns: BTreeMap<u64, BTreeSet<u64>>,
}

pub(crate) fn parse_edge(s: &str) -> Result<(u64, u64), String> {
    let (source, target) = s.split_once(':').ok_or("expected SOURCE:ENTRY (hex)")?;
    Ok((parse_hex(source)?, parse_hex(target)?))
}

impl IndirectCalls {
    pub(crate) fn new(
        text: &Text,
        functions: &[(u64, u64)],
        pairs: &[(u64, u64)],
    ) -> Result<Self, String> {
        let mut calls = Self::default();
        for &(pc, entry) in pairs {
            if pc & 1 != 0
                || !matches!(fetch(text, pc), Some((4, raw)) if matches!(decode(raw), Some(Instr::Jalr(Reg(1), _, _))))
            {
                return Err(format!(
                    "indirect call source {pc:#x} is not a word-width jalr ra"
                ));
            }
            if entry & 1 != 0
                || !functions.iter().any(|&(start, _)| start == entry)
                || fetch(text, entry).is_none()
            {
                return Err(format!(
                    "indirect call target {entry:#x} is not a function entry in the text"
                ));
            }
            calls.by_site.entry(pc).or_default().insert(entry);
            calls.returns.entry(entry).or_default().insert(pc + 4);
        }
        Ok(calls)
    }

    pub(crate) fn targets(&self, text: &Text, pc: u64) -> Option<BTreeSet<u64>> {
        let mut out = self.by_site.get(&pc).cloned().unwrap_or_default();
        if let Some((4, raw)) = fetch(text, pc)
            && let Some(Instr::Jalr(Reg(1), Reg(1), off)) = decode(raw)
            && let Some(p) = pc.checked_sub(4)
            && let Some((4, hi)) = fetch(text, p)
            && let Some(Instr::Auipc(Reg(1), imm)) = decode(hi)
        {
            out.insert(
                p.wrapping_add_signed(upper(imm.value))
                    .wrapping_add_signed(off.signed())
                    & !1,
            );
        }
        (!out.is_empty()).then_some(out)
    }

    pub(crate) fn successors(
        &self,
        text: &Text,
        functions: &[(u64, u64)],
        pc: u64,
    ) -> Option<BTreeSet<u64>> {
        let is_return = match fetch(text, pc)? {
            (2, 0x8082) => true, // c.jr ra
            (4, raw) => {
                matches!(decode(raw), Some(Instr::Jalr(Reg(0), Reg(1), off)) if off.signed() == 0)
            }
            _ => false,
        };
        if !is_return {
            return self.targets(text, pc);
        }
        let out: BTreeSet<_> = functions
            .iter()
            .filter(|&&(start, size)| start <= pc && pc - start < size)
            .filter_map(|&(start, _)| {
                returns_to(text, text.base, text.base + text.size, start, self)
            })
            .flatten()
            .collect();
        (!out.is_empty()).then_some(out)
    }

    pub(crate) fn return_sites(&self, entry: u64) -> impl Iterator<Item = u64> + '_ {
        self.returns.get(&entry).into_iter().flatten().copied()
    }

    pub(crate) fn links(&self) -> impl Iterator<Item = (u64, u64, u64)> + '_ {
        self.by_site
            .iter()
            .flat_map(|(&pc, targets)| targets.iter().map(move |&entry| (pc, entry, pc + 4)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::deployment::analysis::{dead, dead_stack};

    #[test]
    fn indirect_call_and_return_propagate_both_maps() {
        // jalr ra, a2; j out of text; ret
        let bytes: Vec<_> = [0x000600e7u32, 0x0080006f, 0x00008067]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
        let text = Text {
            bytes: &bytes,
            base: 0x1000,
            off: 0,
            size: bytes.len() as u64,
        };
        let functions = [(0x1008, 4)];
        let calls = IndirectCalls::new(&text, &functions, &[(0x1000, 0x1008)]).unwrap();
        assert_eq!(
            calls.links().collect::<Vec<_>>(),
            vec![(0x1000, 0x1008, 0x1004)]
        );

        let dead = dead::dead_map_xs(
            &text,
            &functions,
            &[(0x1000, BTreeSet::from([13]))],
            &[],
            &calls,
        )
        .unwrap();
        assert_eq!(dead.1, vec![0x1000, 0x1008]);
        assert!(dead.0.contains(&(0x1004, vec![13])));

        let stack = dead_stack::stack_map_s(
            &text,
            &functions,
            &[(0x1000, vec![(-16, 0)])],
            &dead.0,
            &[],
            &calls,
        )
        .unwrap();
        assert_eq!(stack.xj, vec![0x1000, 0x1008]);
        assert!(stack.map.contains(&(0x1004, vec![(-16, 0)])));

        assert!(IndirectCalls::new(&text, &functions, &[(0x1004, 0x1008)]).is_err());
        assert!(IndirectCalls::new(&text, &functions, &[(0x1000, 0x1004)]).is_err());
    }
}
