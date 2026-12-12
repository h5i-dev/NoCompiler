//! Static ELF executables: the checks the scans need (static, no relocation sections, program
//! headers in one LOAD segment), the bytes at a virtual address, and the loadable text the
//! analyses walk. The program header table itself is read by `nocompiler_rv::elf`.

#[derive(PartialEq, Eq)]
pub(crate) struct Seg {
    pub(crate) vaddr: u64,
    pub(crate) off: u64,
    pub(crate) filesz: u64,
    pub(crate) memsz: u64,
    pub(crate) flags: u32,
}

pub(crate) struct ElfFile {
    pub(crate) machine: u16,
    pub(crate) bytes: Vec<u8>,
    pub(crate) entry: u64,
    pub(crate) phdr: u64,
    pub(crate) phnum: u64,
    pub(crate) segs: Vec<Seg>,
}

pub(crate) fn rd(b: &[u8], at: usize, n: usize) -> Result<u64, String> {
    let s = b.get(at..at + n).ok_or("truncated ELF")?;
    Ok(s.iter().rev().fold(0u64, |a, &x| (a << 8) | x as u64))
}

pub(crate) fn parse_elf(bytes: Vec<u8>) -> Result<ElfFile, String> {
    let b = &bytes[..];
    if b.len() < 64 || &b[0..4] != b"\x7fELF" {
        return Err("not an ELF file".into());
    }
    if b[4] != 2 || b[5] != 1 {
        return Err("not a little-endian ELF64 file".into());
    }
    if rd(b, 16, 2)? != 2 {
        return Err("not ET_EXEC: only static executables are supported".into());
    }
    let machine = rd(b, 18, 2)? as u16;
    if !matches!(machine, 243 | 183) {
        return Err(format!(
            "unsupported ELF e_machine {machine}: expected RISC-V (243) or AArch64 (183)"
        ));
    }
    let entry = rd(b, 24, 8)?;
    let phoff = rd(b, 32, 8)?;
    let shoff = rd(b, 40, 8)?;
    let phnum = rd(b, 56, 2)?;
    let shnum = rd(b, 60, 2)?;
    if rd(b, 54, 2)? != 56 {
        return Err("unexpected program header size".into());
    }
    let headers =
        nocompiler_rv::elf::program_headers(b).map_err(|_| "truncated ELF".to_string())?;
    let mut segs = Vec::new();
    for p in &headers {
        match p.kind {
            1 => segs.push(Seg {
                flags: p.flags,
                off: p.offset,
                vaddr: p.vaddr,
                filesz: p.filesz,
                memsz: p.memsz,
            }),
            2 => return Err("PT_DYNAMIC: only static executables are supported".into()),
            3 => return Err("PT_INTERP: only static executables are supported".into()),
            _ => {}
        }
    }
    if shoff != 0 {
        for i in 0..shnum {
            let s = (shoff + 64 * i) as usize;
            let ty = rd(b, s + 4, 4)?;
            if ty == 4 || ty == 9 {
                return Err(
                    "the file has a relocation section (.rela/.rel): the address-taken scan \
                     needs an image without relocations"
                        .into(),
                );
            }
        }
    }
    let holder: Vec<&Seg> = segs
        .iter()
        .filter(|s| s.off <= phoff && phoff < s.off + s.filesz)
        .collect();
    let [s] = holder[..] else {
        return Err("the program headers are not in exactly one LOAD segment".into());
    };
    let phdr = s.vaddr + phoff - s.off;
    Ok(ElfFile {
        machine,
        bytes,
        entry,
        phdr,
        phnum,
        segs,
    })
}

/// The text segment as a reader of halfwords and words at virtual addresses.
pub(crate) struct Text<'a> {
    pub(crate) bytes: &'a [u8],
    pub(crate) base: u64,
    pub(crate) off: u64,
    pub(crate) size: u64,
}

impl Text<'_> {
    pub(crate) fn get(&self, va: u64, n: u64) -> Option<u32> {
        if va < self.base || va.checked_add(n)? > self.base.checked_add(self.size)? {
            return None;
        }
        let at = usize::try_from(self.off.checked_add(va - self.base)?).ok()?;
        rd(self.bytes, at, n as usize).ok().map(|v| v as u32)
    }
}

pub(crate) fn hex(v: u64) -> String {
    format!("0x{v:x}")
}

pub(crate) fn parse_hex(s: &str) -> Result<u64, String> {
    u64::from_str_radix(s.trim_start_matches("0x"), 16).map_err(|_| format!("bad hex address {s}"))
}
