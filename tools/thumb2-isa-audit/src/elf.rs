use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

use crate::lean::ArchState;

pub const SEG_BASE: u32 = 0x0001_0000;
pub const SEG_SIZE: usize = 0x0002_0000; // 128 KiB: 0x00010000 .. 0x00030000

pub const ENTRY_ADDR: u32 = 0x0001_0100;
pub const EPILOGUE_SP_0: u32 = 0x0001_0200; // stop_idx = 0 (stop_idx = 1 at +16)
pub const EPILOGUE_SP_COMMON: u32 = 0x0001_0220;

pub const EPILOGUE_R11_0: u32 = 0x0001_0300;
pub const EPILOGUE_R11_COMMON: u32 = 0x0001_0320;

pub const INIT_STATE_ADDR: u32 = 0x0001_1000; // 64 bytes: r0..r14, flags
pub const R11_SCRATCH_ADDR: u32 = 0x0001_1200; // 16 bytes for r11-save mode

pub const CODE_BASE: u32 = 0x0001_2000;
pub const DATA_BASE: u32 = 0x0002_0000;
pub const DATA_LEN: usize = 0x100; // 256 bytes
pub const STACK_BASE: u32 = 0x0002_4780;
pub const STACK_LEN: usize = 0x100; // 256 bytes (sp defaults to 0x00024800)
pub const DEFAULT_SP: u32 = 0x0002_4800;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SaveMode {
    ViaSp,
    ViaR11,
}

#[derive(Debug, Clone)]
pub struct QemuResult {
    pub state: ArchState,
    pub raw_apsr: u32,
    pub data_mem: Vec<u8>,
    pub stack_mem: Vec<u8>,
}

#[derive(Debug, Clone)]
pub enum QemuOutcome {
    Ok(QemuResult),
    Signal(i32),
    ExitNonZero(i32, String),
}

pub struct Stubs {
    prologue: Vec<u8>,
    epi_sp_common: Vec<u8>,
    epi_r11_common: Vec<u8>,
}

impl Stubs {
    pub fn build() -> Result<Self, String> {
        // Prologue: loads flags + r0..r14 from INIT_STATE_ADDR, then falls through to a 4-byte B.W placed right after it
        let prologue_asm = r#"
.syntax unified
.thumb
    movw r12, #0x1000
    movt r12, #0x0001
    ldr.w r0, [r12, #60]
    msr apsr_nzcvq, r0
    ldr.w sp, [r12, #52]
    ldr.w lr, [r12, #56]
    ldm.w r12, {r0-r11}
    ldr.w r12, [r12, #48]
"#;
        // Common epilogue (ViaSp): r0 saved at [sp, #-248], apsr saved at [sp, #-244], stop_idx saved at [sp, #-240]
        let epi_sp_asm = r#"
.syntax unified
.thumb
    mrs r0, apsr
    str r0, [sp, #-244]
    movw r0, #0x1104
    movt r0, #0x0001
    stm.w r0, {r1-r12}
    str.w sp, [r0, #48]
    str.w lr, [r0, #52]
    ldr r1, [sp, #-248]
    str r1, [r0, #-4]
    ldr r1, [sp, #-244]
    str.w r1, [r0, #56]
    ldr r1, [sp, #-240]
    str.w r1, [r0, #60]
    movs r0, #1
    movw r1, #0x1100
    movt r1, #0x0001
    movs r2, #68
    movs r7, #4
    svc #0
    movs r0, #1
    movw r1, #0x0000
    movt r1, #0x0002
    movw r2, #0x0100
    movs r7, #4
    svc #0
    movs r0, #1
    movw r1, #0x4780
    movt r1, #0x0002
    movw r2, #0x0100
    movs r7, #4
    svc #0
    movs r0, #0
    movs r7, #1
    svc #0
"#;
        // Common epilogue (ViaR11): r0 saved at [r11, #0], stop_idx saved at [r11, #8]
        let epi_r11_asm = r#"
.syntax unified
.thumb
    mrs r0, apsr
    str.w r0, [r11, #4]
    movw r0, #0x1104
    movt r0, #0x0001
    stm.w r0, {r1-r12}
    str.w sp, [r0, #48]
    str.w lr, [r0, #52]
    ldr.w r1, [r11, #0]
    str r1, [r0, #-4]
    ldr.w r1, [r11, #4]
    str.w r1, [r0, #56]
    ldr.w r1, [r11, #8]
    str.w r1, [r0, #60]
    movs r0, #1
    movw r1, #0x1100
    movt r1, #0x0001
    movs r2, #68
    movs r7, #4
    svc #0
    movs r0, #1
    movw r1, #0x0000
    movt r1, #0x0002
    movw r2, #0x0100
    movs r7, #4
    svc #0
    movs r0, #1
    movw r1, #0x4780
    movt r1, #0x0002
    movw r2, #0x0100
    movs r7, #4
    svc #0
    movs r0, #0
    movs r7, #1
    svc #0
"#;
        Ok(Self {
            prologue: assemble_thumb2(prologue_asm)?,
            epi_sp_common: assemble_thumb2(epi_sp_asm)?,
            epi_r11_common: assemble_thumb2(epi_r11_asm)?,
        })
    }
}

/// Assemble Thumb-2 assembly text into raw machine bytes using llvm-mc (-filetype=obj)
/// and extracting the `.text` section so all local labels, branches, and literal pools resolve cleanly.
pub fn assemble_thumb2(asm: &str) -> Result<Vec<u8>, String> {
    let mut child = Command::new("llvm-mc")
        .args([
            "-triple=thumbv7em-none-eabi",
            "-mcpu=cortex-m4",
            "-filetype=obj",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("llvm-mc spawn: {e}"))?;
    {
        let mut stdin = child.stdin.take().unwrap();
        stdin
            .write_all(asm.as_bytes())
            .map_err(|e| format!("llvm-mc stdin: {e}"))?;
    }
    let out = child
        .wait_with_output()
        .map_err(|e| format!("llvm-mc wait: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "llvm-mc failed: {}\nASM:\n{}",
            String::from_utf8_lossy(&out.stderr),
            asm
        ));
    }
    extract_text_from_elf32(&out.stdout)
}

fn extract_text_from_elf32(buf: &[u8]) -> Result<Vec<u8>, String> {
    if buf.len() < 52 || &buf[0..4] != b"\x7fELF" {
        return Err("invalid ELF32 from llvm-mc".into());
    }
    let shoff = u32::from_le_bytes(buf[32..36].try_into().unwrap()) as usize;
    let shentsize = u16::from_le_bytes(buf[46..48].try_into().unwrap()) as usize;
    let shnum = u16::from_le_bytes(buf[48..50].try_into().unwrap()) as usize;
    let shstrndx = u16::from_le_bytes(buf[50..52].try_into().unwrap()) as usize;
    let str_sh = shoff + shstrndx * shentsize;
    let str_off = u32::from_le_bytes(buf[str_sh + 16..str_sh + 20].try_into().unwrap()) as usize;
    let str_sz = u32::from_le_bytes(buf[str_sh + 20..str_sh + 24].try_into().unwrap()) as usize;
    let shstr = &buf[str_off..str_off + str_sz];

    for i in 0..shnum {
        let sh = shoff + i * shentsize;
        let name_off = u32::from_le_bytes(buf[sh..sh + 4].try_into().unwrap()) as usize;
        let name_end = shstr[name_off..]
            .iter()
            .position(|&b| b == 0)
            .map(|p| name_off + p)
            .unwrap_or(shstr.len());
        let name = &shstr[name_off..name_end];
        if name == b".text" {
            let off = u32::from_le_bytes(buf[sh + 16..sh + 20].try_into().unwrap()) as usize;
            let sz = u32::from_le_bytes(buf[sh + 20..sh + 24].try_into().unwrap()) as usize;
            return Ok(buf[off..off + sz].to_vec());
        }
    }
    Err("no .text section in ELF32".into())
}

/// Encode a 32-bit unconditional Thumb-2 branch `B.W` (T4) from `pc` to `target`.
pub fn encode_b_w(pc: u32, target: u32) -> [u8; 4] {
    let diff = (target as i64) - ((pc as i64) + 4);
    assert!(diff % 2 == 0, "branch target must be even");
    let imm = diff >> 1; // 24-bit signed value
    let s = ((imm >> 23) & 1) as u32;
    let i1 = ((imm >> 22) & 1) as u32;
    let i2 = ((imm >> 21) & 1) as u32;
    let j1 = (!(i1 ^ s)) & 1;
    let j2 = (!(i2 ^ s)) & 1;
    let imm10 = ((imm >> 11) & 0x3FF) as u32;
    let imm11 = (imm & 0x7FF) as u32;
    let hw1: u16 = (0xF000 | (s << 10) | imm10) as u16;
    let hw2: u16 = (0x9000 | (j1 << 13) | (j2 << 11) | imm11) as u16;
    let b1 = hw1.to_le_bytes();
    let b2 = hw2.to_le_bytes();
    [b1[0], b1[1], b2[0], b2[1]]
}

fn put_bytes(img: &mut [u8], addr: u32, data: &[u8]) {
    let off = (addr - SEG_BASE) as usize;
    img[off..off + data.len()].copy_from_slice(data);
}

fn put_u32(img: &mut [u8], addr: u32, v: u32) {
    put_bytes(img, addr, &v.to_le_bytes());
}

fn write_elf_headers(img: &mut [u8]) {
    // 32-bit ARM little-endian ELF header (52 bytes)
    let mut ehdr = [0u8; 52];
    ehdr[0..4].copy_from_slice(b"\x7fELF");
    ehdr[4] = 1; // ELFCLASS32
    ehdr[5] = 1; // ELFDATA2LSB
    ehdr[6] = 1; // EV_CURRENT
    ehdr[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    ehdr[18..20].copy_from_slice(&40u16.to_le_bytes()); // EM_ARM
    ehdr[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    ehdr[24..28].copy_from_slice(&(ENTRY_ADDR | 1).to_le_bytes()); // e_entry (Thumb bit set!)
    ehdr[28..32].copy_from_slice(&52u32.to_le_bytes()); // e_phoff
    ehdr[36..40].copy_from_slice(&0x0500_0200u32.to_le_bytes()); // EF_ARM_EABI_VER5 | EF_ARM_SOFT_FLOAT
    ehdr[40..42].copy_from_slice(&52u16.to_le_bytes()); // e_ehsize
    ehdr[42..44].copy_from_slice(&32u16.to_le_bytes()); // e_phentsize
    ehdr[44..46].copy_from_slice(&1u16.to_le_bytes()); // e_phnum
    ehdr[46..48].copy_from_slice(&40u16.to_le_bytes()); // e_shentsize (required by QEMU elf_check_ehdr!)

    // 1 PT_LOAD program header (32 bytes)
    let mut phdr = [0u8; 32];
    phdr[0..4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    phdr[4..8].copy_from_slice(&0u32.to_le_bytes()); // p_offset
    phdr[8..12].copy_from_slice(&SEG_BASE.to_le_bytes()); // p_vaddr
    phdr[12..16].copy_from_slice(&SEG_BASE.to_le_bytes()); // p_paddr
    phdr[16..20].copy_from_slice(&(SEG_SIZE as u32).to_le_bytes()); // p_filesz
    phdr[20..24].copy_from_slice(&(SEG_SIZE as u32).to_le_bytes()); // p_memsz
    phdr[24..28].copy_from_slice(&7u32.to_le_bytes()); // PF_R | PF_W | PF_X
    phdr[28..32].copy_from_slice(&0x1000u32.to_le_bytes()); // p_align

    img[0..52].copy_from_slice(&ehdr);
    img[52..84].copy_from_slice(&phdr);
}

fn make_epi_entry_sp(addr: u32, stop_idx: u8) -> Vec<u8> {
    // Save r0 without modifying flags, then save stop_idx without modifying flags:
    //   str.w r0, [sp, #-248]  (4 bytes)
    //   movw r0, #stop_idx     (4 bytes)  -- does NOT modify flags!
    //   str.w r0, [sp, #-240]  (4 bytes)
    //   b.w EPILOGUE_SP_COMMON (4 bytes)
    // Wait: 16 bytes! Let's space EPILOGUE_SP_0 and EPILOGUE_SP_1 by 16 bytes!
    let mut code = Vec::new();
    // str.w r0, [sp, #-248] = f84d 0cf8
    code.extend_from_slice(&0xf84du16.to_le_bytes());
    code.extend_from_slice(&0x0cf8u16.to_le_bytes());
    // movw r0, #stop_idx (encoding T3: f240 00xx)
    code.extend_from_slice(&0xf240u16.to_le_bytes());
    code.extend_from_slice(&(stop_idx as u16).to_le_bytes());
    // str.w r0, [sp, #-240] = f84d 0cf0
    code.extend_from_slice(&0xf84du16.to_le_bytes());
    code.extend_from_slice(&0x0cf0u16.to_le_bytes());
    let b = encode_b_w(addr + 12, EPILOGUE_SP_COMMON);
    code.extend_from_slice(&b);
    code
}

fn make_epi_entry_r11(addr: u32, stop_idx: u8) -> Vec<u8> {
    // str.w r0, [r11, #0] = f8cb 0000
    // movw r0, #stop_idx = f240 00xx
    // str.w r0, [r11, #8] = f8cb 0008
    // b.w EPILOGUE_R11_COMMON
    let mut code = Vec::new();
    code.extend_from_slice(&0xf8cbu16.to_le_bytes());
    code.extend_from_slice(&0x0000u16.to_le_bytes());
    code.extend_from_slice(&0xf240u16.to_le_bytes());
    code.extend_from_slice(&(stop_idx as u16).to_le_bytes());
    code.extend_from_slice(&0xf8cbu16.to_le_bytes());
    code.extend_from_slice(&0x0008u16.to_le_bytes());
    let b = encode_b_w(addr + 12, EPILOGUE_R11_COMMON);
    code.extend_from_slice(&b);
    code
}

pub fn run_qemu(
    stubs: &Stubs,
    cpu: &str,
    tmp_elf: &Path,
    code_pc: u32,
    code_bytes: &[u8],
    stop0_pc: u32,
    stop1_pc: Option<u32>,
    data_mem: &[u8],
    stack_mem: &[u8],
    init: &ArchState,
    save_mode: SaveMode,
) -> Result<QemuOutcome, String> {
    let mut img = vec![0u8; SEG_SIZE];
    write_elf_headers(&mut img);

    // Write prologue + branch to code_pc
    put_bytes(&mut img, ENTRY_ADDR, &stubs.prologue);
    let br_pc = ENTRY_ADDR + stubs.prologue.len() as u32;
    let br = encode_b_w(br_pc, code_pc);
    put_bytes(&mut img, br_pc, &br);

    // Epilogue entries (16 bytes each: 0x10200, 0x10210 -> common at 0x10230)
    let epi_sp_0 = EPILOGUE_SP_0;
    let epi_sp_1 = EPILOGUE_SP_0 + 16;
    let epi_r11_0 = EPILOGUE_R11_0;
    let epi_r11_1 = EPILOGUE_R11_0 + 16;
    put_bytes(&mut img, epi_sp_0, &make_epi_entry_sp(epi_sp_0, 0));
    put_bytes(&mut img, epi_sp_1, &make_epi_entry_sp(epi_sp_1, 1));
    put_bytes(&mut img, EPILOGUE_SP_COMMON, &stubs.epi_sp_common);

    put_bytes(&mut img, epi_r11_0, &make_epi_entry_r11(epi_r11_0, 0));
    put_bytes(&mut img, epi_r11_1, &make_epi_entry_r11(epi_r11_1, 1));
    put_bytes(&mut img, EPILOGUE_R11_COMMON, &stubs.epi_r11_common);

    // Initial state
    for i in 0..15 {
        put_u32(&mut img, INIT_STATE_ADDR + (i as u32) * 4, init.regs[i]);
    }
    put_u32(&mut img, INIT_STATE_ADDR + 60, init.flags);

    // Test code
    put_bytes(&mut img, code_pc, code_bytes);

    // Stop trampolines
    let (e0, e1) = match save_mode {
        SaveMode::ViaSp => (epi_sp_0, epi_sp_1),
        SaveMode::ViaR11 => (epi_r11_0, epi_r11_1),
    };
    put_bytes(&mut img, stop0_pc, &encode_b_w(stop0_pc, e0));
    if let Some(s1) = stop1_pc {
        put_bytes(&mut img, s1, &encode_b_w(s1, e1));
    }

    // Memory regions
    put_bytes(&mut img, DATA_BASE, data_mem);
    put_bytes(&mut img, STACK_BASE, stack_mem);

    fs::write(tmp_elf, &img).map_err(|e| format!("write elf: {e}"))?;
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(tmp_elf, fs::Permissions::from_mode(0o755))
            .map_err(|e| format!("chmod elf: {e}"))?;
    }

    // Check ELF header: qemu-arm requires p_vaddr >= mmap_min_addr (0x10000 is fine)
    let out = Command::new("qemu-arm")
        .args(["-cpu", cpu, tmp_elf.to_str().unwrap()])
        .output()
        .map_err(|e| format!("qemu-arm spawn: {e}"))?;
    if !out.status.success() && out.stdout.is_empty() && out.stderr.is_empty() {
        // Re-run with stderr check
    }

    use std::os::unix::process::ExitStatusExt;
    if let Some(sig) = out.status.signal() {
        return Ok(QemuOutcome::Signal(sig));
    }
    if !out.status.success() {
        return Ok(QemuOutcome::ExitNonZero(
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stderr).to_string(),
        ));
    }
    let expected_len = 68 + DATA_LEN + STACK_LEN;
    if out.stdout.len() != expected_len {
        return Err(format!(
            "qemu stdout len {} != expected {}",
            out.stdout.len(),
            expected_len
        ));
    }
    let mut regs = [0u32; 15];
    for i in 0..15 {
        regs[i] = u32::from_le_bytes(out.stdout[i * 4..i * 4 + 4].try_into().unwrap());
    }
    let raw_apsr = u32::from_le_bytes(out.stdout[60..64].try_into().unwrap());
    let stop_idx = u32::from_le_bytes(out.stdout[64..68].try_into().unwrap());
    let final_pc = if stop_idx == 1 {
        stop1_pc.unwrap_or(stop0_pc)
    } else {
        stop0_pc
    };
    let data_out = out.stdout[68..68 + DATA_LEN].to_vec();
    let stack_out = out.stdout[68 + DATA_LEN..68 + DATA_LEN + STACK_LEN].to_vec();

    Ok(QemuOutcome::Ok(QemuResult {
        state: ArchState {
            pc: final_pc,
            regs,
            flags: raw_apsr & 0xF800_0000, // N, Z, C, V, Q
            it_state: 0,
        },
        raw_apsr,
        data_mem: data_out,
        stack_mem: stack_out,
    }))
}
