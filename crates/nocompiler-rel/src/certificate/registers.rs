//! Register names in certificate text, per ISA ([`Target`]).

pub const REGS: [&str; 32] = [
    "zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1", "a0", "a1", "a2", "a3", "a4",
    "a5", "a6", "a7", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "t3", "t4",
    "t5", "t6",
];

/// AArch64 register names in the certificate's numbering: x0 to x30, and 31 is sp.
pub const REGS_A64: [&str; 32] = [
    "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14",
    "x15", "x16", "x17", "x18", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27",
    "x28", "x29", "x30", "sp",
];

/// Thumb-2 / AAPCS32 register names in the certificate's numbering: r0..r12, sp (13), lr (14).
pub const REGS_THUMB: [&str; 32] = [
    "r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "r8", "r9", "r10", "r11", "r12", "sp", "lr",
    "pc", "r16", "r17", "r18", "r19", "r20", "r21", "r22", "r23", "r24", "r25", "r26", "r27",
    "r28", "r29", "r30", "r31",
];

/// The ISA whose register names a certificate's text uses (`x0`..`x30`/`sp` on AArch64,
/// `r0`..`r14` on Thumb-2, the RISC-V ABI names otherwise) is the typed checker's [`Target`]
/// (one enum for the verified ISAs). Every parse and print of certificate text takes it explicitly.
pub use nocompiler_typed::target::Target;

/// Register names in certificate text.
pub trait CertRegisters: Copy {
    /// The name of register `i` in certificate text.
    fn regname(self, i: usize) -> &'static str;
    /// A register by ABI name, `fp` or `xN` (AArch64: `xN`, `sp`, `fp` = x29, `lr` = x30;
    /// Thumb-2: `r0`..`r14`, `sp` = 13, `lr` = 14, `ip` = 12, `fp` = 11).
    fn regidx(self, n: &str) -> Option<u64>;
}

impl CertRegisters for Target {
    fn regname(self, i: usize) -> &'static str {
        match self {
            Target::Aarch64 => REGS_A64[i],
            Target::Thumb => REGS_THUMB[i],
            Target::Riscv64 => REGS[i],
        }
    }

    fn regidx(self, n: &str) -> Option<u64> {
        match self {
            Target::Aarch64 => match n {
                "sp" => Some(31),
                "fp" => Some(29),
                "lr" => Some(30),
                _ => n
                    .strip_prefix('x')
                    .and_then(|d| d.parse::<u64>().ok())
                    .filter(|i| *i < 31 && !n[1..].starts_with('+')),
            },
            Target::Thumb => Target::Thumb.parse_reg(n).map(|r| u64::from(r.0)),
            Target::Riscv64 => {
                if n == "fp" {
                    return Some(8);
                }
                if let Some(i) = REGS.iter().position(|r| *r == n) {
                    return Some(i as u64);
                }
                n.strip_prefix('x')
                    .and_then(|d| d.parse::<u64>().ok())
                    .filter(|i| *i < 32 && !n[1..].starts_with('+'))
            }
        }
    }
}
