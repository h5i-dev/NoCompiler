use std::path::Path;

use crate::elf::{
    assemble_thumb2, run_qemu, QemuOutcome, SaveMode, Stubs, CODE_BASE, DATA_BASE, DATA_LEN,
    DEFAULT_SP, R11_SCRATCH_ADDR, STACK_BASE, STACK_LEN,
};
use crate::lean::{to_hex, ArchState, LeanRunResult, LeanRunner};

#[derive(Debug, Clone)]
pub struct Discrepancy {
    pub suite: String,
    pub name: String,
    pub classification: String, // "CRITICAL" | "MINOR" | "HARNESS"
    pub bytes_hex: String,
    pub code_pc: u32,
    pub m4_summary: String,
    pub m7_summary: String,
    pub lean_summary: String,
    pub detail: String,
}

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
    fn pick<'a, T>(&mut self, xs: &'a [T]) -> &'a T {
        &xs[(self.next_u64() as usize) % xs.len()]
    }
}

fn default_init(code_pc: u32) -> ArchState {
    let mut regs = [0u32; 15];
    regs[0] = 0x1234_5678;
    regs[1] = 0x9ABC_DEF0;
    regs[2] = 0x0000_0001;
    regs[3] = 0xFFFF_FFFF;
    regs[4] = 0x7FFF_FFFF;
    regs[5] = 0x8000_0000;
    regs[6] = DATA_BASE;
    regs[7] = DATA_BASE + 0x40;
    regs[8] = 0x5555_AAAA;
    regs[9] = 0x0001_0002;
    regs[10] = 0x8000_8000;
    regs[11] = R11_SCRATCH_ADDR;
    regs[12] = 0xDEAD_BEEF;
    regs[13] = DEFAULT_SP;
    regs[14] = (CODE_BASE + 0x100) | 1;
    ArchState {
        pc: code_pc,
        regs,
        flags: 0,
        it_state: 0,
    }
}

fn default_data_mem() -> Vec<u8> {
    let mut v = vec![0u8; DATA_LEN];
    for (i, b) in v.iter_mut().enumerate() {
        *b = ((i * 37 + 0x13) & 0xFF) as u8;
    }
    // Put a valid Thumb target at DATA_BASE + 0x80 for indirect LDR PC tests
    let target = (CODE_BASE + 0x100) | 1;
    v[0x80..0x84].copy_from_slice(&target.to_le_bytes());
    // Put an unaligned value at DATA_BASE + 0x84 for LDR SP test
    let unaligned_sp: u32 = 0x0002_4803;
    v[0x84..0x88].copy_from_slice(&unaligned_sp.to_le_bytes());
    v
}

fn default_stack_mem() -> Vec<u8> {
    let mut v = vec![0u8; STACK_LEN];
    for (i, b) in v.iter_mut().enumerate() {
        *b = ((i * 53 + 0xA1) & 0xFF) as u8;
    }
    // At DEFAULT_SP (offset 0x80 in STACK_BASE=0x24780), place words including a valid Thumb return PC
    let w0: u32 = 0x1111_2222;
    let w1: u32 = 0x3333_4444;
    let w2: u32 = (CODE_BASE + 0x100) | 1;
    v[0x80..0x84].copy_from_slice(&w0.to_le_bytes());
    v[0x84..0x88].copy_from_slice(&w1.to_le_bytes());
    v[0x88..0x8C].copy_from_slice(&w2.to_le_bytes());
    v
}

pub struct TestCase {
    pub suite: String,
    pub name: String,
    pub code_pc: u32,
    pub code_bytes: Vec<u8>,
    pub stop0_pc: u32,
    pub stop1_pc: Option<u32>,
    pub init: ArchState,
    pub data_mem: Vec<u8>,
    pub stack_mem: Vec<u8>,
    pub save_mode: SaveMode,
    pub dsp: bool,
    pub max_steps: usize,
}

impl TestCase {
    fn from_asm(suite: &str, name: &str, asm: &str, init: ArchState) -> Result<Self, String> {
        let full = format!(".syntax unified\n.thumb\n{asm}\n");
        let bytes = assemble_thumb2(&full)?;
        let stop0 = init.pc + bytes.len() as u32;
        Ok(Self {
            suite: suite.to_string(),
            name: name.to_string(),
            code_pc: init.pc,
            code_bytes: bytes,
            stop0_pc: stop0,
            stop1_pc: None,
            init,
            data_mem: default_data_mem(),
            stack_mem: default_stack_mem(),
            save_mode: SaveMode::ViaSp,
            dsp: true,
            max_steps: 64,
        })
    }

    fn from_bytes(suite: &str, name: &str, bytes: Vec<u8>, init: ArchState) -> Self {
        let stop0 = init.pc + bytes.len() as u32;
        Self {
            suite: suite.to_string(),
            name: name.to_string(),
            code_pc: init.pc,
            code_bytes: bytes,
            stop0_pc: stop0,
            stop1_pc: None,
            init,
            data_mem: default_data_mem(),
            stack_mem: default_stack_mem(),
            save_mode: SaveMode::ViaSp,
            dsp: true,
            max_steps: 64,
        }
    }
}

fn fmt_state(s: &ArchState) -> String {
    format!(
        "pc={:08x} r0={:08x} r1={:08x} r2={:08x} r3={:08x} sp={:08x} lr={:08x} flags={:08x}",
        s.pc, s.regs[0], s.regs[1], s.regs[2], s.regs[3], s.regs[13], s.regs[14], s.flags
    )
}

fn compare_case(
    stubs: &Stubs,
    lean: &mut LeanRunner,
    tmp_elf: &Path,
    tc: &TestCase,
) -> Result<Option<Discrepancy>, String> {
    let q_m4 = run_qemu(
        stubs,
        "cortex-m4",
        tmp_elf,
        tc.code_pc,
        &tc.code_bytes,
        tc.stop0_pc,
        tc.stop1_pc,
        &tc.data_mem,
        &tc.stack_mem,
        &tc.init,
        tc.save_mode,
    )?;
    let q_m7 = run_qemu(
        stubs,
        "cortex-m7",
        tmp_elf,
        tc.code_pc,
        &tc.code_bytes,
        tc.stop0_pc,
        tc.stop1_pc,
        &tc.data_mem,
        &tc.stack_mem,
        &tc.init,
        tc.save_mode,
    )?;

    // Check M4 vs M7 agreement
    let m4_m7_diff = match (&q_m4, &q_m7) {
        (QemuOutcome::Ok(a), QemuOutcome::Ok(b)) => {
            a.state != b.state || a.data_mem != b.data_mem || a.stack_mem != b.stack_mem
        }
        (QemuOutcome::Signal(a), QemuOutcome::Signal(b)) => a != b,
        _ => true,
    };

    // For Lean: if stop1_pc is present and QEMU reached stop1_pc, run Lean with that stop_pc
    let lean_stop = match &q_m4 {
        QemuOutcome::Ok(r) => r.state.pc,
        _ => tc.stop0_pc,
    };

    let (l_res, l_mems) = lean.run_program(
        tc.dsp,
        tc.code_pc,
        &tc.code_bytes,
        &[(DATA_BASE, &tc.data_mem), (STACK_BASE, &tc.stack_mem)],
        &tc.init,
        lean_stop,
        tc.max_steps,
    )?;

    let m4_summary = match &q_m4 {
        QemuOutcome::Ok(r) => format!("OK {} (raw_apsr={:08x})", fmt_state(&r.state), r.raw_apsr),
        QemuOutcome::Signal(s) => format!("SIGNAL({s})"),
        QemuOutcome::ExitNonZero(c, e) => format!("EXIT({c}: {e})"),
    };
    let m7_summary = match &q_m7 {
        QemuOutcome::Ok(r) => format!("OK {} (raw_apsr={:08x})", fmt_state(&r.state), r.raw_apsr),
        QemuOutcome::Signal(s) => format!("SIGNAL({s})"),
        QemuOutcome::ExitNonZero(c, e) => format!("EXIT({c}: {e})"),
    };
    let lean_summary = match &l_res {
        LeanRunResult::Ok { steps, state } => {
            format!("OK(steps={steps}) {} it={:02x}", fmt_state(state), state.it_state)
        }
        LeanRunResult::Fault { steps, pc, reason } => {
            format!("FAULT(steps={steps}, pc={pc:08x}): {reason}")
        }
        LeanRunResult::Limit { steps, pc } => format!("LIMIT(steps={steps}, pc={pc:08x})"),
    };

    if m4_m7_diff {
        return Ok(Some(Discrepancy {
            suite: tc.suite.clone(),
            name: tc.name.clone(),
            classification: "CRITICAL_M4_M7_DIFF".to_string(),
            bytes_hex: to_hex(&tc.code_bytes),
            code_pc: tc.code_pc,
            m4_summary,
            m7_summary,
            lean_summary,
            detail: "Cortex-M4 and Cortex-M7 disagreed in QEMU!".to_string(),
        }));
    }

    match (&q_m4, &l_res) {
        (QemuOutcome::Ok(qr), LeanRunResult::Ok { state: ls, .. }) => {
            let mut diffs = Vec::new();
            if qr.state.pc != ls.pc {
                diffs.push(format!("pc: qemu={:08x} lean={:08x}", qr.state.pc, ls.pc));
            }
            for r in 0..15 {
                if qr.state.regs[r] != ls.regs[r] {
                    diffs.push(format!(
                        "r{r}: qemu={:08x} lean={:08x}",
                        qr.state.regs[r], ls.regs[r]
                    ));
                }
            }
            if qr.state.flags != ls.flags {
                diffs.push(format!(
                    "flags(NZCVQ): qemu={:08x} lean={:08x}",
                    qr.state.flags, ls.flags
                ));
            }
            if qr.data_mem != l_mems[0] {
                diffs.push("data_mem differs".to_string());
            }
            if qr.stack_mem != l_mems[1] {
                diffs.push("stack_mem differs".to_string());
            }
            if !diffs.is_empty() {
                return Ok(Some(Discrepancy {
                    suite: tc.suite.clone(),
                    name: tc.name.clone(),
                    classification: "CRITICAL".to_string(),
                    bytes_hex: to_hex(&tc.code_bytes),
                    code_pc: tc.code_pc,
                    m4_summary,
                    m7_summary,
                    lean_summary,
                    detail: diffs.join("; "),
                }));
            }
            Ok(None)
        }
        (QemuOutcome::Ok(_), LeanRunResult::Fault { reason, .. }) => Ok(Some(Discrepancy {
            suite: tc.suite.clone(),
            name: tc.name.clone(),
            classification: "MINOR".to_string(),
            bytes_hex: to_hex(&tc.code_bytes),
            code_pc: tc.code_pc,
            m4_summary,
            m7_summary,
            lean_summary,
            detail: format!("Model rejected valid/QEMU-accepted execution: {reason}"),
        })),
        (QemuOutcome::Signal(sig), LeanRunResult::Ok { .. }) => Ok(Some(Discrepancy {
            suite: tc.suite.clone(),
            name: tc.name.clone(),
            classification: "CRITICAL".to_string(),
            bytes_hex: to_hex(&tc.code_bytes),
            code_pc: tc.code_pc,
            m4_summary,
            m7_summary,
            lean_summary,
            detail: format!("QEMU trapped with signal {sig}, but Lean model accepted and stepped!"),
        })),
        (QemuOutcome::Signal(_), LeanRunResult::Fault { .. }) => {
            // Both faulted/rejected!
            Ok(None)
        }
        _ => Ok(Some(Discrepancy {
            suite: tc.suite.clone(),
            name: tc.name.clone(),
            classification: "HARNESS".to_string(),
            bytes_hex: to_hex(&tc.code_bytes),
            code_pc: tc.code_pc,
            m4_summary,
            m7_summary,
            lean_summary,
            detail: "Unexpected execution outcome (limit or non-zero exit)".to_string(),
        })),
    }
}

fn build_all_test_cases() -> Result<Vec<TestCase>, String> {
    let mut cases = Vec::new();
    let boundary_vals: [u32; 8] = [
        0x0000_0000,
        0x0000_0001,
        0x7FFF_FFFF,
        0x8000_0000,
        0xFFFF_FFFF,
        0xFFFF_FFFE,
        0x0000_8000,
        0x8000_8000,
    ];

    // -------------------------------------------------------------------------
    // 1. Arithmetic, logical, moves (16-bit and 32-bit) + carry/overflow edges
    // -------------------------------------------------------------------------
    let alu_snips: &[(&str, &str)] = &[
        ("movs_imm16_0", "movs r0, #0"),
        ("movs_imm16_ff", "movs r0, #255"),
        ("mov_w_modimm_rot", "mov.w r0, #0x81000000"),
        ("movs_w_modimm_rot", "movs.w r0, #0x81000000"),
        ("movs_w_modimm_rep", "movs.w r0, #0x5a5a5a5a"),
        ("movs_w_modimm_rep_lo", "movs.w r0, #0x005a005a"),
        ("movs_w_modimm_rep_hi", "movs.w r0, #0x5a005a00"),
        ("movw_movt", "movw r0, #0xBEEF\nmovt r0, #0xCAFE"),
        ("mvns_w_rot", "mvns.w r0, #0x81000000"),
        ("mvns_w_zero", "mvns.w r0, #0"),
        ("mvns_16", "mvns r0, r1"),
        ("adds_16_reg", "adds r0, r1, r2"),
        ("subs_16_reg", "subs r0, r1, r2"),
        ("adds_16_imm3", "adds r0, r1, #7"),
        ("subs_16_imm3", "subs r0, r1, #7"),
        ("adds_16_imm8", "adds r1, #255"),
        ("subs_16_imm8", "subs r1, #255"),
        ("addw_subw", "addw r0, r1, #4095\nsubw r2, r0, #4095"),
        ("adds_w_imm", "adds.w r0, r1, #0x80000000"),
        ("subs_w_imm", "subs.w r0, r1, #0x80000000"),
        ("rsbs_16_neg", "rsbs r0, r1, #0"),
        ("rsbs_w_imm", "rsbs.w r0, r1, #0x80000000"),
        ("rsbs_w_reg_lsl", "rsbs.w r0, r1, r2, lsl #3"),
        ("adcs_16", "adcs r1, r2"),
        ("sbcs_16", "sbcs r1, r2"),
        ("adcs_w_asr", "adcs.w r0, r1, r2, asr #5"),
        ("sbcs_w_ror", "sbcs.w r0, r1, r2, ror #7"),
        ("cmp_16_imm", "cmp r1, #128"),
        ("cmp_16_reg_hi", "cmp r1, r8"),
        ("cmn_16", "cmn r1, r2"),
        ("cmp_w_imm", "cmp.w r1, #0x80000000"),
        ("cmn_w_imm", "cmn.w r1, #0x80000000"),
        ("cmp_w_reg_lsr32", "cmp.w r1, r2, lsr #32"),
        ("cmn_w_reg_asr32", "cmn.w r1, r2, asr #32"),
        ("tst_16", "tst r1, r2"),
        ("tst_w_imm_rot", "tst.w r1, #0x81000000"),
        ("tst_w_imm_norep", "tst.w r1, #0x5a5a5a5a"),
        ("tst_w_reg_ror", "tst.w r1, r2, ror #1"),
        ("ands_w_imm_rot", "ands.w r0, r1, #0x81000000"),
        ("bics_w_imm_rot", "bics.w r0, r1, #0x81000000"),
        ("orrs_w_imm_rot", "orrs.w r0, r1, #0x81000000"),
        ("orns_w_imm_rot", "orns.w r0, r1, #0x81000000"),
        ("eors_w_imm_rot", "eors.w r0, r1, #0x81000000"),
        ("ands_16", "ands r1, r2"),
        ("bics_16", "bics r1, r2"),
        ("orrs_16", "orrs r1, r2"),
        ("eors_16", "eors r1, r2"),
        ("orns_w_reg", "orns.w r0, r1, r2, lsr #3"),
        ("movs_16_t2", "movs r0, r1"),
        ("mov_16_t1_hi", "mov r8, r9"),
        ("add_16_t2_hi", "add r8, r9"),
        ("cmp_sp_w", "cmp.w sp, r2"),
        ("cmn_sp_w", "cmn.w sp, r2"),
        ("cmp_sp_imm_w", "cmp.w sp, #0x20000"),
        ("cmn_sp_imm_w", "cmn.w sp, #0x20000"),
    ];
    for &(name, asm) in alu_snips {
        for (vi, &(a, b, fl)) in [
            (0x7FFF_FFFFu32, 0x0000_0001u32, 0x0000_0000u32),
            (0x8000_0000, 0x8000_0000, 0x2000_0000),
            (0x0000_0000, 0xFFFF_FFFF, 0xE000_0000),
            (0xFFFF_FFFF, 0x0000_0001, 0xF800_0000),
        ]
        .iter()
        .enumerate()
        {
            let mut init = default_init(CODE_BASE);
            init.regs[1] = a;
            init.regs[2] = b;
            init.flags = fl;
            cases.push(TestCase::from_asm(
                "arith_logic",
                &format!("{name}_v{vi}"),
                asm,
                init,
            )?);
        }
    }

    // -------------------------------------------------------------------------
    // 2. Every shift type and edge amounts (0, 1, 15, 31, 32, 33, 64, 255, 256)
    // -------------------------------------------------------------------------
    for &(op, imm_amts) in &[
        ("lsls", &[1u32, 15, 31][..]),
        ("lsrs", &[1, 15, 31, 32][..]),
        ("asrs", &[1, 15, 31, 32][..]),
    ] {
        for &amt in imm_amts {
            for &cin in &[0u32, 0x2000_0000u32] {
                for &val in &[0x0000_0001u32, 0x8000_0000, 0x8000_0001, 0x7FFF_FFFE] {
                    let mut init = default_init(CODE_BASE);
                    init.regs[1] = val;
                    init.flags = cin;
                    cases.push(TestCase::from_asm(
                        "shifts_imm",
                        &format!("{op}_16_{amt}_c{:x}_{val:08x}", cin >> 29),
                        &format!("{op} r0, r1, #{amt}"),
                        init.clone(),
                    )?);
                    cases.push(TestCase::from_asm(
                        "shifts_imm",
                        &format!("{op}_w_{amt}_c{:x}_{val:08x}", cin >> 29),
                        &format!("{op}.w r0, r1, #{amt}"),
                        init,
                    )?);
                }
            }
        }
    }
    for &amt in &[1u32, 16, 31] {
        for &val in &[0x0000_0001u32, 0x8000_0000, 0x8000_0001] {
            let mut init = default_init(CODE_BASE);
            init.regs[1] = val;
            init.flags = 0x2000_0000;
            cases.push(TestCase::from_asm(
                "shifts_imm",
                &format!("rors_w_{amt}_{val:08x}"),
                &format!("rors.w r0, r1, #{amt}"),
                init,
            )?);
        }
    }
    for &op in &["lsls", "lsrs", "asrs", "rors"] {
        for &amt in &[0u32, 1, 31, 32, 33, 63, 64, 255, 256, 257] {
            for &cin in &[0u32, 0x2000_0000u32] {
                let mut init = default_init(CODE_BASE);
                init.regs[0] = 0x8000_0001;
                init.regs[1] = 0x8000_0001;
                init.regs[2] = amt;
                init.flags = cin;
                cases.push(TestCase::from_asm(
                    "shifts_reg",
                    &format!("{op}_16_amt{amt}_c{}", cin >> 29),
                    &format!("{op} r0, r2"),
                    init.clone(),
                )?);
                cases.push(TestCase::from_asm(
                    "shifts_reg",
                    &format!("{op}_w_amt{amt}_c{}", cin >> 29),
                    &format!("{op}.w r0, r1, r2"),
                    init,
                )?);
            }
        }
    }

    // -------------------------------------------------------------------------
    // 3. IT blocks: 16-bit flag suppression, 32-bit flag setting, all conds, branches
    // -------------------------------------------------------------------------
    let it_cases: &[(&str, &str, u32)] = &[
        // 16-bit flag-suppressing forms inside IT (condition TRUE -> flags MUST stay unchanged!)
        ("it_16_adds_true", "it eq\naddeq r0, r1, r2", 0x4000_0000),
        ("it_16_subs_true", "it eq\nsubeq r0, r1, r2", 0x4000_0000),
        ("it_16_mov_true", "it eq\nmoveq r0, #5", 0x4000_0000),
        ("it_16_and_true", "it eq\nandeq r0, r2", 0x4000_0000),
        ("it_16_lsl_true", "it eq\nlsleq r0, r1, #1", 0x4000_0000),
        ("it_16_mul_true", "it eq\nmuleq r0, r2, r0", 0x4000_0000),
        // 32-bit flag-setting forms inside IT (condition TRUE -> flags MUST update!)
        ("it_32_movs_w_true", "it eq\nmovseq.w r0, r2", 0x4000_0000),
        ("it_32_movs_w_false", "it eq\nmovseq.w r0, r2", 0x0000_0000),
        ("it_32_movs_imm_w_true", "it eq\nmovseq.w r0, #0x81000000", 0x4000_0000),
        ("it_32_adds_w_true", "it eq\naddseq.w r0, r1, r2", 0x4000_0000),
        ("it_32_subs_w_true", "it eq\nsubseq.w r0, r1, r2", 0x4000_0000),
        ("it_32_ands_w_true", "it eq\nandseq.w r0, r1, r2", 0x4000_0000),
        ("it_32_lsls_w_true", "it eq\nlslseq.w r0, r1, #1", 0x4000_0000),
        ("it_32_lsrs_w_true", "it eq\nlsrseq.w r0, r1, #1", 0x4000_0000),
        ("it_32_asrs_w_true", "it eq\nasrseq.w r0, r1, #1", 0x4000_0000),
        ("it_32_rors_w_true", "it eq\nrorseq.w r0, r1, #1", 0x4000_0000),
        ("it_32_lsls_reg_w_true", "it eq\nlslseq.w r0, r1, r2", 0x4000_0000),
        ("it_32_rsbs_w_true", "it eq\nrsbseq.w r0, r1, r2", 0x4000_0000),
        ("it_32_adcs_w_true", "it eq\nadcseq.w r0, r1, r2", 0x4000_0000),
        ("it_32_sbcs_w_true", "it eq\nsbcseq.w r0, r1, r2", 0x4000_0000),
        ("it_32_mvns_w_true", "it eq\nmvnseq.w r0, r2", 0x4000_0000),
        // CMP / CMN / TST inside IT (always set flags when executed, never when skipped)
        ("it_cmp_true", "it eq\ncmpeq r1, r2", 0x4000_0000),
        ("it_cmp_false", "it eq\ncmpeq r1, r2", 0x0000_0000),
        ("it_tst_true", "it eq\ntsteq r1, r2", 0x4000_0000),
        // Multi-slot IT blocks (ITT, ITE, ITTE, ITETE, ITTTT AL)
        ("it_ite_true", "ite eq\nmoveq r0, #11\nmovne r0, #22", 0x4000_0000),
        ("it_ite_false", "ite eq\nmoveq r0, #11\nmovne r0, #22", 0x0000_0000),
        (
            "it_itete_chain",
            "itete gt\nmovgt r0, #1\nmovle r0, #2\naddgt r0, r0, #10\naddle r0, r0, #20",
            0x0000_0000,
        ),
        (
            "it_itttt_al",
            "itttt al\naddal r0, r1, #1\naddal r0, r0, #2\naddal r0, r0, #3\naddal r0, r0, #4",
            0x0000_0000,
        ),
        // Flag modification mid-IT-block (CMP changes flags for subsequent slot!)
        (
            "it_mid_cmp_changes_cond",
            "itee eq\ncmpeq r1, r1\nmovne r0, #99\nmovne r2, #88",
            0x4000_0000,
        ),
        (
            "it_mid_cmp_changes_cond2",
            "itee eq\ncmpeq r1, r2\nmovne r0, #99\nmovne r2, #88",
            0x4000_0000,
        ),
        // All 14 conditions
        ("it_cond_hi_t", "it hi\nmovhi r0, #7", 0x2000_0000),
        ("it_cond_hi_f", "it hi\nmovhi r0, #7", 0x6000_0000),
        ("it_cond_ls_t", "it ls\nmovls r0, #7", 0x6000_0000),
        ("it_cond_ge_t", "it ge\nmovge r0, #7", 0x9000_0000),
        ("it_cond_lt_t", "it lt\nmovlt r0, #7", 0x8000_0000),
        ("it_cond_gt_t", "it gt\nmovgt r0, #7", 0x9000_0000),
        ("it_cond_le_t", "it le\nmovle r0, #7", 0x4000_0000),
        ("it_cond_vs_t", "it vs\nmovvs r0, #7", 0x1000_0000),
        ("it_cond_vc_t", "it vc\nmovvc r0, #7", 0x0000_0000),
    ];
    for &(name, asm, fl) in it_cases {
        let mut init = default_init(CODE_BASE);
        init.regs[1] = 0x10;
        init.regs[2] = 0x05;
        init.flags = fl;
        cases.push(TestCase::from_asm("it_blocks", name, asm, init)?);
    }

    // Raw UNPREDICTABLE IT-block cases that Lean may wrongly accept when IT condition is false!
    // 1) `it eq` (0xbf08) followed by `bne.n +0` (0xd100) when Z=0 (IT cond fails!)
    {
        let mut init = default_init(CODE_BASE);
        init.flags = 0; // Z=0 -> EQ fails
        let bytes = vec![0x08, 0xbf, 0x00, 0xd1]; // it eq; bne +0
        cases.push(TestCase::from_bytes(
            "it_unpredictable",
            "it_eq_false_then_bne16",
            bytes,
            init,
        ));
    }
    // 2) `it eq` (0xbf08) followed by `add pc, pc` (0x44ff) when Z=0 (IT cond fails!)
    {
        let mut init = default_init(CODE_BASE);
        init.flags = 0; // Z=0 -> EQ fails
        let bytes = vec![0x08, 0xbf, 0xff, 0x44]; // it eq; add pc, pc
        cases.push(TestCase::from_bytes(
            "it_unpredictable",
            "it_eq_false_then_add_pc_pc",
            bytes,
            init,
        ));
    }
    // 3) `itt eq` (0xbf04) followed by `add pc, r0` (0x4487) + `nop` (0xbf00) when Z=0
    {
        let mut init = default_init(CODE_BASE);
        init.flags = 0;
        let bytes = vec![0x04, 0xbf, 0x87, 0x44, 0x00, 0xbf];
        cases.push(TestCase::from_bytes(
            "it_unpredictable",
            "itt_eq_false_then_add_pc_r0_nonlast",
            bytes,
            init,
        ));
    }

    // -------------------------------------------------------------------------
    // 4. Saturation (SSAT/USAT), Q flag, Extend, Bitfield, CLZ, REV
    // -------------------------------------------------------------------------
    let sat_cases: &[(&str, &str, u32, u32)] = &[
        ("ssat_8_pos_nosat", "ssat r0, #8, r1", 127, 0),
        ("ssat_8_pos_sat", "ssat r0, #8, r1", 128, 0),
        ("ssat_8_neg_nosat", "ssat r0, #8, r1", (-128i32) as u32, 0),
        ("ssat_8_neg_sat", "ssat r0, #8, r1", (-129i32) as u32, 0),
        ("ssat_1_pos", "ssat r0, #1, r1", 1, 0),
        ("ssat_1_neg", "ssat r0, #1, r1", (-2i32) as u32, 0),
        ("ssat_32_max", "ssat r0, #32, r1", 0x7FFF_FFFF, 0),
        ("ssat_32_min", "ssat r0, #32, r1", 0x8000_0000, 0),
        // CRITICAL EDGE CASE: SSAT / USAT with LSL that overflows 32 bits!
        ("ssat_16_lsl8_wrap_pos", "ssat r0, #16, r1, lsl #8", 0x0100_0000, 0),
        ("ssat_16_lsl8_wrap_sign", "ssat r0, #16, r1, lsl #8", 0x0080_0001, 0),
        ("ssat_32_lsl1_wrap", "ssat r0, #32, r1, lsl #1", 0x4000_0000, 0),
        ("ssat_16_asr8_neg", "ssat r0, #16, r1, asr #8", 0x8000_0000, 0),
        ("ssat_16_asr31_neg", "ssat r0, #16, r1, asr #31", 0x8000_0000, 0),
        ("usat_0_zero", "usat r0, #0, r1", 0, 0),
        ("usat_0_pos", "usat r0, #0, r1", 1, 0),
        ("usat_0_neg", "usat r0, #0, r1", 0xFFFF_FFFF, 0),
        ("usat_8_pos_sat", "usat r0, #8, r1", 256, 0),
        ("usat_8_neg_sat", "usat r0, #8, r1", 0xFFFF_FFFF, 0),
        ("usat_31_neg", "usat r0, #31, r1", 0x8000_0000, 0),
        ("usat_31_pos", "usat r0, #31, r1", 0x7FFF_FFFF, 0),
        ("usat_16_lsl8_wrap", "usat r0, #16, r1, lsl #8", 0x0100_0001, 0),
        ("usat_16_asr8_neg", "usat r0, #16, r1, asr #8", 0xFFFF_0000, 0),
        // Sticky Q flag preservation
        ("ssat_q_sticky", "ssat r0, #16, r1", 5, 0x0800_0000),
    ];
    for &(name, asm, r1, fl) in sat_cases {
        let mut init = default_init(CODE_BASE);
        init.regs[1] = r1;
        init.flags = fl;
        cases.push(TestCase::from_asm("sat", name, asm, init)?);
    }

    let misc_cases: &[(&str, &str)] = &[
        ("sxth_16", "sxth r0, r1"),
        ("sxtb_16", "sxtb r0, r1"),
        ("uxth_16", "uxth r0, r1"),
        ("uxtb_16", "uxtb r0, r1"),
        ("sxth_w_ror8", "sxth.w r0, r1, ror #8"),
        ("sxth_w_ror16", "sxth.w r0, r1, ror #16"),
        ("sxth_w_ror24", "sxth.w r0, r1, ror #24"),
        ("sxtb_w_ror8", "sxtb.w r0, r1, ror #8"),
        ("uxth_w_ror16", "uxth.w r0, r1, ror #16"),
        ("uxtb_w_ror24", "uxtb.w r0, r1, ror #24"),
        ("sbfx_0_1", "sbfx r0, r1, #0, #1"),
        ("sbfx_31_1", "sbfx r0, r1, #31, #1"),
        ("sbfx_4_12", "sbfx r0, r1, #4, #12"),
        ("sbfx_0_32", "sbfx r0, r1, #0, #32"),
        ("ubfx_0_1", "ubfx r0, r1, #0, #1"),
        ("ubfx_31_1", "ubfx r0, r1, #31, #1"),
        ("ubfx_0_32", "ubfx r0, r1, #0, #32"),
        ("bfc_0_1", "bfc r0, #0, #1"),
        ("bfc_8_16", "bfc r0, #8, #16"),
        ("bfc_0_32", "bfc r0, #0, #32"),
        ("bfi_0_1", "bfi r0, r1, #0, #1"),
        ("bfi_8_16", "bfi r0, r1, #8, #16"),
        ("bfi_0_32", "bfi r0, r1, #0, #32"),
        ("clz_val", "clz r0, r1"),
        ("rev_16", "rev r0, r1"),
        ("rev16_16", "rev16 r0, r1"),
        ("revsh_16", "revsh r0, r1"),
        ("rev_w", "rev.w r0, r1"),
        ("rev16_w", "rev16.w r0, r1"),
        ("revsh_w", "revsh.w r0, r1"),
        ("rbit_w", "rbit r0, r1"),
    ];
    for &(name, asm) in misc_cases {
        for (vi, &v) in [0x0000_0000u32, 0x80FF_807F, 0x1234_5678, 0xFFFF_FFFF]
            .iter()
            .enumerate()
        {
            let mut init = default_init(CODE_BASE);
            init.regs[0] = 0xA5A5_5A5A;
            init.regs[1] = v;
            cases.push(TestCase::from_asm(
                "bitfield_misc",
                &format!("{name}_v{vi}"),
                asm,
                init,
            )?);
        }
    }

    // -------------------------------------------------------------------------
    // 5. Multiply & Divide (including SDIV INT32_MIN / -1, negative truncation, div by 0)
    // -------------------------------------------------------------------------
    let muldiv_cases: &[(&str, &str, u32, u32, u32, u32)] = &[
        ("muls_16_flags", "muls r0, r1, r0", 0x8000_0000, 3, 0, 0x3000_0000),
        ("muls_16_zero", "muls r0, r1, r0", 0x10000, 0x10000, 0, 0x3000_0000),
        ("mul_w", "mul r0, r1, r2", 0, 0xFFFF_FFF9, 7, 0),
        ("mla", "mla r0, r1, r2, r3", 0, 0xFFFF_FFF9, 7, 100),
        ("mls", "mls r0, r1, r2, r3", 0, 0xFFFF_FFF9, 7, 100),
        ("umull", "umull r0, r4, r1, r2", 0, 0xFFFF_FFFF, 0xFFFF_FFFF, 0),
        ("smull", "smull r0, r4, r1, r2", 0, 0x8000_0000, 0x8000_0000, 0),
        ("umlal", "umlal r0, r4, r1, r2", 0xFFFF_FFFF, 0xFFFF_FFFF, 2, 0),
        ("smlal", "smlal r0, r4, r1, r2", 0xFFFF_FFFF, 0xFFFF_FFFF, 0xFFFF_FFFF, 0),
        ("sdiv_pos_pos", "sdiv r0, r1, r2", 0, 100, 7, 0),
        ("sdiv_neg_pos", "sdiv r0, r1, r2", 0, (-7i32) as u32, 2, 0),
        ("sdiv_pos_neg", "sdiv r0, r1, r2", 0, 7, (-2i32) as u32, 0),
        ("sdiv_neg_neg", "sdiv r0, r1, r2", 0, (-7i32) as u32, (-2i32) as u32, 0),
        ("sdiv_intmin_neg1", "sdiv r0, r1, r2", 0, 0x8000_0000, 0xFFFF_FFFF, 0),
        ("sdiv_by_zero", "sdiv r0, r1, r2", 0, 42, 0, 0),
        ("udiv_big", "udiv r0, r1, r2", 0, 0xFFFF_FFFF, 3, 0),
        ("udiv_by_zero", "udiv r0, r1, r2", 0, 42, 0, 0),
    ];
    for &(name, asm, r0, r1, r2, fl) in muldiv_cases {
        let mut init = default_init(CODE_BASE);
        init.regs[0] = r0;
        init.regs[1] = r1;
        init.regs[2] = r2;
        init.regs[3] = 0x0000_0064;
        init.regs[4] = 0x7FFF_FFFF;
        init.flags = fl;
        cases.push(TestCase::from_asm("mul_div", name, asm, init)?);
    }

    // -------------------------------------------------------------------------
    // 6. DSP SIMD & Saturating instructions (SMLAXY, SMULXY, SMUAD/X, SMLAD/X, QADD/SUB, PADD16)
    // -------------------------------------------------------------------------
    let dsp_cases: &[(&str, &str, u32, u32, u32)] = &[
        ("smlabb_ovf", "smlabb r0, r1, r2, r3", 0x0000_8000, 0x0000_8000, 0x4000_0000),
        ("smlabt", "smlabt r0, r1, r2, r3", 0x1234_8001, 0x7FFF_0002, 0x0000_0010),
        ("smlatb", "smlatb r0, r1, r2, r3", 0x8000_0001, 0x0002_8000, 0x7FFF_FFFF),
        ("smlatt_ovf", "smlatt r0, r1, r2, r3", 0x8000_0000, 0x8000_0000, 0x4000_0000),
        ("smulbb", "smulbb r0, r1, r2", 0x0001_8000, 0x0002_8000, 0),
        ("smulbt", "smulbt r0, r1, r2", 0x1234_FFFE, 0xFFFD_0002, 0),
        ("smultb", "smultb r0, r1, r2", 0xFFFE_1234, 0x0002_FFFD, 0),
        ("smultt", "smultt r0, r1, r2", 0x8000_0000, 0x8000_0000, 0),
        ("smuad_ovf", "smuad r0, r1, r2", 0x8000_8000, 0x8000_8000, 0),
        ("smuad_norm", "smuad r0, r1, r2", 0xFFFE_0003, 0x0004_FFF9, 0),
        ("smuadx_ovf", "smuadx r0, r1, r2", 0x8000_8000, 0x8000_8000, 0),
        ("smuadx_norm", "smuadx r0, r1, r2", 0xFFFE_0003, 0x0004_FFF9, 0),
        ("smlad_ovf", "smlad r0, r1, r2, r3", 0x8000_8000, 0x8000_8000, 0),
        ("smlad_acc_ovf", "smlad r0, r1, r2, r3", 0x0001_0001, 0x0001_0001, 0x7FFF_FFFF),
        ("smladx_norm", "smladx r0, r1, r2, r3", 0xFFFE_0003, 0x0004_FFF9, 0x8000_0000),
        ("qadd_pos_sat", "qadd r0, r1, r2", 0x7FFF_FFFF, 1, 0),
        ("qadd_neg_sat", "qadd r0, r1, r2", 0x8000_0000, 0xFFFF_FFFF, 0),
        ("qadd_nosat", "qadd r0, r1, r2", 10, 20, 0),
        ("qsub_order", "qsub r0, r1, r2", 10, 3, 0),
        ("qsub_pos_sat", "qsub r0, r1, r2", 0x7FFF_FFFF, 0xFFFF_FFFF, 0),
        ("qsub_neg_sat", "qsub r0, r1, r2", 0x8000_0000, 1, 0),
        ("qdadd_order", "qdadd r0, r1, r2", 10, 3, 0),
        ("qdadd_dbl_sat_only", "qdadd r0, r1, r2", 0x8000_0000, 0x4000_0000, 0),
        ("qdadd_neg_dbl_sat", "qdadd r0, r1, r2", 10, 0x8000_0000, 0),
        ("qdsub_order", "qdsub r0, r1, r2", 10, 3, 0),
        ("qdsub_dbl_sat_only", "qdsub r0, r1, r2", 0x7FFF_FFFF, 0x4000_0000, 0),
        ("sadd16_wrap", "sadd16 r0, r1, r2", 0x7FFF_8000, 0x0001_FFFF, 0),
        ("ssub16_wrap", "ssub16 r0, r1, r2", 0x8000_7FFF, 0x0001_FFFF, 0),
        ("uadd16_wrap", "uadd16 r0, r1, r2", 0xFFFF_0001, 0x0001_FFFF, 0),
        ("usub16_wrap", "usub16 r0, r1, r2", 0x0000_0005, 0x0001_0006, 0),
    ];
    for &(name, asm, r1, r2, r3) in dsp_cases {
        let mut init = default_init(CODE_BASE);
        init.regs[1] = r1;
        init.regs[2] = r2;
        init.regs[3] = r3;
        init.flags = 0;
        cases.push(TestCase::from_asm("dsp_simd", name, asm, init.clone())?);
        // Also test sticky Q=1 preservation on non-overflowing inputs
        init.flags = 0x0800_0000;
        cases.push(TestCase::from_asm("dsp_simd", &format!("{name}_q1"), asm, init)?);
    }

    // -------------------------------------------------------------------------
    // 7. Loads, stores, addressing modes, LDRD/STRD, unaligned accesses
    // -------------------------------------------------------------------------
    let mem_cases: &[(&str, &str)] = &[
        ("ldr_16_imm", "ldr r0, [r6, #4]"),
        ("ldrb_16_imm", "ldrb r0, [r6, #5]"),
        ("ldrh_16_imm", "ldrh r0, [r6, #6]"),
        ("ldr_16_reg", "ldr r0, [r6, r2]"),
        ("ldrb_16_reg", "ldrb r0, [r6, r2]"),
        ("ldrsb_16_reg", "ldrsb r0, [r6, r2]"),
        ("ldrh_16_reg", "ldrh r0, [r6, r2]"),
        ("ldrsh_16_reg", "ldrsh r0, [r6, r2]"),
        ("str_16_imm", "str r0, [r6, #8]"),
        ("strb_16_imm", "strb r0, [r6, #9]"),
        ("strh_16_imm", "strh r0, [r6, #10]"),
        ("ldr_str_sp_16", "str r0, [sp, #4]\nldr r1, [sp, #4]"),
        ("ldr_w_imm12", "ldr.w r0, [r6, #0x40]"),
        ("ldrsb_w_neg", "ldrsb r0, [r7, #-3]"),
        ("ldrsh_w_neg", "ldrsh r0, [r7, #-4]"),
        ("ldr_w_pre", "ldr r0, [r7, #-8]!"),
        ("ldr_w_post", "ldr r0, [r7], #12"),
        ("ldrb_w_post_neg", "ldrb r0, [r7], #-5"),
        ("ldr_w_reg_lsl2", "ldr.w r0, [r6, r2, lsl #2]"),
        ("str_w_pre", "str r0, [r7, #-8]!"),
        ("str_w_post", "str r0, [r7], #8"),
        ("strh_w_reg_lsl1", "strh.w r0, [r6, r2, lsl #1]"),
        ("strb_w_reg_lsl3", "strb.w r0, [r6, r2, lsl #3]"),
        ("ldrd_off_pos", "ldrd r0, r1, [r6, #8]"),
        ("ldrd_off_neg", "ldrd r0, r1, [r7, #-8]"),
        ("ldrd_pre", "ldrd r0, r1, [r7, #-8]!"),
        ("ldrd_post", "ldrd r0, r1, [r7], #16"),
        ("strd_off", "strd r0, r1, [r6, #16]"),
        ("strd_same_rt", "strd r0, r0, [r6, #16]"),
        ("strd_pre", "strd r0, r1, [r7, #-12]!"),
        ("strd_post", "strd r0, r1, [r7], #-8"),
        // Unaligned accesses (QEMU succeeds under CCR.UNALIGN_TRP=0, Lean rejects)
        ("ldr_unaligned_1", "ldr.w r0, [r6, #1]"),
        ("ldrh_unaligned_1", "ldrh.w r0, [r6, #1]"),
        ("str_unaligned_2", "str.w r0, [r6, #2]"),
    ];
    for &(name, asm) in mem_cases {
        let mut init = default_init(CODE_BASE);
        init.regs[2] = 4;
        cases.push(TestCase::from_asm("loads_stores", name, asm, init)?);
    }

    // -------------------------------------------------------------------------
    // 8. LDM / STM / PUSH / POP (16-bit & 32-bit, writeback, base in list, PC pop)
    // -------------------------------------------------------------------------
    let lsm_cases: &[(&str, &str)] = &[
        ("push_pop_16", "push {r0, r1, r4, lr}\npop {r2, r3, r5, r8}\nadd sp, #0"),
        ("push_16_single", "push {r0}"),
        ("pop_16_single", "pop {r0}"),
        ("push_w_single", "push.w {r0}"),
        ("pop_w_single", "pop.w {r0}"),
        ("push_w_multi", "push.w {r0, r1, r8, r9, lr}"),
        ("pop_w_multi", "pop.w {r0, r1, r8, r9}"),
        ("stm_16_wb", "stm r6!, {r0, r1, r2}"),
        ("stm_16_base_lowest", "stm r6!, {r6, r7}"),
        ("ldm_16_wb", "ldm r6!, {r0, r1, r2}"),
        ("ldm_16_base_in_list", "ldm r6, {r0, r6}"),
        ("stm_w_nowb", "stm.w r6, {r0, r1, r8, lr}"),
        ("stm_w_wb", "stm.w r6!, {r0, r1, r8, lr}"),
        ("ldm_w_nowb", "ldm.w r6, {r0, r1, r6, r8}"),
        ("ldm_w_wb", "ldm.w r6!, {r0, r1, r8, r9}"),
    ];
    for &(name, asm) in lsm_cases {
        let init = default_init(CODE_BASE);
        cases.push(TestCase::from_asm("ldm_stm_push_pop", name, asm, init)?);
    }
    // POP.W {pc} (single-reg T3 = ldr pc, [sp], #4) -> jumps to CODE_BASE + 0x100
    {
        let mut init = default_init(CODE_BASE);
        init.regs[13] = DEFAULT_SP + 8; // [DEFAULT_SP + 8] holds (CODE_BASE + 0x100) | 1
        let mut tc = TestCase::from_asm("ldm_stm_push_pop", "pop_w_pc_t3", "pop.w {pc}", init)?;
        tc.stop0_pc = CODE_BASE + 0x100;
        cases.push(tc);
    }
    // POP {r0, r1, pc} -> jumps to CODE_BASE + 0x100
    {
        let init = default_init(CODE_BASE);
        let mut tc = TestCase::from_asm("ldm_stm_push_pop", "pop_pc_16", "pop {r0, r1, pc}", init)?;
        tc.stop0_pc = CODE_BASE + 0x100;
        cases.push(tc);
    }
    // LDM r6!, {r0, pc} with [r6+4] = (CODE_BASE + 0x100) | 1
    {
        let mut init = default_init(CODE_BASE);
        init.regs[6] = DATA_BASE + 0x7C; // [0x7c] = r0, [0x80] = Thumb return addr
        let mut tc =
            TestCase::from_asm("ldm_stm_push_pop", "ldm_w_pc", "ldm.w r6!, {r0, pc}", init)?;
        tc.stop0_pc = CODE_BASE + 0x100;
        cases.push(tc);
    }

    // -------------------------------------------------------------------------
    // 9. PC reads, PC-relative loads (4-byte AND 2-byte aligned PCs!), branches
    // -------------------------------------------------------------------------
    for &start_pc in &[CODE_BASE, CODE_BASE + 2] {
        let tag = if start_pc % 4 == 0 { "pc4" } else { "pc2" };
        // ADR T1, ADR T2 (sub), ADR T3 (add)
        let init = default_init(start_pc);
        // ADR T1: 0xa004 = adr r0, #16
        cases.push(TestCase::from_bytes(
            "pc_rel",
            &format!("adr_t1_{tag}"),
            vec![0x04, 0xa0],
            init.clone(),
        ));
        // ADR T2: subw r0, pc, #12 (f2af 000c)
        cases.push(TestCase::from_bytes(
            "pc_rel",
            &format!("adr_t2_neg_{tag}"),
            vec![0xaf, 0xf2, 0x0c, 0x00],
            init.clone(),
        ));
        // ADR T3: addw r0, pc, #12 (f20f 000c)
        cases.push(TestCase::from_bytes(
            "pc_rel",
            &format!("adr_t3_pos_{tag}"),
            vec![0x0f, 0xf2, 0x0c, 0x00],
            init.clone(),
        ));
        // MOV r0, pc and ADD r0, pc
        cases.push(TestCase::from_asm(
            "pc_rel",
            &format!("mov_r0_pc_{tag}"),
            "mov r0, pc",
            init.clone(),
        )?);
        cases.push(TestCase::from_asm(
            "pc_rel",
            &format!("add_r0_pc_{tag}"),
            "add r0, pc",
            init.clone(),
        )?);
        // LDR literal T1, T2 (+/-), LDRB/LDRSB/LDRH/LDRSH literal
        let lit_asm = if start_pc % 4 == 0 {
            r#"
            ldr.n r0, 1f
            ldr.w r1, 1f
            ldrb.w r2, 1f
            ldrsb.w r3, 1f
            ldrh.w r4, 1f
            ldrsh.w r5, 1f
            b.n 2f
            .balign 4
        1:  .word 0x89AB80FF
        2:  nop
        "#
        } else {
            // Start at 4-byte-aligned CODE_BASE with a 2-byte nop so all literal loads run from PC%4==2
            r#"
            nop
            ldr.n r0, 1f
            ldr.w r1, 1f
            ldrb.w r2, 1f
            ldrsb.w r3, 1f
            ldrh.w r4, 1f
            ldrsh.w r5, 1f
            b.n 2f
            .balign 4
        1:  .word 0x89AB80FF
        2:  nop
        "#
        };
        let lit_init = default_init(CODE_BASE);
        cases.push(TestCase::from_asm(
            "pc_rel",
            &format!("ldr_literals_{tag}"),
            lit_asm,
            lit_init,
        )?);
    }

    // Branches: B, B<c>, CBZ/CBNZ, BL, BX, BLX, MOV PC, Rm (even & odd!), LDR PC
    {
        let init = default_init(CODE_BASE);
        let br_asm = r#"
            movs r0, #0
            cbz r0, 1f
            movs r0, #99
        1:  movs r1, #1
            cbnz r1, 2f
            movs r1, #99
        2:  cmp r0, r1
            blt.n 3f
            movs r2, #99
        3:  bgt.w 4f
            movs r2, #42
        4:  bl 5f
            b.w 6f
        5:  adds r2, #1
            bx lr
        6:  nop
        "#;
        cases.push(TestCase::from_asm("branches", "cbz_bcond_bl_bx", br_asm, init)?);
    }
    // BLX Rm (including BLX LR!)
    {
        let mut init = default_init(CODE_BASE);
        init.regs[14] = (CODE_BASE + 0x40) | 1;
        let mut tc = TestCase::from_asm("branches", "blx_lr", "blx lr", init)?;
        tc.stop0_pc = CODE_BASE + 0x40;
        cases.push(tc);
    }
    // MOV PC, Rm with EVEN target vs ODD target (ALUWritePC masks bit 0!)
    {
        let mut init = default_init(CODE_BASE);
        init.regs[0] = CODE_BASE + 0x40; // even
        let mut tc = TestCase::from_asm("branches", "mov_pc_r0_even", "mov pc, r0", init)?;
        tc.stop0_pc = CODE_BASE + 0x40;
        cases.push(tc);
    }
    {
        let mut init = default_init(CODE_BASE);
        init.regs[0] = (CODE_BASE + 0x40) | 1; // odd! ARMv7-M ALUWritePC masks bit 0!
        let mut tc = TestCase::from_asm("branches", "mov_pc_r0_odd", "mov pc, r0", init)?;
        tc.stop0_pc = CODE_BASE + 0x40;
        cases.push(tc);
    }
    // LDR PC, [r6, #0x80]
    {
        let init = default_init(CODE_BASE);
        let mut tc = TestCase::from_asm("branches", "ldr_pc_mem", "ldr.w pc, [r6, #0x80]", init)?;
        tc.stop0_pc = CODE_BASE + 0x100;
        cases.push(tc);
    }
    // Branch as last instruction in IT block (taken and not taken)
    {
        let mut init = default_init(CODE_BASE);
        init.flags = 0x4000_0000; // Z=1
        let mut tc = TestCase::from_asm(
            "branches",
            "it_eq_bx_lr_taken",
            "it eq\nbxeq lr",
            init,
        )?;
        tc.stop0_pc = CODE_BASE + 0x100;
        tc.stop1_pc = Some(CODE_BASE + tc.code_bytes.len() as u32);
        cases.push(tc);
    }

    // -------------------------------------------------------------------------
    // 10. SP writes & ARMv7-M SP[1:0] == 0b00 enforcement!
    // -------------------------------------------------------------------------
    let sp_cases: &[(&str, &str)] = &[
        ("mov_sp_unaligned", "mov sp, r0"),
        ("add_sp_r0_unaligned", "add sp, r0"),
        ("add_w_sp_imm1", "add.w sp, sp, #1"),
        ("adds_w_sp_imm1", "adds.w sp, sp, #1"),
        ("sub_w_sp_imm1", "sub.w sp, sp, #1"),
        ("subs_w_sp_imm1", "subs.w sp, sp, #1"),
        ("addw_sp_imm3", "addw sp, sp, #3"),
        ("subw_sp_imm3", "subw sp, sp, #3"),
        ("ldr_w_sp_unaligned", "ldr.w sp, [r6, #0x84]"),
        ("ldr_w_post_sp_unaligned_wb", "ldr r0, [sp], #1"),
        ("str_w_post_sp_unaligned_wb", "str r0, [sp], #1"),
    ];
    for &(name, asm) in sp_cases {
        let mut init = default_init(CODE_BASE);
        init.regs[0] = 0x0002_4803; // odd/unaligned
        let mut tc = TestCase::from_asm("sp_alignment", name, asm, init)?;
        tc.save_mode = SaveMode::ViaR11; // Do not depend on sp in epilogue!
        cases.push(tc);
    }
    // Check ADDS.W SP, SP, #1 when SP=0 and SUBS.W SP, SP, #3 when SP=4 (flags vs masked SP!)
    {
        let mut init = default_init(CODE_BASE);
        init.regs[13] = 0x0000_0004;
        let mut tc = TestCase::from_asm("sp_alignment", "subs_w_sp4_imm3_flags", "subs.w sp, sp, #3", init)?;
        tc.save_mode = SaveMode::ViaR11;
        cases.push(tc);
    }
    {
        let mut init = default_init(CODE_BASE);
        init.regs[13] = 0x0000_0000;
        let mut tc = TestCase::from_asm("sp_alignment", "adds_w_sp0_imm1_flags", "adds.w sp, sp, #1", init)?;
        tc.save_mode = SaveMode::ViaR11;
        cases.push(tc);
    }
    // LDR.W SP, [PC, #imm] literal loading unaligned word
    {
        let init = default_init(CODE_BASE);
        let asm = r#"
            ldr.w sp, 1f
            b.n 2f
            .balign 4
        1:  .word 0x00024803
        2:  nop
        "#;
        let mut tc = TestCase::from_asm("sp_alignment", "ldr_lit_sp_unaligned", asm, init)?;
        tc.save_mode = SaveMode::ViaR11;
        cases.push(tc);
    }
    // MOV PC, PC (0x46FF): reads PC = addr + 4, skips 2 bytes!
    {
        let init = default_init(CODE_BASE);
        // 0x46ff (mov pc, pc) -> jumps to CODE_BASE + 4; place `movs r0, #99` (2 bytes) at +2 (skipped!), `movs r0, #77` at +4!
        let mut bytes = vec![0xff, 0x46]; // mov pc, pc
        bytes.extend_from_slice(&0x2063u16.to_le_bytes()); // movs r0, #99 (skipped)
        bytes.extend_from_slice(&0x204du16.to_le_bytes()); // movs r0, #77 (executed)
        cases.push(TestCase::from_bytes("branches", "mov_pc_pc", bytes, init));
    }
    // Backward B<c>.W (T3) and backward B.W (T4) and backward BL (T1)
    {
        let init = default_init(CODE_BASE);
        let asm = r#"
            movs r0, #3
            b.w 2f
        1:  subs r0, #1
            bne.w 1b
            b.w 3f
        2:  cmp r0, #0
            bne.w 1b
        3:  nop
        "#;
        cases.push(TestCase::from_asm("branches", "bcond_w_backward_loop", asm, init)?);
    }
    // IT EQ (Z=0, false!) followed by BNE.W (32-bit conditional branch in IT block!)
    {
        let mut init = default_init(CODE_BASE);
        init.flags = 0; // Z=0 -> EQ fails
        // bf08 = it eq; f040 8000 = bne.w +0
        let bytes = vec![0x08, 0xbf, 0x40, 0xf0, 0x00, 0x80];
        cases.push(TestCase::from_bytes(
            "it_unpredictable",
            "it_eq_false_then_bne32",
            bytes,
            init,
        ));
    }

    // -------------------------------------------------------------------------
    // 11. ThumbExpandImm UNPREDICTABLE encodings (imm12 = 0x100, 0x200, 0x300)
    // -------------------------------------------------------------------------
    for &(name, hw1, hw2) in &[
        ("modimm_mov_0x100", 0xF04Fu16, 0x1000u16),
        ("modimm_movs_0x200", 0xF05F, 0x2000),
        ("modimm_adds_0x300", 0xF111, 0x3000),
    ] {
        let init = default_init(CODE_BASE);
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&hw1.to_le_bytes());
        bytes.extend_from_slice(&hw2.to_le_bytes());
        cases.push(TestCase::from_bytes("unpredictable_modimm", name, bytes, init));
    }

    // -------------------------------------------------------------------------
    // 12. Random multi-instruction Thumb-2 programs (120 programs, mixed 16/32-bit!)
    // -------------------------------------------------------------------------
    let mut rng = Rng::new(0x1337_C0DE_4242_9999);
    let low_regs = ["r0", "r1", "r2", "r3", "r4", "r5"];
    let all_regs = ["r0", "r1", "r2", "r3", "r4", "r5", "r8", "r9", "r10", "r12"];
    let conds = ["eq", "ne", "cs", "cc", "mi", "pl", "hi", "ls", "ge", "lt", "gt", "le"];
    let shifts = ["lsl", "lsr", "asr", "ror"];
    for prog_idx in 0..120 {
        let mut asm = String::new();
        let n_insns = 12 + (rng.next_u32() % 10) as usize;
        for _ in 0..n_insns {
            let rd = *rng.pick(&low_regs);
            let rn = *rng.pick(&low_regs);
            let rm = *rng.pick(&low_regs);
            let rd_w = *rng.pick(&all_regs);
            let rn_w = *rng.pick(&all_regs);
            let rm_w = *rng.pick(&all_regs);
            let ra_w = *rng.pick(&all_regs);
            let imm8 = rng.next_u32() & 0xFF;
            let sh = *rng.pick(&shifts);
            let sh_amt = 1 + (rng.next_u32() % 31);
            let line = match rng.next_u32() % 34 {
                0 => format!("adds {rd}, {rn}, {rm}"),
                1 => format!("subs {rd}, {rn}, {rm}"),
                2 => format!("adds {rd}, #{imm8}"),
                3 => format!("subs {rd}, #{imm8}"),
                4 => format!("movs {rd}, #{imm8}"),
                5 => format!("ands {rd}, {rm}"),
                6 => format!("eors {rd}, {rm}"),
                7 => format!("orrs {rd}, {rm}"),
                8 => format!("bics {rd}, {rm}"),
                9 => format!("adcs {rd}, {rm}"),
                10 => format!("sbcs {rd}, {rm}"),
                11 => format!("rsbs {rd}, {rn}, #0"),
                12 => format!("lsls {rd}, {rn}, #{}", 1 + (rng.next_u32() % 31)),
                13 => format!("lsrs {rd}, {rn}, #{}", 1 + (rng.next_u32() % 32)),
                14 => format!("asrs {rd}, {rn}, #{}", 1 + (rng.next_u32() % 32)),
                15 => format!("lsls.w {rd_w}, {rn_w}, {rm_w}"),
                16 => format!("rors.w {rd_w}, {rn_w}, {rm_w}"),
                17 => format!("add.w {rd_w}, {rn_w}, {rm_w}, {sh} #{sh_amt}"),
                18 => format!("subs.w {rd_w}, {rn_w}, {rm_w}, {sh} #{sh_amt}"),
                19 => format!("orns.w {rd_w}, {rn_w}, {rm_w}, {sh} #{sh_amt}"),
                20 => format!("movw {rd_w}, #{}", rng.next_u32() & 0xFFFF),
                21 => format!("movt {rd_w}, #{}", rng.next_u32() & 0xFFFF),
                22 => format!("ssat {rd_w}, #{}, {rn_w}, lsl #{}", 1 + (rng.next_u32() % 32), rng.next_u32() % 16),
                23 => format!("usat {rd_w}, #{}, {rn_w}, asr #{}", rng.next_u32() % 32, 1 + (rng.next_u32() % 16)),
                24 => format!("mla {rd_w}, {rn_w}, {rm_w}, {ra_w}"),
                25 => format!("mls {rd_w}, {rn_w}, {rm_w}, {ra_w}"),
                26 => format!("smlabb {rd_w}, {rn_w}, {rm_w}, {ra_w}"),
                27 => format!("smladx {rd_w}, {rn_w}, {rm_w}, {ra_w}"),
                28 => format!("qadd {rd_w}, {rn_w}, {rm_w}"),
                29 => format!("qdsub {rd_w}, {rn_w}, {rm_w}"),
                30 => format!("sadd16 {rd_w}, {rn_w}, {rm_w}"),
                31 => {
                    let off = (rng.next_u32() % 32) * 4;
                    format!("str.w {rd_w}, [r6, #{off}]\nldr.w {rn_w}, [r6, #{off}]")
                }
                32 => {
                    let c = *rng.pick(&conds);
                    format!("it {c}\nadd{c} {rd}, {rn}, #{imm8}")
                }
                _ => format!("clz {rd_w}, {rn_w}\nrbit {rn_w}, {rd_w}"),
            };
            asm.push_str(&line);
            asm.push('\n');
        }
        let mut init = default_init(if prog_idx % 2 == 0 { CODE_BASE } else { CODE_BASE + 2 });
        for r in 0..6 {
            init.regs[r] = if rng.next_u32() % 3 == 0 {
                *rng.pick(&boundary_vals)
            } else {
                rng.next_u32()
            };
        }
        for r in [8, 9, 10, 12] {
            init.regs[r] = rng.next_u32();
        }
        init.flags = (rng.next_u32() & 0x1F) << 27;
        cases.push(TestCase::from_asm(
            "random_progs",
            &format!("rand_{prog_idx:03}"),
            &asm,
            init,
        )?);
    }

    Ok(cases)
}

pub fn run_diff_exec(lean: &mut LeanRunner) -> Result<(), String> {
    let stubs = Stubs::build()?;
    let tmp_elf = Path::new("/tmp/thumb2_diff_exec.elf");
    let cases = build_all_test_cases()?;
    println!(
        "\n=== DIFFERENTIAL EXECUTION AUDIT ({} tests across M4, M7, Lean) ===",
        cases.len()
    );

    let mut passed = 0usize;
    let mut criticals = Vec::new();
    let mut minors = Vec::new();
    let mut harness_errs = Vec::new();

    for tc in &cases {
        match compare_case(&stubs, lean, tmp_elf, tc)? {
            None => passed += 1,
            Some(d) => match d.classification.as_str() {
                "CRITICAL" | "CRITICAL_M4_M7_DIFF" => criticals.push(d),
                "MINOR" => minors.push(d),
                _ => harness_errs.push(d),
            },
        }
    }

    // Keep tmp_elf if debug needed; run single test when mode == "probe"
    let _ = std::fs::remove_file(tmp_elf);

    println!(
        "Differential summary: total={}, passed={}, CRITICAL={}, MINOR={}, HARNESS={}",
        cases.len(),
        passed,
        criticals.len(),
        minors.len(),
        harness_errs.len()
    );
    if !criticals.is_empty() {
        println!("\n--- CRITICAL DISCREPANCIES ({}) ---", criticals.len());
        for d in &criticals {
            println!(
                "  [{}] {}/{}: {}\n    pc={:08x} bytes={}\n    M4:   {}\n    M7:   {}\n    Lean: {}",
                d.classification,
                d.suite,
                d.name,
                d.detail,
                d.code_pc,
                d.bytes_hex,
                d.m4_summary,
                d.m7_summary,
                d.lean_summary
            );
        }
    }
    if !minors.is_empty() {
        println!("\n--- MINOR DISCREPANCIES (model rejects valid/QEMU-accepted, {}) ---", minors.len());
        for d in &minors {
            println!(
                "  [MINOR] {}/{}: {}\n    pc={:08x} bytes={}\n    M4:   {}\n    Lean: {}",
                d.suite, d.name, d.detail, d.code_pc, d.bytes_hex, d.m4_summary, d.lean_summary
            );
        }
    }
    if !harness_errs.is_empty() {
        println!("\n--- HARNESS ISSUES ({}) ---", harness_errs.len());
        for d in &harness_errs {
            println!(
                "  [HARNESS] {}/{}: {}\n    M4: {}\n    Lean: {}",
                d.suite, d.name, d.detail, d.m4_summary, d.lean_summary
            );
        }
    }

    // Also explicitly verify Profile gating & UNPREDICTABLE acceptance checks in Lean
    run_spec_and_profile_checks(lean)?;
    Ok(())
}

fn run_spec_and_profile_checks(lean: &mut LeanRunner) -> Result<(), String> {
    println!("\n=== PROFILE GATING & SPEC UNPREDICTABLE ACCEPTANCE CHECKS ===");
    let init = default_init(CODE_BASE);
    let data = default_data_mem();
    let stack = default_stack_mem();

    // 1. Verify Profile.base rejects all 6 DSP classes, while Profile.withDsp accepts them
    let dsp_probes: &[(&str, &str)] = &[
        ("smlabb", "smlabb r0, r1, r2, r3"),
        ("smulbb", "smulbb r0, r1, r2"),
        ("smuad", "smuad r0, r1, r2"),
        ("smlad", "smlad r0, r1, r2, r3"),
        ("qadd", "qadd r0, r1, r2"),
        ("sadd16", "sadd16 r0, r1, r2"),
    ];
    let mut prof_ok = 0usize;
    for &(name, asm) in dsp_probes {
        let bytes = assemble_thumb2(&format!(".syntax unified\n.thumb\n{asm}\n"))?;
        let stop = CODE_BASE + bytes.len() as u32;
        let (r_base, _) = lean.run_program(
            false,
            CODE_BASE,
            &bytes,
            &[(DATA_BASE, &data), (STACK_BASE, &stack)],
            &init,
            stop,
            8,
        )?;
        let (r_dsp, _) = lean.run_program(
            true,
            CODE_BASE,
            &bytes,
            &[(DATA_BASE, &data), (STACK_BASE, &stack)],
            &init,
            stop,
            8,
        )?;
        match (&r_base, &r_dsp) {
            (LeanRunResult::Fault { .. }, LeanRunResult::Ok { .. }) => prof_ok += 1,
            _ => println!("  [PROFILE MISMATCH] {name}: base={r_base:?} dsp={r_dsp:?}"),
        }
    }
    // Verify FP and System encodings are rejected under BOTH profiles
    let rej_probes: &[(&str, Vec<u8>)] = &[
        ("vadd_f32_fp", vec![0x30, 0xee, 0x21, 0x0a]),
        ("svc_sys", vec![0x00, 0xdf]),
        ("dmb_sys", vec![0xbf, 0xf3, 0x5f, 0x8f]),
        ("mrs_apsr_sys", vec![0xef, 0xf3, 0x00, 0x80]),
        ("ldrex_sys", vec![0x56, 0xe8, 0x00, 0x0f]),
        ("tbb_sys", vec![0xd6, 0xe8, 0x02, 0xf0]),
    ];
    let mut rej_ok = 0usize;
    for (name, bytes) in rej_probes {
        let stop = CODE_BASE + bytes.len() as u32;
        let (r_dsp, _) = lean.run_program(
            true,
            CODE_BASE,
            bytes,
            &[(DATA_BASE, &data), (STACK_BASE, &stack)],
            &init,
            stop,
            8,
        )?;
        if matches!(r_dsp, LeanRunResult::Fault { .. }) {
            rej_ok += 1;
        } else {
            println!("  [FAIL-CLOSED VIOLATION] {name} stepped under Profile.withDsp: {r_dsp:?}");
        }
    }
    println!(
        "Profile gating: DSP base-reject/dsp-accept={}/{}, FP/System fail-closed={}/{}",
        prof_ok,
        dsp_probes.len(),
        rej_ok,
        rej_probes.len()
    );

    // 2. Verify UNPREDICTABLE encodings that Lean WRONGLY accepts (DDI0403E violations!)
    let unpred_cases: &[(&str, Vec<u8>, u32, &str)] = &[
        (
            "ThumbExpandImm_0x100_mov_w",
            vec![0x4f, 0xf0, 0x00, 0x10],
            0,
            "DDI0403E A5.3.2: imm12<11:8>=0001 && imm8=00 is UNPREDICTABLE",
        ),
        (
            "ThumbExpandImm_0x200_movs_w",
            vec![0x5f, 0xf0, 0x00, 0x20],
            0,
            "DDI0403E A5.3.2: imm12<11:8>=0010 && imm8=00 is UNPREDICTABLE",
        ),
        (
            "ThumbExpandImm_0x300_adds_w",
            vec![0x11, 0xf1, 0x00, 0x30],
            0,
            "DDI0403E A5.3.2: imm12<11:8>=0011 && imm8=00 is UNPREDICTABLE",
        ),
        (
            "IT_false_then_Bcond16",
            vec![0x08, 0xbf, 0x00, 0xd1],
            0,
            "DDI0403E A7.7.12 T1: B<c> inside IT block is ALWAYS UNPREDICTABLE (even last/false)",
        ),
        (
            "IT_false_then_Bcond32",
            vec![0x08, 0xbf, 0x40, 0xf0, 0x00, 0x80],
            0,
            "DDI0403E A7.7.12 T3: B<c>.W inside IT block is ALWAYS UNPREDICTABLE (even last/false)",
        ),
        (
            "IT_false_then_ADD_PC_PC",
            vec![0x08, 0xbf, 0xff, 0x44],
            0,
            "DDI0403E A7.7.4 T2: ADD PC, PC (d==15 && m==15) is UNPREDICTABLE",
        ),
        (
            "ITT_false_then_ADD_PC_Rm_nonlast",
            vec![0x04, 0xbf, 0x87, 0x44, 0x00, 0xbf],
            0,
            "DDI0403E A7.7.4 T2: ADD PC, Rm non-last in IT block is UNPREDICTABLE",
        ),
    ];
    let mut wrongly_accepted = 0usize;
    for (name, bytes, flags, spec_ref) in unpred_cases {
        let mut st = init.clone();
        st.flags = *flags;
        let stop = CODE_BASE + bytes.len() as u32;
        let (r, _) = lean.run_program(
            true,
            CODE_BASE,
            bytes,
            &[(DATA_BASE, &data), (STACK_BASE, &stack)],
            &st,
            stop,
            16,
        )?;
        if let LeanRunResult::Ok { steps, state } = r {
            wrongly_accepted += 1;
            println!(
                "  [SPEC CRITICAL] {name} (bytes={}): Lean ACCEPTED ({steps} steps, pc={:08x}) -- {spec_ref}",
                to_hex(bytes),
                state.pc
            );
        }
    }
    println!(
        "UNPREDICTABLE encodings wrongly accepted by Lean: {}/{}",
        wrongly_accepted,
        unpred_cases.len()
    );
    Ok(())
}
