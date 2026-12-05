use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArchState {
    pub pc: u32,
    pub regs: [u32; 15], // r0..r12, sp (13), lr (14)
    pub flags: u32,      // N[31], Z[30], C[29], V[28], Q[27]
    pub it_state: u8,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LeanRunResult {
    Ok { steps: usize, state: ArchState },
    Fault { steps: usize, pc: u32, reason: String },
    Limit { steps: usize, pc: u32 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LeanDecodeResult {
    None,
    WidePrefix,
    NotWidePrefix,
    Instr {
        feature: String,
        width: usize,
        repr: String,
    },
}

pub struct LeanRunner {
    child: Child,
    stdin: BufWriter<ChildStdin>,
    stdout: BufReader<ChildStdout>,
}

impl LeanRunner {
    pub fn spawn(bin_path: &Path) -> Result<Self, String> {
        let mut child = Command::new(bin_path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|e| format!("failed to spawn {}: {e}", bin_path.display()))?;
        let stdin = BufWriter::new(child.stdin.take().ok_or("no stdin")?);
        let stdout = BufReader::new(child.stdout.take().ok_or("no stdout")?);
        Ok(Self {
            child,
            stdin,
            stdout,
        })
    }

    fn send_recv(&mut self, cmd: &str) -> Result<String, String> {
        writeln!(self.stdin, "{cmd}").map_err(|e| format!("write failed: {e}"))?;
        self.stdin.flush().map_err(|e| format!("flush failed: {e}"))?;
        let mut line = String::new();
        let n = self
            .stdout
            .read_line(&mut line)
            .map_err(|e| format!("read failed: {e}"))?;
        if n == 0 {
            return Err("lean runner EOF".to_string());
        }
        Ok(line.trim_end_matches(['\r', '\n']).to_string())
    }

    pub fn set_prof(&mut self, dsp: bool) -> Result<(), String> {
        let resp = self.send_recv(if dsp { "prof dsp" } else { "prof base" })?;
        if resp != "ok" {
            return Err(format!("prof failed: {resp}"));
        }
        Ok(())
    }

    pub fn decode16_batch(&mut self, hws: &[u16]) -> Result<Vec<LeanDecodeResult>, String> {
        let mut out = Vec::with_capacity(hws.len());
        let mut line = String::new();
        for chunk in hws.chunks(128) {
            for &hw in chunk {
                writeln!(self.stdin, "decode16 {:04x}", hw)
                    .map_err(|e| format!("write failed: {e}"))?;
            }
            self.stdin.flush().map_err(|e| format!("flush failed: {e}"))?;
            for _ in 0..chunk.len() {
                line.clear();
                let n = self
                    .stdout
                    .read_line(&mut line)
                    .map_err(|e| format!("read failed: {e}"))?;
                if n == 0 {
                    return Err("lean runner EOF in batch".to_string());
                }
                out.push(parse_decode_resp(line.trim_end_matches(['\r', '\n']))?);
            }
        }
        Ok(out)
    }

    pub fn decode32_batch(&mut self, pairs: &[(u16, u16)]) -> Result<Vec<LeanDecodeResult>, String> {
        let mut out = Vec::with_capacity(pairs.len());
        let mut line = String::new();
        for chunk in pairs.chunks(128) {
            for &(hw1, hw2) in chunk {
                writeln!(self.stdin, "decode32 {:04x} {:04x}", hw1, hw2)
                    .map_err(|e| format!("write failed: {e}"))?;
            }
            self.stdin.flush().map_err(|e| format!("flush failed: {e}"))?;
            for _ in 0..chunk.len() {
                line.clear();
                let n = self
                    .stdout
                    .read_line(&mut line)
                    .map_err(|e| format!("read failed: {e}"))?;
                if n == 0 {
                    return Err("lean runner EOF in batch".to_string());
                }
                out.push(parse_decode_resp(line.trim_end_matches(['\r', '\n']))?);
            }
        }
        Ok(out)
    }

    pub fn run_program(
        &mut self,
        dsp: bool,
        code_base: u32,
        code_bytes: &[u8],
        mem_regions: &[(u32, &[u8])],
        init: &ArchState,
        stop_pc: u32,
        max_steps: usize,
    ) -> Result<(LeanRunResult, Vec<Vec<u8>>), String> {
        self.set_prof(dsp)?;
        let r = self.send_recv("reset")?;
        if r != "ok" {
            return Err(format!("reset failed: {r}"));
        }
        let r = self.send_recv(&format!("code {:08x} {}", code_base, to_hex(code_bytes)))?;
        if r != "ok" {
            return Err(format!("code failed: {r}"));
        }
        for &(base, bytes) in mem_regions {
            let r = self.send_recv(&format!("mem {:08x} {}", base, to_hex(bytes)))?;
            if r != "ok" {
                return Err(format!("mem failed: {r}"));
            }
        }
        let mut st_cmd = format!("state {:08x}", init.pc);
        for &rv in &init.regs {
            st_cmd.push_str(&format!(" {:08x}", rv));
        }
        st_cmd.push_str(&format!(" {:08x} {:02x}", init.flags, init.it_state));
        let r = self.send_recv(&st_cmd)?;
        if r != "ok" {
            return Err(format!("state failed: {r}"));
        }
        let run_resp = self.send_recv(&format!("run {:08x} {:x}", stop_pc, max_steps))?;
        let res = parse_run_resp(&run_resp)?;
        let mut final_mems = Vec::with_capacity(mem_regions.len());
        for &(base, bytes) in mem_regions {
            let mresp = self.send_recv(&format!("readmem {:08x} {:x}", base, bytes.len()))?;
            let hex = mresp
                .strip_prefix("bytes ")
                .ok_or_else(|| format!("bad readmem resp: {mresp}"))?;
            final_mems.push(from_hex(hex)?);
        }
        Ok((res, final_mems))
    }
}

impl Drop for LeanRunner {
    fn drop(&mut self) {
        let _ = writeln!(self.stdin, "quit");
        let _ = self.stdin.flush();
        let _ = self.child.wait();
    }
}

fn parse_decode_resp(resp: &str) -> Result<LeanDecodeResult, String> {
    if resp == "none" {
        Ok(LeanDecodeResult::None)
    } else if resp == "wide_prefix" {
        Ok(LeanDecodeResult::WidePrefix)
    } else if resp == "not_wide_prefix" {
        Ok(LeanDecodeResult::NotWidePrefix)
    } else if let Some(rest) = resp.strip_prefix("instr ") {
        let mut it = rest.splitn(3, ' ');
        let feature = it.next().ok_or("missing feature")?.to_string();
        let width: usize = it
            .next()
            .ok_or("missing width")?
            .parse()
            .map_err(|_| "bad width")?;
        let repr = it.next().ok_or("missing repr")?.to_string();
        Ok(LeanDecodeResult::Instr {
            feature,
            width,
            repr,
        })
    } else {
        Err(format!("unexpected decode resp: {resp}"))
    }
}

fn parse_run_resp(resp: &str) -> Result<LeanRunResult, String> {
    let parts: Vec<&str> = resp.split_whitespace().collect();
    if parts.is_empty() {
        return Err("empty run resp".into());
    }
    match parts[0] {
        "ok" => {
            if parts.len() != 20 {
                return Err(format!("bad ok arity {}: {resp}", parts.len()));
            }
            let steps = parts[1].parse().map_err(|_| "bad steps")?;
            let pc = u32::from_str_radix(parts[2], 16).map_err(|_| "bad pc")?;
            let mut regs = [0u32; 15];
            for i in 0..15 {
                regs[i] = u32::from_str_radix(parts[3 + i], 16).map_err(|_| "bad reg")?;
            }
            let flags = u32::from_str_radix(parts[18], 16).map_err(|_| "bad flags")?;
            let it_state = u8::from_str_radix(parts[19], 16).map_err(|_| "bad it")?;
            Ok(LeanRunResult::Ok {
                steps,
                state: ArchState {
                    pc,
                    regs,
                    flags,
                    it_state,
                },
            })
        }
        "fault" => {
            let steps = parts.get(1).and_then(|s| s.parse().ok()).unwrap_or(0);
            let pc = parts
                .get(2)
                .and_then(|s| u32::from_str_radix(s, 16).ok())
                .unwrap_or(0);
            let reason = if parts.len() > 3 {
                parts[3..].join(" ")
            } else {
                String::new()
            };
            Ok(LeanRunResult::Fault { steps, pc, reason })
        }
        "limit" => {
            let steps = parts.get(1).and_then(|s| s.parse().ok()).unwrap_or(0);
            let pc = parts
                .get(2)
                .and_then(|s| u32::from_str_radix(s, 16).ok())
                .unwrap_or(0);
            Ok(LeanRunResult::Limit { steps, pc })
        }
        _ => Err(format!("unexpected run resp: {resp}")),
    }
}

pub fn to_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push_str(&format!("{:02x}", b));
    }
    s
}

pub fn from_hex(s: &str) -> Result<Vec<u8>, String> {
    if s.len() % 2 != 0 {
        return Err("odd hex len".into());
    }
    let mut out = Vec::with_capacity(s.len() / 2);
    let bs = s.as_bytes();
    for i in (0..bs.len()).step_by(2) {
        let pair = std::str::from_utf8(&bs[i..i + 2]).map_err(|_| "utf8")?;
        let v = u8::from_str_radix(pair, 16).map_err(|_| "hex")?;
        out.push(v);
    }
    Ok(out)
}
