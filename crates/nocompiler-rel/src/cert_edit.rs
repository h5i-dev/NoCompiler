//! Text edits of a certificate in the text notation, for certificates derived from another:
//! `cert relocate` (one side's code moved by a fixed offset) and `cert splice` (lines inserted
//! after an anchor). Both copy every other line unchanged.

use std::fmt::Write as _;

use clap::Args;

use crate::cert_cli::Side;

#[derive(Args)]
pub struct RelocateArgs {
    /// The certificate (text notation).
    file: String,
    /// The side whose addresses move.
    #[arg(long, value_enum)]
    side: Side,
    /// The offset (hex, `0x…`; may be negative: `-0x…`).
    #[arg(long, value_name = "OFFSET", allow_hyphen_values = true)]
    by: String,
    /// The side's labels (JSON object `{label: address}`) to move too.
    #[arg(long, value_name = "IN.json", requires = "labels_out")]
    labels: Option<String>,
    /// Where the moved labels go.
    #[arg(long, value_name = "OUT.json", requires = "labels")]
    labels_out: Option<String>,
    /// A comment line put first (`# …`).
    #[arg(long)]
    header: Option<String>,
    /// Write the certificate here (default: stdout).
    #[arg(short, long, value_name = "OUT.cert")]
    out: Option<String>,
}

#[derive(Args)]
pub struct SpliceArgs {
    /// The certificate (text notation).
    file: String,
    /// The lines to insert.
    #[arg(long, value_name = "FILE")]
    lines: String,
    /// Insert after the first line starting with this prefix; repeated, each searched from the
    /// previous match on.
    #[arg(
        long,
        value_name = "PREFIX",
        required = true,
        allow_hyphen_values = true
    )]
    after: Vec<String>,
    /// A comment line put first (`# …`).
    #[arg(long)]
    header: Option<String>,
    /// Write the certificate here (default: stdout).
    #[arg(short, long, value_name = "OUT.cert")]
    out: Option<String>,
}

fn read(path: &str) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))
}

fn write_out(out: &Option<String>, text: String) -> Result<String, String> {
    match out {
        Some(path) => {
            std::fs::write(path, text).map_err(|e| format!("{path}: {e}"))?;
            Ok(String::new())
        }
        None => Ok(text),
    }
}

fn with_header(header: &Option<String>, lines: Vec<String>) -> String {
    let mut s = String::new();
    if let Some(h) = header {
        let _ = writeln!(s, "# {h}");
    }
    for l in lines {
        s.push_str(&l);
        s.push('\n');
    }
    s
}

fn parse_offset(s: &str) -> Result<i128, String> {
    let (neg, h) = match s.strip_prefix('-') {
        Some(h) => (true, h),
        None => (false, s),
    };
    let h = h.strip_prefix("0x").ok_or("--by: expected 0x… (hex)")?;
    let v = i128::from_str_radix(h, 16).map_err(|e| format!("--by: {e}"))?;
    Ok(if neg { -v } else { v })
}

fn moved(a: &str, by: i128) -> Result<Option<String>, String> {
    let Some(h) = a.strip_prefix("0x") else {
        return Ok(None); // a label: moved through the labels file
    };
    let v = i128::from_str_radix(h, 16).map_err(|e| format!("{a}: {e}"))? + by;
    if !(0..1 << 64).contains(&v) {
        return Err(format!("{a} moved out of the address space"));
    }
    Ok(Some(format!("{v:#x}")))
}

/// One line with the side's addresses moved: `sum S A exit B …`, `map S A exit B …`, and the
/// side's part `S A exit B` of a `reorder` header.
fn relocate_line(line: &str, side: &str, by: i128) -> Result<String, String> {
    let w: Vec<&str> = line.split(' ').collect();
    let mut out: Vec<String> = w.iter().map(|s| s.to_string()).collect();
    let at = match w.first() {
        Some(&"sum") | Some(&"map") if w.get(1) == Some(&side) => Some(1),
        Some(&"reorder") => w.iter().position(|t| *t == side),
        _ => None,
    };
    if let Some(i) = at {
        if w.get(i + 2) == Some(&"exit") {
            for k in [i + 1, i + 3] {
                if let Some(m) = w.get(k).map(|a| moved(a, by)).transpose()?.flatten() {
                    out[k] = m;
                }
            }
        }
    }
    Ok(out.join(" "))
}

impl RelocateArgs {
    pub fn run(&self) -> Result<String, String> {
        let by = parse_offset(&self.by)?;
        let side = match self.side {
            Side::L => "L",
            Side::R => "R",
        };
        let lines = read(&self.file)?
            .lines()
            .map(|l| relocate_line(l, side, by))
            .collect::<Result<Vec<_>, _>>()?;
        if let (Some(input), Some(output)) = (&self.labels, &self.labels_out) {
            let text = read(input)?;
            let labels: serde_json::Map<String, serde_json::Value> =
                serde_json::from_str(&text).map_err(|e| format!("{input}: {e}"))?;
            // The input's key order and Python's `json.dumps` spacing, so a relocated file
            // diffs against its source line for line.
            let mut keys: Vec<(usize, String)> = Vec::new();
            for (k, v) in labels {
                let a = v
                    .as_u64()
                    .ok_or(format!("{input}: {k}: an address expected"))?;
                let m = u64::try_from(a as i128 + by)
                    .map_err(|_| format!("{input}: {k} moved out of the address space"))?;
                let key = serde_json::to_string(&k).map_err(|e| e.to_string())?;
                keys.push((text.find(&key).unwrap_or(usize::MAX), format!("{key}: {m}")));
            }
            keys.sort();
            let items: Vec<String> = keys.into_iter().map(|(_, kv)| kv).collect();
            let text = format!("{{{}}}\n", items.join(", "));
            std::fs::write(output, text).map_err(|e| format!("{output}: {e}"))?;
        }
        write_out(&self.out, with_header(&self.header, lines))
    }
}

impl SpliceArgs {
    pub fn run(&self) -> Result<String, String> {
        let mut lines: Vec<String> = read(&self.file)?.lines().map(str::to_string).collect();
        let insert: Vec<String> = read(&self.lines)?.lines().map(str::to_string).collect();
        let mut at = 0;
        for (n, prefix) in self.after.iter().enumerate() {
            let from = if n == 0 { 0 } else { at + 1 };
            at = (from..lines.len())
                .find(|&k| lines[k].starts_with(prefix.as_str()))
                .ok_or(format!("no line starting with `{prefix}`"))?;
        }
        lines.splice(at + 1..at + 1, insert);
        write_out(&self.out, with_header(&self.header, lines))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_side_moves() {
        assert_eq!(
            relocate_line("sum R 0x10 exit 0x20 # c", "R", 0x100).unwrap(),
            "sum R 0x110 exit 0x120 # c"
        );
        assert_eq!(
            relocate_line("sum L 0x10 exit 0x20", "R", 0x100).unwrap(),
            "sum L 0x10 exit 0x20"
        );
        assert_eq!(
            relocate_line("reorder L 0x1 exit 0x2 R .A exit 0x4", "R", 0x10).unwrap(),
            "reorder L 0x1 exit 0x2 R .A exit 0x14"
        );
        assert!(relocate_line("map R 0x10 exit 0x20", "R", -0x20).is_err());
    }
}
