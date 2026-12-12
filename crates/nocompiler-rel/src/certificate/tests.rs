use super::*;

#[test]
fn expressions_round_trip() {
    let names = BTreeMap::new();
    for s in [
        "a0 + 8 * a1 - 8 * v200",
        "v200 <=u a1",
        "8 * a1 == 0 || a0 <=u a0 + 8 * a1 - 1",
        "a0 & 7 == 0",
        "a1 <u 2**62",
    ] {
        let t = parse_expr(s, &names, Target::Riscv64).unwrap();
        let back = text(&tidy(t.clone()), &BTreeMap::new(), 0);
        assert_eq!(
            parse_expr(&back, &names, Target::Riscv64).unwrap(),
            t,
            "{s} -> {back}"
        );
    }
    assert_eq!(
        parse_expr("-1", &names, Target::Riscv64).unwrap(),
        T::Lit(u64::MAX)
    );
    assert_eq!(
        parse_expr("2**64", &names, Target::Riscv64).unwrap(),
        T::Lit(0)
    );
    assert!(parse_expr("a0 $ a1", &names, Target::Riscv64).is_err());
    assert!(parse_expr("foo + 1", &names, Target::Riscv64).is_err());
}

#[test]
fn sep_is_an_entry_fact() {
    let names = BTreeMap::new();
    let with = parse_certificate_lean(
        Target::Riscv64,
        "sep a0, 8*a2, a1, 64\n",
        None,
        None,
        None,
        None,
    )
    .unwrap();
    let by_hand = parse_certificate_lean(
        Target::Riscv64,
        "pre a0 <=u a0 + 8*a2\npre a1 <=u a1 + 64\npre a0 + 8*a2 <=u a1 || a1 + 64 <=u a0\n",
        None,
        None,
        None,
        None,
    )
    .unwrap();
    assert_eq!(with, by_hand);
    // with a cut: the fact is the cut's too (proved on arrival, assumed after)
    let cut = parse_certificate_lean(
        Target::Riscv64,
        "sep a0, 8, a1, 8\ncut L 0x1000 R 0x2000\n",
        None,
        None,
        None,
        None,
    )
    .unwrap();
    for f in sep_facts("a0, 8, a1, 8").unwrap() {
        let fact = lean(&parse_expr(&f, &names, Target::Riscv64).unwrap());
        assert_eq!(cut.matches(&fact).count(), 2, "{cut}");
    }
    for bad in [
        "sep a0, 8, a1",
        "sep a0, 8, a1, 8, 9",
        "sep a0, , a1, 8",
        "sep a0 8 a1 8",
    ] {
        assert!(
            parse_certificate_lean(Target::Riscv64, bad, None, None, None, None).is_err(),
            "{bad}"
        );
    }
    // commas inside calls are not separators
    assert!(
        parse_certificate_lean(
            Target::Riscv64,
            "sep max(a0, a1), 8, a2, 8\n",
            None,
            None,
            None,
            None
        )
        .is_ok()
    );
}

#[test]
fn use_is_a_lemma_hint() {
    // a row-major index bound, written in a cut with its variable names
    let src = "cut L 0x1000 R 0x2000\n  vars p oc\n  use rowMajor p, a2, oc, a3, 2**16, 2**16\n";
    let c = parse_certificate_lean(Target::Riscv64, src, None, None, None, None).unwrap();
    assert!(
        c.contains("lemmas := [{ lem := .rowMajor, args := ["),
        "{c}"
    );
    // printed back as a `use` line, and the same certificate again
    let back = format_certificate(&c, Target::Riscv64, None, None).unwrap();
    assert!(back.contains("use rowMajor "), "{back}");
    assert_eq!(
        parse_certificate_lean(Target::Riscv64, &back, None, None, None, None).unwrap(),
        c
    );
    assert!(
        parse_certificate_lean(
            Target::Riscv64,
            "use mulBound a0, a1, 256, 256\n",
            None,
            None,
            None,
            None
        )
        .is_ok()
    );
    assert!(
        parse_certificate_lean(
            Target::Riscv64,
            "use mulLe a0, a1, a2, a3, 8, 8\n",
            None,
            None,
            None,
            None
        )
        .is_ok()
    );
    for bad in [
        // unknown lemma, wrong number of terms
        "use rowMajr a0, a1, a2, a3, 8, 8",
        "use rowMajor a0, a1, a2, a3, 8",
        "use mulBound a0, a1, 256",
        // bounds not constants, or their product overflows
        "use rowMajor a0, a1, a2, a3, a4, 8",
        "use mulBound a0, a1, 2**32, 2**32",
        "use rowMajor",
    ] {
        assert!(
            parse_certificate_lean(Target::Riscv64, bad, None, None, None, None).is_err(),
            "{bad}"
        );
    }
}

#[test]
fn separate_cut_memory_round_trips() {
    let input =
        "entry-mem-r 7\ncut L 0x1000 R 0x2000\n  mem 4\n  mem-r 5\n  keep-mem-l\n  keep-mem-r\n";
    let encoded = parse_certificate_lean(Target::Riscv64, input, None, None, None, None).unwrap();
    assert!(encoded.contains("entryMemR := 7"));
    assert!(encoded.contains("memRight := (.some 5)"));
    let decoded = format_certificate(&encoded, Target::Riscv64, None, None).unwrap();
    assert!(decoded.contains("  mem 4\n  mem-r 5\n  keep-mem-l\n  keep-mem-r\n"));
    assert_eq!(
        parse_certificate_lean(Target::Riscv64, &decoded, None, None, None, None).unwrap(),
        encoded
    );
}

#[test]
fn exit_addresses_round_trip() {
    let encoded = parse_certificate_lean(
        Target::Riscv64,
        "exit 0x11120\nexit 0x2000\n",
        None,
        None,
        None,
        None,
    )
    .unwrap();
    assert!(
        encoded.contains("exits := [0x11120#64, 0x2000#64]"),
        "{encoded}"
    );
    let decoded = format_certificate(&encoded, Target::Riscv64, None, None).unwrap();
    assert!(decoded.contains("exit 0x11120\nexit 0x2000\n"), "{decoded}");
    assert_eq!(
        parse_certificate_lean(Target::Riscv64, &decoded, None, None, None, None).unwrap(),
        encoded
    );
    // an odd address, a missing or extra operand, an unknown label
    for bad in [
        "exit 0x11121\n",
        "exit\n",
        "exit 0x10 0x20\n",
        "exit nowhere\n",
    ] {
        assert!(
            parse_certificate_lean(Target::Riscv64, bad, None, None, None, None).is_err(),
            "{bad}"
        );
    }
}

#[test]
fn literals() {
    assert_eq!(lit_text(5), "5");
    assert_eq!(lit_text(1 << 20), "2**20");
    assert_eq!(lit_text(0x12345), "0x12345");
    assert_eq!(lit_text(u64::MAX), "-1");
}

#[test]
fn lean_terms() {
    let v = LeanParser::new("(.rop NoCompiler.ROp.add (.var 10) (.lit 0x8#64))")
        .value()
        .unwrap();
    assert_eq!(
        text(&tm_of_lean(&v).unwrap(), &BTreeMap::new(), 0),
        "a0 + 8"
    );
    assert_eq!(
        explain_text("bad (.br .bltu (.var 11) (.lit 0x4#64)) here"),
        "bad a1 <u 4 here"
    );
}

/// The `reorder` block of `RelTests/Reorder/Basic.lean` (forward vs backward `out[i] = in[i] + 1`):
/// the Lean test checks this literal (`RC`), so the two stay in sync.
pub(crate) const REORDER_SRC: &str = "\
pre a0 + a2 <=u a1
pre a1 <u 0x1000000000000000
pre a0 <u 0x1000000000000000
pre a2 <u 0x100000000
reorder L 0x1004 exit 0x1020 R 0x2004 exit 0x2020
  vars c
  L t0 = c
  L free t1 t2
  R t0 = c
  R free t1 t2
  fact L c <u a2
  fact R 1 <=u c
  fact R c <=u a2
  rank L t0
  rank R a2 - t0
  count L a2
  count R a2
  cell L a0 + t0
  cell R a0 + t0 - 1
  out a0
  len a2
";

#[test]
fn reorder_block() {
    let ros = parse_certificate(REORDER_SRC, Target::Riscv64, None, None, None, None)
        .unwrap()
        .reorders;
    assert_eq!(ros.len(), 1);
    println!("{}", ros[0]);
    assert_eq!(ros[0], REORDER_LEAN);
}

/// `REORDER_SRC` as a block of the general checker (`RelTests/Reorder/Block.lean`, `BT`):
/// `block`, a bound variable and the registers the code after the nests reads.
fn reorder_gen_src() -> String {
    let mut t = REORDER_SRC.to_string() + "  block\n  bind a0 = a0\n";
    for s in ["L", "R"] {
        for r in [
            "ra", "sp", "s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9",
        ] {
            t += &format!("  exit {s} {r} = {r}\n");
        }
        t += &format!("  exit {s} s10 = s10\n  exit {s} s11 = s11\n");
    }
    t
}

#[test]
fn reorder_gen_block() {
    let ros = parse_certificate(&reorder_gen_src(), Target::Riscv64, None, None, None, None)
        .unwrap()
        .reorders;
    assert_eq!(ros.len(), 1);
    assert_eq!(ros[0], REORDER_GEN_LEAN);
}

/// Preludes, kept words, write zones and exit variables, as Lean fields.
#[test]
fn reorder_block_parts() {
    let src = REORDER_SRC.to_string()
        + "  block\n  bind sp = sp - 32\n  keep L sp + 24 = s0\n  wzone R 16 0\n\
           \x20 prelude L at 0x1000\n  prelude L free t0\n  prelude L fact a2 <u 9\n\
           \x20 exit vars e\n  exit L t0 = e\n  exit L fact e == a2\n  exit R sp = sp\n";
    let ros = parse_certificate(&src, Target::Riscv64, None, None, None, None)
        .unwrap()
        .reorders;
    let b = &ros[0];
    for part in [
        "bind := [((2 : Nat), ((.rop .sub (.var 2) (.lit 0x20#64)) : Tm))]",
        "keepL := [(((.rop .add (.var 2) (.lit 0x18#64)) : Tm), ((.var 8) : Tm))]",
        "wzone := some (16, 0)",
        "preL := some { C := { pcL := 0x1000#64",
        "rank := (.lit 0x0#64), N := (.lit 0x1#64), cells := []",
        "exitC := some { pcL := 0x1020#64, pcR := 0x1020#64, vars := [64], regsL := [((5 : Reg), ((.var 64) : Tm))]",
    ] {
        assert!(b.contains(part), "{part} not in {b}");
    }
    assert!(!b.contains("preR"));
    // `block` needs both exits
    let bad = REORDER_SRC.to_string() + "  block\n  exit L sp = sp\n";
    assert!(parse_certificate(&bad, Target::Riscv64, None, None, None, None).is_err());
}

/// The slot and cut-variable block of `RelTests/Reorder/Basic.lean` (`RC2`): `out` kept at
/// `sp - 8` on the left, the right rank `N - c` over the cut variable `c`.
pub(crate) const REORDER2_SRC: &str = "\
pre a0 + a2 <=u a1
pre a1 <u 0x1000000000000000
pre a0 <u 0x1000000000000000
pre a2 <u 0x100000000
pre a0 + a2 <=u sp - 8
pre a1 + a2 + 8 <=u sp - 8
pre 8 <=u sp
pre sp <u 0x4000000000000000
zone 8
reorder L 0x5008 exit 0x5028 R 0x2004 exit 0x2020
  vars c
  L t0 = c
  L free t1 t2 t3
  slot L sp - 8 8 = a0
  R t0 = c
  R free t1 t2
  fact L c <u a2
  fact R 1 <=u c
  fact R c <=u a2
  rank L t0
  rank R a2 - c
  count L a2
  count R a2
  cell L ld(M0, sp - 8) + t0
  cell R a0 + t0 - 1
  out a0
  len a2
";

#[test]
fn reorder_slot_cvar() {
    let ros = parse_certificate(REORDER2_SRC, Target::Riscv64, None, None, None, None)
        .unwrap()
        .reorders;
    println!("{}", ros[0]);
    assert!(
        ros[0].contains("(.slot 2 0xfffffffffffffff8#64)"),
        "{}",
        ros[0]
    );
    assert!(ros[0].contains("(.cvar 32)"), "{}", ros[0]);
    assert_eq!(ros[0], REORDER2_LEAN);
}

#[test]
fn reorder_rejects() {
    for bad in [
        // a cell that is not affine in the registers
        "reorder L 0x1004 exit 0x1020 R 0x2004 exit 0x2020\n  rank L t0\n  rank R t0\n  count L a2\n  count R a2\n  cell L a0 & t0\n  cell R a0\n  out a0\n  len a2\n",
        // no cells on one side
        "reorder L 0x1004 exit 0x1020 R 0x2004 exit 0x2020\n  rank L t0\n  rank R t0\n  count L a2\n  count R a2\n  cell L a0\n  out a0\n  len a2\n",
        // a cut variable in a cell
        "reorder L 0x1004 exit 0x1020 R 0x2004 exit 0x2020\n  vars c\n  rank L c\n  rank R t0\n  count L a2\n  count R a2\n  cell L a0 + c\n  cell R a0\n  out a0\n  len a2\n",
        // a slot not at a register plus a constant
        "reorder L 0x1004 exit 0x1020 R 0x2004 exit 0x2020\n  rank L t0\n  rank R t0\n  count L a2\n  count R a2\n  cell L ld(M0, a0 + t0)\n  cell R a0\n  out a0\n  len a2\n",
        // missing exit
        "reorder L 0x1004 R 0x2004\n",
    ] {
        assert!(
            parse_certificate(bad, Target::Riscv64, None, None, None, None).is_err(),
            "{bad}"
        );
    }
}

/// The `sum` block of `RelTests/Summary/SumRule.lean` (`f`: a byte sum with a 64-bit accumulator);
/// the Lean test checks the literal this writes (`SC`).
pub(crate) const SUM_SRC: &str = "\
sum L 0x1008 exit 0x101c
  vars k a s
  head t0 = k
  head a3 = a
  head free t1 t2
  exit a3 = s
  exit free t0 t1 t2
  fact k <u a2
  fact a2 <u 0x100000000
  counter k
  acc a
  result s
  term lbu(M1, a1 + k)
  bound a2
  fuel 16
";

#[test]
fn sum_block() {
    let ct = parse_certificate(SUM_SRC, Target::Riscv64, None, None, None, None).unwrap();
    assert_eq!(ct.sums.len(), 1);
    println!("{}", ct.sums[0].1);
    assert_eq!(ct.sums[0], (0, SUM_LEAN.to_string()));
}

/// The packing loop of the conv candidate (`RelTests/Summary/MapRule.lean`, `MK`): with the counter
/// `k = a2` from `w = a6`, iteration `k` stores `(lb[k + D] << 24) + lb[k]` at
/// `buf + 8(k - w)`.
pub(crate) const MAP_SRC: &str = "\
pre s10 <u 0x100000000
pre a6 + s10 + s10 <=u a5
pre a5 <u 0x1000000000000000
pre a6 <u 0x1000000000000000
map L 0xc00c exit 0xc034
  vars k
  head a0 = a5 + 8 * (k - a6)
  head a1 = s10 - (k - a6)
  head a2 = k
  head free a3 a4
  exit free a0 a1 a2 a3 a4
  fact a6 <=u k
  fact k <u a6 + s10
  counter k
  start a6
  base a5
  store slli(lb(M1, k + s10), 24) + lb(M1, k)
  bound a6 + s10
  fuel 16
";

#[test]
fn map_block() {
    let ct = parse_certificate(MAP_SRC, Target::Riscv64, None, None, None, None).unwrap();
    println!("{}", ct.sums[0].1);
    assert_eq!(ct.sums[0], (0, MAP_LEAN.to_string()));
}

/// `MK` in `RelTests/Summary/MapRule.lean`.
const MAP_LEAN: &str = r#"{ C := { pcL := 0xc00c#64, pcR := 0xc00c#64, vars := [32], regsL := [((10 : Reg), ((.rop .add (.var 15) (.rop .mul (.lit 0x8#64) (.rop .sub (.var 32) (.var 16)))) : Tm)), ((11 : Reg), ((.rop .sub (.var 26) (.rop .sub (.var 32) (.var 16))) : Tm)), ((12 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((5 : Reg), ((.var 5) : Tm)), ((6 : Reg), ((.var 6) : Tm)), ((7 : Reg), ((.var 7) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((10 : Reg), ((.rop .add (.var 15) (.rop .mul (.lit 0x8#64) (.rop .sub (.var 32) (.var 16)))) : Tm)), ((11 : Reg), ((.rop .sub (.var 26) (.rop .sub (.var 32) (.var 16))) : Tm)), ((12 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((5 : Reg), ((.var 5) : Tm)), ((6 : Reg), ((.var 6) : Tm)), ((7 : Reg), ((.var 7) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.br .bltu (.var 26) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 15) (.rop .add (.rop .add (.var 16) (.var 26)) (.var 26)))) : Tm), ((.br .bltu (.var 15) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 16) (.lit 0x1000000000000000#64)) : Tm), ((.bnot (.br .bltu (.var 32) (.var 16))) : Tm), ((.br .bltu (.var 32) (.rop .add (.var 16) (.var 26))) : Tm)] }, E := { pcL := 0xc034#64, pcR := 0xc034#64, vars := [], regsL := [((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((5 : Reg), ((.var 5) : Tm)), ((6 : Reg), ((.var 6) : Tm)), ((7 : Reg), ((.var 7) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((5 : Reg), ((.var 5) : Tm)), ((6 : Reg), ((.var 6) : Tm)), ((7 : Reg), ((.var 7) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [] }, k := 32, k0 := ((.var 16) : Tm), fixed := [], base := ((.var 15) : Tm), h := ((.rop .add (.sh .slli (.ld .lb (.mvar 1) (.rop .add (.var 32) (.var 26))) 24) (.ld .lb (.mvar 1) (.var 32))) : Tm), N := ((.rop .add (.var 16) (.var 26)) : Tm), fuel := 16 }"#;

#[test]
fn sum_rejects() {
    for bad in [
        // no exit
        "sum L 0x1008\n",
        // a counter that is not a declared variable
        "sum L 0x1008 exit 0x101c\n  vars a s\n  counter k\n",
        // no term
        "sum L 0x1008 exit 0x101c\n  vars k a s\n  counter k\n  acc a\n  result s\n  bound a2\n",
        // an unknown line
        "sum L 0x1008 exit 0x101c\n  rank L t0\n",
    ] {
        assert!(
            parse_certificate(bad, Target::Riscv64, None, None, None, None).is_err(),
            "{bad}"
        );
    }
}

/// A reorder block whose left cells go through `mulw` (`RelTests/Reorder/Hint.lean`, `RH`):
/// the `mulwExact` hint makes `mulw(c, 2) == c * 2` known inside the unit.
pub(crate) const REORDER_HINT_SRC: &str = "\
pre a0 + 2 * a2 <=u a1
pre a1 <u 0x1000000000000000
pre a0 <u 0x1000000000000000
pre a2 <u 0x40000000
reorder L 0x6004 exit 0x602c R 0x7004 exit 0x7028
  vars c
  L t0 = c
  L free t1 t2 t3 t4
  R t0 = c
  R free t1 t2 t3
  fact L c <u a2
  fact R c <u a2
  rank L t0
  rank R t0
  count L a2
  count R a2
  cell L a0 + mulw(t0, 2)
  cell L a0 + mulw(t0, 2) + 1
  cell R a0 + t0 * 2
  cell R a0 + t0 * 2 + 1
  out a0
  len 2 * a2
  use mulwExact c, 2, 0x3fffffff, 2
";

#[test]
fn reorder_hint_block() {
    let ros = parse_certificate(REORDER_HINT_SRC, Target::Riscv64, None, None, None, None)
        .unwrap()
        .reorders;
    println!("{}", ros[0]);
    assert_eq!(ros[0], REORDER_HINT_LEAN);
    // a bound over the 32-bit limit is rejected
    let bad = REORDER_HINT_SRC.replace("0x3fffffff, 2", "0x3fffffff, 3");
    assert!(parse_certificate(&bad, Target::Riscv64, None, None, None, None).is_err());
}

/// `RH` in `RelTests/Reorder/Hint.lean`.
const REORDER_HINT_LEAN: &str = r#"{ left := { C := { pcL := 0x6004#64, pcR := 0x6004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.rop .mul (.lit 0x2#64) (.var 12))))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x40000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0x602c#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.rw .mulw (.reg 5) (.lit 0x2#64))), (.add (.add (.reg 10) (.rw .mulw (.reg 5) (.lit 0x2#64))) (.lit 0x1#64))], zone := 0, fuel := 64 }, right := { C := { pcL := 0x7004#64, pcR := 0x7004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.rop .mul (.lit 0x2#64) (.var 12))))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x40000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0x7028#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.mul (.reg 5) (.lit 0x2#64))), (.add (.add (.reg 10) (.mul (.reg 5) (.lit 0x2#64))) (.lit 0x1#64))], zone := 0, fuel := 64 }, out := ((.var 10) : Tm), len := ((.rop .mul (.lit 0x2#64) (.var 12)) : Tm), lemmas := [{ lem := .mulwExact, args := [((.var 32) : Tm), ((.lit 0x2#64) : Tm), ((.lit 0x3fffffff#64) : Tm), ((.lit 0x2#64) : Tm)] }] }"#;

/// A reorder whose left units pass an inner summing loop (`RelTests/Reorder/Jump.lean`, `RJ`):
/// the left side's `sum` block is its jump.
pub(crate) const REORDER_JUMP_SRC: &str = "\
pre a0 + a2 <=u a1
pre a1 <u 0x1000000000000000
pre a0 <u 0x1000000000000000
pre a2 <u 0x100000000
pre 0 <u a3
pre a3 <u 0x100000000
reorder L 0x8004 exit 0x803c R 0x2004 exit 0x2020
  vars c
  L t0 = c
  L free t1 t2 t4 t5 t6
  R t0 = c
  R free t1 t2
  fact L c <u a2
  fact R 1 <=u c
  fact R c <=u a2
  rank L t0
  rank R a2 - t0
  count L a2
  count R a2
  cell L a0 + t0
  cell R a0 + t0 - 1
  out a0
  len a2
sum L 0x800c exit 0x8020
  vars k a f s
  head t4 = k
  head t5 = a
  head t0 = f
  head free t1 t2 t6
  exit t0 = f
  exit t5 = s
  exit free t1 t2 t4 t6
  fact k <u a3
  counter k
  acc a
  result s
  fixed f
  term lbu(M1, a1 + k)
  bound a3
  fuel 16
";

#[test]
fn reorder_jump_block() {
    let ros = parse_certificate(REORDER_JUMP_SRC, Target::Riscv64, None, None, None, None)
        .unwrap()
        .reorders;
    println!("{}", ros[0]);
    assert_eq!(ros[0], REORDER_JUMP_LEAN);
}

/// Both sides' units sum `a3` bytes at `a4` and add the sum to the copied byte
/// (`RelTests/Reorder/Link.lean`, `RK`): each side's jump has a declared summary over the
/// unit's start, and the link equates the two results.
pub(crate) const REORDER_LINK_SRC: &str = "\
pre a0 + a2 <=u a1
pre a1 <u 0x1000000000000000
pre a0 <u 0x1000000000000000
pre a2 <u 0x100000000
pre 0 <u a3
pre a3 <u 0x100000000
pre a4 + a3 <=u a0
pre a4 <u 0x1000000000000000
reorder L 0x9004 exit 0x903c R 0xa004 exit 0xa03c
  vars c
  L t0 = c
  L free t1 t2 t4 t5 t6
  R t0 = c
  R free t1 t2 t4 t5 t6
  fact L c <u a2
  fact R 1 <=u c
  fact R c <=u a2
  rank L t0
  rank R a2 - t0
  count L a2
  count R a2
  cell L a0 + t0
  cell R a0 + t0 - 1
  out a0
  len a2
  declare L 0 counter i from 0 at 0 count a3 term lbu(M1, a4 + i)
  declare R 0 counter i from 0 at 0 count a3 term lbu(M1, a4 + i)
  link sum L 0 == sum R 0
sum L 0x900c exit 0x9020
  vars k a f s
  head t4 = k
  head t5 = a
  head t0 = f
  head free t1 t2 t6
  exit t0 = f
  exit t5 = s
  exit free t1 t2 t4 t6
  fact k <u a3
  counter k
  acc a
  result s
  fixed f
  term lbu(M1, a4 + k)
  bound a3
  fuel 16
sum R 0xa010 exit 0xa024
  vars k a f s
  head t4 = k
  head t5 = a
  head t0 = f
  head free t1 t2 t6
  exit t0 = f
  exit t5 = s
  exit free t1 t2 t4 t6
  fact k <u a3
  counter k
  acc a
  result s
  fixed f
  term lbu(M1, a4 + k)
  bound a3
  fuel 16
";

#[test]
fn reorder_link_block() {
    let ros = parse_certificate(REORDER_LINK_SRC, Target::Riscv64, None, None, None, None)
        .unwrap()
        .reorders;
    println!("{}", ros[0]);
    assert_eq!(ros[0], REORDER_LINK_LEAN);
}

/// A link conditional on the compared cells: `¬(cL = cR) ∨ sumR = sumL`, both relabelled
/// into the joint valuation (entry variables shared, cut variables `2v` / `2v + 1`).
#[test]
fn reorder_link_if() {
    let src = REORDER_LINK_SRC.replace(
        "link sum L 0 == sum R 0",
        "link if L a0 + c == R a0 + c - 1 then R sum0 == L sum0",
    );
    let ros = parse_certificate(&src, Target::Riscv64, None, None, None, None)
        .unwrap()
        .reorders;
    let want = "links := [((.ite (.bnot (.br .beq (.rop .add (.var 20) (.var 64)) \
        (.rop .sub (.rop .add (.var 20) (.var 65)) (.lit 0x1#64)))) (.blit true) \
        (.br .beq (.var 2097153) (.var 2097152))) : Tm)]";
    assert!(ros[0].contains(want), "{}", ros[0]);
    assert!(
        parse_certificate(
            &REORDER_LINK_SRC.replace(
                "link sum L 0 == sum R 0",
                "link if L c == R c then L sum0 == R sum0"
            ),
            Target::Riscv64,
            None,
            None,
            None,
            None
        )
        .is_err()
    );
}

/// `RK` in `RelTests/Reorder/Link.lean`.
const REORDER_LINK_LEAN: &str = r#"{ left := { C := { pcL := 0x9004#64, pcR := 0x9004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.lit 0x0#64) (.var 13)) : Tm), ((.br .bltu (.var 13) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 10) (.rop .add (.var 14) (.var 13)))) : Tm), ((.br .bltu (.var 14) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0x903c#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.reg 5))], zone := 0, fuel := 64, jumps := [{ C := { pcL := 0x900c#64, pcR := 0x900c#64, vars := [32, 33, 34], regsL := [((29 : Reg), ((.var 32) : Tm)), ((30 : Reg), ((.var 33) : Tm)), ((5 : Reg), ((.var 34) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], regsR := [((29 : Reg), ((.var 32) : Tm)), ((30 : Reg), ((.var 33) : Tm)), ((5 : Reg), ((.var 34) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.lit 0x0#64) (.var 13)) : Tm), ((.br .bltu (.var 13) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 10) (.rop .add (.var 14) (.var 13)))) : Tm), ((.br .bltu (.var 14) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 32) (.var 13)) : Tm)] }, E := { pcL := 0x9020#64, pcR := 0x9020#64, vars := [34, 35], regsL := [((5 : Reg), ((.var 34) : Tm)), ((30 : Reg), ((.var 35) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], regsR := [((5 : Reg), ((.var 34) : Tm)), ((30 : Reg), ((.var 35) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], facts := [] }, k := 32, a := 33, s := 35, fixed := [34], g := ((.ld .lbu (.mvar 1) (.rop .add (.var 14) (.var 32))) : Tm), N := ((.var 13) : Tm), fuel := 16, w32 := false }], jdepth := 1 }, right := { C := { pcL := 0xa004#64, pcR := 0xa004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.lit 0x0#64) (.var 13)) : Tm), ((.br .bltu (.var 13) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 10) (.rop .add (.var 14) (.var 13)))) : Tm), ((.br .bltu (.var 14) (.lit 0x1000000000000000#64)) : Tm), ((.bnot (.br .bltu (.var 32) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.var 12) (.var 32))) : Tm)] }, exit := 0xa03c#64, rank := (.add (.reg 12) (.mul (.lit 0xffffffffffffffff#64) (.reg 5))), N := (.reg 12), cells := [(.add (.add (.reg 10) (.reg 5)) (.mul (.lit 0xffffffffffffffff#64) (.lit 0x1#64)))], zone := 0, fuel := 64, jumps := [{ C := { pcL := 0xa010#64, pcR := 0xa010#64, vars := [32, 33, 34], regsL := [((29 : Reg), ((.var 32) : Tm)), ((30 : Reg), ((.var 33) : Tm)), ((5 : Reg), ((.var 34) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], regsR := [((29 : Reg), ((.var 32) : Tm)), ((30 : Reg), ((.var 33) : Tm)), ((5 : Reg), ((.var 34) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.lit 0x0#64) (.var 13)) : Tm), ((.br .bltu (.var 13) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 10) (.rop .add (.var 14) (.var 13)))) : Tm), ((.br .bltu (.var 14) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 32) (.var 13)) : Tm)] }, E := { pcL := 0xa024#64, pcR := 0xa024#64, vars := [34, 35], regsL := [((5 : Reg), ((.var 34) : Tm)), ((30 : Reg), ((.var 35) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], regsR := [((5 : Reg), ((.var 34) : Tm)), ((30 : Reg), ((.var 35) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], facts := [] }, k := 32, a := 33, s := 35, fixed := [34], g := ((.ld .lbu (.mvar 1) (.rop .add (.var 14) (.var 32))) : Tm), N := ((.var 13) : Tm), fuel := 16, w32 := false }], jdepth := 1 }, out := ((.var 10) : Tm), len := ((.var 12) : Tm), declL := [{ idx := 0, A0 := ((.lit 0x0#64) : Tm), k0 := ((.lit 0x0#64) : Tm), cnt := ((.var 13) : Tm), cv := 4194304, term := ((.ld .lbu (.mvar 1) (.rop .add (.var 14) (.var 4194304))) : Tm) }], declR := [{ idx := 0, A0 := ((.lit 0x0#64) : Tm), k0 := ((.lit 0x0#64) : Tm), cnt := ((.var 13) : Tm), cv := 4194304, term := ((.ld .lbu (.mvar 1) (.rop .add (.var 14) (.var 4194304))) : Tm) }], links := [((.br .beq (.var 2097152) (.var 2097153)) : Tm)] }"#;

/// The forward copy also stores its counter to the frame slot `8(sp)`, above `sp`
/// (`RelTests/Reorder/ZoneHi.lean`, `RZ`): the zone covers `[sp, sp + 16)`.
pub(crate) const REORDER_ZONEHI_SRC: &str = "\
pre a0 + a2 <=u a1
pre a1 <u 0x1000000000000000
pre a0 <u 0x1000000000000000
pre a2 <u 0x100000000
pre a1 + a2 + 8 <=u sp
pre sp <u 0x1000000000000000
reorder L 0xb004 exit 0xb024 R 0x2004 exit 0x2020
  vars c
  L t0 = c
  L free t1 t2
  R t0 = c
  R free t1 t2
  fact L c <u a2
  fact R 1 <=u c
  fact R c <=u a2
  rank L t0
  rank R a2 - t0
  count L a2
  count R a2
  cell L a0 + t0
  cell R a0 + t0 - 1
  out a0
  len a2
  zone-hi 16
";

/// A unit with a map loop inside (`RelTests/Reorder/Map.lean`, `RM`): after each cell the
/// forward copy fills `[sp, sp + 8·a3)` (`a3 ≤ 2048`) with input bytes; the buffer is in the
/// zone.
pub(crate) const REORDER_MAP_SRC: &str = "\
pre a0 + a2 <=u a1
pre a1 <u 0x1000000000000000
pre a0 <u 0x1000000000000000
pre a2 <u 0x100000000
pre a1 + a2 + 8 <=u sp
pre sp <u 0x1000000000000000
pre a1 + 2048 <=u sp
pre 1 <=u a3
pre a3 <=u 2048
reorder L 0xe004 exit 0xe040 R 0x2004 exit 0x2020
  vars c
  L t0 = c
  L free t1 t2 t3 t4 t5
  R t0 = c
  R free t1 t2
  fact L c <u a2
  fact R 1 <=u c
  fact R c <=u a2
  rank L t0
  rank R a2 - t0
  count L a2
  count R a2
  cell L a0 + t0
  cell R a0 + t0 - 1
  out a0
  len a2
  zone-hi 16384
map L 0xe020 exit 0xe038
  vars k i
  head t4 = k
  head t3 = sp + 8 * k
  head t0 = i
  head free t1 t2 t5
  exit t0 = i
  exit free t1 t2 t3 t4 t5
  fact k <u a3
  counter k
  start 0
  fixed i
  base sp
  store lbu(M1, a1 + k)
  bound a3
  fuel 16
";

/// `RB` in `RelTests/Reorder/Buffer.lean`: `REORDER_MAP_SRC` with the buffer the map fills as a
/// head invariant of L.
fn reorder_buf_src() -> String {
    REORDER_MAP_SRC.replace(
        "  zone-hi 16384\n",
        "  zone-hi 16384\n  buf L index j base sp count a3 word lbu(M1, a1 + j)\n",
    )
}

#[test]
fn reorder_buf_block() {
    let ros = parse_certificate(&reorder_buf_src(), Target::Riscv64, None, None, None, None)
        .unwrap()
        .reorders;
    println!("{}", ros[0]);
    assert!(ros[0].contains(
        "bufs := [{ base := ((.var 2) : Tm), N := ((.var 13) : Tm), cv := 8388608, \
         h := ((.ld .lbu (.mvar 1) (.rop .add (.var 11) (.var 8388608))) : Tm) }]"
    ));
}

#[test]
fn reorder_map_block() {
    let ros = parse_certificate(REORDER_MAP_SRC, Target::Riscv64, None, None, None, None)
        .unwrap()
        .reorders;
    println!("{}", ros[0]);
    assert_eq!(ros[0], REORDER_MAP_LEAN);
}

/// `RM` in `RelTests/Reorder/Map.lean`.
const REORDER_MAP_LEAN: &str = r#"{ left := { C := { pcL := 0xe004#64, pcR := 0xe004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 2) (.rop .add (.rop .add (.var 11) (.var 12)) (.lit 0x8#64)))) : Tm), ((.br .bltu (.var 2) (.lit 0x1000000000000000#64)) : Tm), ((.bnot (.br .bltu (.var 2) (.rop .add (.var 11) (.lit 0x800#64)))) : Tm), ((.bnot (.br .bltu (.var 13) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.lit 0x800#64) (.var 13))) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0xe040#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.reg 5))], zone := 0, zoneHi := 16384, fuel := 64, maps := [{ C := { pcL := 0xe020#64, pcR := 0xe020#64, vars := [32, 33], regsL := [((29 : Reg), ((.var 32) : Tm)), ((28 : Reg), ((.rop .add (.var 2) (.rop .mul (.lit 0x8#64) (.var 32))) : Tm)), ((5 : Reg), ((.var 33) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((29 : Reg), ((.var 32) : Tm)), ((28 : Reg), ((.rop .add (.var 2) (.rop .mul (.lit 0x8#64) (.var 32))) : Tm)), ((5 : Reg), ((.var 33) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 2) (.rop .add (.rop .add (.var 11) (.var 12)) (.lit 0x8#64)))) : Tm), ((.br .bltu (.var 2) (.lit 0x1000000000000000#64)) : Tm), ((.bnot (.br .bltu (.var 2) (.rop .add (.var 11) (.lit 0x800#64)))) : Tm), ((.bnot (.br .bltu (.var 13) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.lit 0x800#64) (.var 13))) : Tm), ((.br .bltu (.var 32) (.var 13)) : Tm)] }, E := { pcL := 0xe038#64, pcR := 0xe038#64, vars := [33], regsL := [((5 : Reg), ((.var 33) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 33) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [] }, k := 32, k0 := ((.lit 0x0#64) : Tm), fixed := [33], base := ((.var 2) : Tm), h := ((.ld .lbu (.mvar 1) (.rop .add (.var 11) (.var 32))) : Tm), N := ((.var 13) : Tm), fuel := 16 }], jdepth := 1 }, right := { C := { pcL := 0x2004#64, pcR := 0x2004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 2) (.rop .add (.rop .add (.var 11) (.var 12)) (.lit 0x8#64)))) : Tm), ((.br .bltu (.var 2) (.lit 0x1000000000000000#64)) : Tm), ((.bnot (.br .bltu (.var 2) (.rop .add (.var 11) (.lit 0x800#64)))) : Tm), ((.bnot (.br .bltu (.var 13) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.lit 0x800#64) (.var 13))) : Tm), ((.bnot (.br .bltu (.var 32) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.var 12) (.var 32))) : Tm)] }, exit := 0x2020#64, rank := (.add (.reg 12) (.mul (.lit 0xffffffffffffffff#64) (.reg 5))), N := (.reg 12), cells := [(.add (.add (.reg 10) (.reg 5)) (.mul (.lit 0xffffffffffffffff#64) (.lit 0x1#64)))], zone := 0, zoneHi := 16384, fuel := 64 }, out := ((.var 10) : Tm), len := ((.var 12) : Tm) }"#;

#[test]
fn reorder_zonehi_block() {
    let ros = parse_certificate(REORDER_ZONEHI_SRC, Target::Riscv64, None, None, None, None)
        .unwrap()
        .reorders;
    println!("{}", ros[0]);
    assert_eq!(ros[0], REORDER_ZONEHI_LEAN);
}

/// `RZ` in `RelTests/Reorder/ZoneHi.lean`.
const REORDER_ZONEHI_LEAN: &str = r#"{ left := { C := { pcL := 0xb004#64, pcR := 0xb004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 2) (.rop .add (.rop .add (.var 11) (.var 12)) (.lit 0x8#64)))) : Tm), ((.br .bltu (.var 2) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0xb024#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.reg 5))], zone := 0, zoneHi := 16, fuel := 64 }, right := { C := { pcL := 0x2004#64, pcR := 0x2004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 2) (.rop .add (.rop .add (.var 11) (.var 12)) (.lit 0x8#64)))) : Tm), ((.br .bltu (.var 2) (.lit 0x1000000000000000#64)) : Tm), ((.bnot (.br .bltu (.var 32) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.var 12) (.var 32))) : Tm)] }, exit := 0x2020#64, rank := (.add (.reg 12) (.mul (.lit 0xffffffffffffffff#64) (.reg 5))), N := (.reg 12), cells := [(.add (.add (.reg 10) (.reg 5)) (.mul (.lit 0xffffffffffffffff#64) (.lit 0x1#64)))], zone := 0, zoneHi := 16, fuel := 64 }, out := ((.var 10) : Tm), len := ((.var 12) : Tm) }"#;

/// `RJ` in `RelTests/Reorder/Jump.lean`.
const REORDER_JUMP_LEAN: &str = r#"{ left := { C := { pcL := 0x8004#64, pcR := 0x8004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.lit 0x0#64) (.var 13)) : Tm), ((.br .bltu (.var 13) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0x803c#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.reg 5))], zone := 0, fuel := 64, jumps := [{ C := { pcL := 0x800c#64, pcR := 0x800c#64, vars := [32, 33, 34], regsL := [((29 : Reg), ((.var 32) : Tm)), ((30 : Reg), ((.var 33) : Tm)), ((5 : Reg), ((.var 34) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], regsR := [((29 : Reg), ((.var 32) : Tm)), ((30 : Reg), ((.var 33) : Tm)), ((5 : Reg), ((.var 34) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.lit 0x0#64) (.var 13)) : Tm), ((.br .bltu (.var 13) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.var 32) (.var 13)) : Tm)] }, E := { pcL := 0x8020#64, pcR := 0x8020#64, vars := [34, 35], regsL := [((5 : Reg), ((.var 34) : Tm)), ((30 : Reg), ((.var 35) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], regsR := [((5 : Reg), ((.var 34) : Tm)), ((30 : Reg), ((.var 35) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm))], facts := [] }, k := 32, a := 33, s := 35, fixed := [34], g := ((.ld .lbu (.mvar 1) (.rop .add (.var 11) (.var 32))) : Tm), N := ((.var 13) : Tm), fuel := 16, w32 := false }], jdepth := 1 }, right := { C := { pcL := 0x2004#64, pcR := 0x2004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.lit 0x0#64) (.var 13)) : Tm), ((.br .bltu (.var 13) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 32) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.var 12) (.var 32))) : Tm)] }, exit := 0x2020#64, rank := (.add (.reg 12) (.mul (.lit 0xffffffffffffffff#64) (.reg 5))), N := (.reg 12), cells := [(.add (.add (.reg 10) (.reg 5)) (.mul (.lit 0xffffffffffffffff#64) (.lit 0x1#64)))], zone := 0, fuel := 64 }, out := ((.var 10) : Tm), len := ((.var 12) : Tm) }"#;

/// `SC` in `RelTests/Summary/SumRule.lean`.
const SUM_LEAN: &str = r#"{ C := { pcL := 0x1008#64, pcR := 0x1008#64, vars := [32, 33], regsL := [((5 : Reg), ((.var 32) : Tm)), ((13 : Reg), ((.var 33) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((13 : Reg), ((.var 33) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.br .bltu (.var 32) (.var 12)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm)] }, E := { pcL := 0x101c#64, pcR := 0x101c#64, vars := [34], regsL := [((13 : Reg), ((.var 34) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((13 : Reg), ((.var 34) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [] }, k := 32, a := 33, s := 34, fixed := [], g := ((.ld .lbu (.mvar 1) (.rop .add (.var 11) (.var 32))) : Tm), N := ((.var 12) : Tm), fuel := 16, w32 := false }"#;

/// `RC2` in `RelTests/Reorder/Basic.lean`.
const REORDER2_LEAN: &str = r#"{ left := { C := { pcL := 0x5008#64, pcR := 0x5008#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], slotsL := [(((.rop .sub (.var 2) (.lit 0x8#64)) : Tm), 8, ((.var 10) : Tm))], slotsR := [(((.rop .sub (.var 2) (.lit 0x8#64)) : Tm), 8, ((.var 10) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.rop .sub (.var 2) (.lit 0x8#64)) (.rop .add (.var 10) (.var 12)))) : Tm), ((.bnot (.br .bltu (.rop .sub (.var 2) (.lit 0x8#64)) (.rop .add (.rop .add (.var 11) (.var 12)) (.lit 0x8#64)))) : Tm), ((.bnot (.br .bltu (.var 2) (.lit 0x8#64))) : Tm), ((.br .bltu (.var 2) (.lit 0x4000000000000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0x5028#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.slot 2 0xfffffffffffffff8#64) (.reg 5))], zone := 8, fuel := 64 }, right := { C := { pcL := 0x2004#64, pcR := 0x2004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.rop .sub (.var 2) (.lit 0x8#64)) (.rop .add (.var 10) (.var 12)))) : Tm), ((.bnot (.br .bltu (.rop .sub (.var 2) (.lit 0x8#64)) (.rop .add (.rop .add (.var 11) (.var 12)) (.lit 0x8#64)))) : Tm), ((.bnot (.br .bltu (.var 2) (.lit 0x8#64))) : Tm), ((.br .bltu (.var 2) (.lit 0x4000000000000000#64)) : Tm), ((.bnot (.br .bltu (.var 32) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.var 12) (.var 32))) : Tm)] }, exit := 0x2020#64, rank := (.add (.reg 12) (.mul (.lit 0xffffffffffffffff#64) (.cvar 32))), N := (.reg 12), cells := [(.add (.add (.reg 10) (.reg 5)) (.mul (.lit 0xffffffffffffffff#64) (.lit 0x1#64)))], zone := 8, fuel := 64 }, out := ((.var 10) : Tm), len := ((.var 12) : Tm) }"#;

/// `RC` in `RelTests/Reorder/Basic.lean`.
const REORDER_GEN_LEAN: &str = r#"{ R := { left := { C := { pcL := 0x1004#64, pcR := 0x1004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0x1020#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.reg 5))], zone := 0, fuel := 64, exitC := some { pcL := 0x1020#64, pcR := 0x1020#64, vars := [], regsL := [((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm))], regsR := [((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm))], facts := [] } }, right := { C := { pcL := 0x2004#64, pcR := 0x2004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 32) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.var 12) (.var 32))) : Tm)] }, exit := 0x2020#64, rank := (.add (.reg 12) (.mul (.lit 0xffffffffffffffff#64) (.reg 5))), N := (.reg 12), cells := [(.add (.add (.reg 10) (.reg 5)) (.mul (.lit 0xffffffffffffffff#64) (.lit 0x1#64)))], zone := 0, fuel := 64, exitC := some { pcL := 0x2020#64, pcR := 0x2020#64, vars := [], regsL := [((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm))], regsR := [((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm))], facts := [] } }, out := ((.var 10) : Tm), len := ((.var 12) : Tm) }, bind := [((10 : Nat), ((.var 10) : Tm))] }"#;
const REORDER_LEAN: &str = r#"{ left := { C := { pcL := 0x1004#64, pcR := 0x1004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0x1020#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.reg 5))], zone := 0, fuel := 64 }, right := { C := { pcL := 0x2004#64, pcR := 0x2004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 32) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.var 12) (.var 32))) : Tm)] }, exit := 0x2020#64, rank := (.add (.reg 12) (.mul (.lit 0xffffffffffffffff#64) (.reg 5))), N := (.reg 12), cells := [(.add (.add (.reg 10) (.reg 5)) (.mul (.lit 0xffffffffffffffff#64) (.lit 0x1#64)))], zone := 0, fuel := 64 }, out := ((.var 10) : Tm), len := ((.var 12) : Tm) }"#;
