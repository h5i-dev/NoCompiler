# ARM_EQUIV_LOG: AArch64 の functional equivalence (設計 9) の作業記録

ブリーフ: `.kiro/equiv-brief.md`。背景: `.kiro/arm-support-brief.md`、`ARM_LOG.md` (設計 9, 10, 11)、
`.kiro/arm-audit-vs-riscv.md` (C-17, C-18)、`.kiro/arm-audit-addendum.md` (1)。
作業場所: `/home/ec2-user/work/equiv-wt` (ブランチ `a64-equiv`、`support-arm` の 31967c2 から分岐)。push しない。
このファイルと `.kiro/` だけで再開できるように書く。

## 0. 再開の手順

- Lean の実行は必ずメモリ上限つき: `/tmp/lt/lean10.sh` (無ければ下の内容で作る)。
  ```
  #!/bin/bash
  cd /home/ec2-user/work/equiv-wt/lean
  exec systemd-run --user --scope -q -p MemoryMax=10G -p MemorySwapMax=0 /usr/bin/time -f "PEAK %M KB  %e s" "$@"
  ```
  例: `/tmp/lt/lean10.sh lake env lean NoCompiler/A64/Rel/SoundStep.lean`、
  `/tmp/lt/lean10.sh lake build NoCompiler.A64.Rel.SoundStep`。
- cargo: `export CARGO_TARGET_DIR=/tmp/nocompiler-build/target-equiv CARGO_BUILD_JOBS=4`。
- 新規モジュールはまだ `NoCompiler.lean` (root) に入れていない。明示的にビルドする:
  `lake build NoCompiler.Core.Equiv NoCompiler.A64.Rel.Spec NoCompiler.Rel.Gen.Sound NoCompiler.A64.Rel.SoundStep`。

## 1. 設計 (決めたことと理由)

1. **ISA 非依存の仕様 `Core/Equiv.lean`**: `Core.Run step inD`、`Core.PartialEquiv stepL inL stepR inR enterL enterR pre obs`、
   `Core.equiv_of_exec` (Exec 2 つ + PartialEquiv → 全等価)。`Core/Reach.lean` と同じく状態型とステップ関係だけで書く。
   RISC-V の `Rel/Spec.lean` は既存証明 (Rel 10k 行) が依存しているので変えない。
2. **AArch64 の主張 `A64/Rel/Spec.lean`**: `Run c D := Core.Run (A64.Step c Perm.top) (A64.InD D)`。
   `Obs.Eq`: pc、status、`outs ++ preservedRegs` (x19–x29, sp)、スタックゾーン以外のメモリ (`A64.mem`)。
   RISC-V の `Obs` は callee-saved を比べず `Meets` 任せだったが、AArch64 では観測に入れた (ブリーフ (a) の指定。
   検査器の側では `keep` として返り値と同じ比較をするだけなので安い)。trace は AArch64 の Step では変わらない
   (SVC はプロファイル外) ので比べない。v レジスタも同様 (プロファイルに v を書く命令が無い)。
3. **検査器の ISA 分離 `Rel/Gen/`**: RISC-V の `Rel/Check.lean` の `explore`/`checkSeg`/`checkWith` を、1 命令の記号実行を
   引数 (`Gen.Isa.sym : Code → (LdOp → Tm → Tm → Tm) → Word → Side → Res`) にした版を新規に書いた。項 (`Tm`)、正規化、
   `eqUnder`、`simpP`、`resolveP`、`DecSound` の判定手続き、証明書 (`Cut`, `Cert`) は Rel/ のものをそのまま共有する。
   既存の RISC-V 用 `Rel/Check.lean` は変更しない (理由: RISC-V の kernel 証明・RelTests・Rust の証明書生成が
   その定義の形に依存している。RISC-V を Gen に載せ替えるのは等価性 AArch64 が通った後、別段で)。
   健全性 `Rel/Gen/Sound.lean` は機械を抽象化 (`Gen.Mach`: 状態、ステップ、pc、live、reg 0..31、`nB` 個の真偽スロット、
   メモリ) し、記号実行の健全性 (`Gen.Sym`) を仮定に `checkWith_sound` を示す。証明は Rel/Sound.lean の写し
   (unary facts `uniL/uniR` は扱わない: AArch64 の型付き層から点ごとの事実を出す部分は後段)。
   レジスタ番号は 0..31 でゼロレジスタなし (AArch64 は 31 = sp)。
4. **フラグ (NZCV)**: 記号状態のスロット 32..38 に条件項として持つ: N, Z, C, V と派生 LT (N≠V), HI (C∧¬Z), GT (¬Z∧N=V)。
   `cmp a, b` は LT を `a <ₛ b` のような RISC-V の分岐と同じ比較項にするので、`b.lt` は `blt` と同じ正規形になり、
   RISC-V 用の Presburger 判定 (`decArithWith`) がそのまま効く。スロットが語の項 (unk = `lit 0`) なら未知フラグで、
   それを読む命令は `stuck` (検査器は拒否)。`Rep` は「スロットが条件項なら機械のフラグと一致」だけを要求する。
5. **1 命令の記号実行 `A64/Rel/Exec.lean`**: 命令クラス単位 (overfit しない): add/sub (imm, shift, ext、S 付き)、
   論理 (imm, shift、ands/bics)、movz/movn/movk、bitfield (ubfm/sbfm/bfm の一般式。sbfm は asr と sxtb/h/w だけ)、
   csel 系、ccmp/ccmn、dataProc2/3、ldr/str (全アドレッシング)、ldp/stp、b/b.cond/cbz/tbz、ret/br
   (戻り先 x30 へのジャンプは return、定数は jump、それ以外は stuck)、nop、adr/adrp。32 ビット結果は `zx32T`
   (下位語のゼロ拡張、オペランドの 32 ビット拡張を剥がす)。

## 2. 進捗

- 2026-12-02: `Core/Equiv.lean`、`A64/Rel/Spec.lean`、`Rel/Gen/{Check,Sound}.lean` (健全性まで、sorry なし)、
  `A64/Rel/Exec.lean` (記号実行)、`A64/Rel/Lemmas.lean` (メモリの view と readLE/writeLE の対応、AddWithCarry のフラグ)。
- 2026-12-02: **Lean 側の健全性完了**。`A64/Rel/{SoundStep,SoundOps,SoundData,SoundMem,SoundInstr,Main}.lean`:
  命令クラスごとの補題 (add/sub/logic の結果とフラグ、cmn の定数、ccmp、movz/movn/movk、bitfield (sxtb/h/w 含む)、
  csel 系、dp2/dp3、adr、ldr/str/ldp/stp (全アドレッシングと書き戻し)、b/b.cond/cbz/tbz、ret/br)、
  `sym_sound : Gen.Sym mach isa`、`check_sound`、`checkV_sound`、`equiv_of_meets` (A64.Meets 2 つから全等価)。
  公理は propext, Classical.choice, Quot.sound のみ (`#print axioms`)。root (`NoCompiler.lean`) に import を 3 行追加
  (相手も触るファイルだが追記のみ)。
- 2026-12-02: `A64/Rel/Infer.lean`: Rel/Infer.lean の推論 (ループ頭のカット、記号サンプル、mod 2^64 のアフィン解、Houdini、
  反駁表) を Gen 版の検査器で動かす AArch64 版。ISA の違いは分岐先 (b, b.cond, cbz, tbz)、レジスタの範囲 (0..31、ゼロレジスタなし)、
  引数でないレジスタ (x30, sp)、定数とみなす値は語の項だけ (未知フラグを除く)。
- 2026-12-02: `RelTests/A64Basic.lean`: ポインタ+減算カウンタのループと、索引+cmp のループの対を、推論した証明書で
  `decide +kernel` (0.8 s, 0.6 GB)。誤り変種 (索引の歩幅 2) は同じ証明書で拒否。

## 3. メモリ・時間の記録

| 対象 | ピーク | 時間 | メモ |
| --- | --- | --- | --- |
| `A64/Rel/SoundStep.lean` の `rep_addFlags` 初版 | 13.9 GB 以上 (OOM で kill) | - | 1 定理の中で `cases` 3 段 × `simp_all <;> omega` を 7 スロット分。分割して書き直す (下記) |
| `A64/Rel/SoundStep.lean` (addFlags 抜き) | 0.58 GB | 1.4 s | |

教訓: 真偽の場合分け (`cases h : decide … <;> simp_all <;> omega`) を大きな文脈 (Rep や多数の仮定) の中でやらない。
数の命題だけを取り出した小さな補題にしてから使う。

## 4. 次の作業 (常に最新)

1. (済) rep_addFlags、命令クラスごとの健全性、sym_sound、check_sound、equiv_of_meets、Lean テスト 1 本。
5. Rust (`nocompiler-rel`): ELF の `e_machine` 判別、AArch64 の記号実行/エミュレータ、推論、Lean 書き出し。
6. テスト (`crates/nocompiler-rel/tests/` の AArch64 版、clang -O0/-O2 の対を複数関数)、fiat/TFLM 相当の試行。
