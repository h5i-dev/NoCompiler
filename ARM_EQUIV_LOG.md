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

- 2026-12-02: **Rust 側 (`nocompiler equiv prove`) の AArch64 対応**。`crates/nocompiler-rel/src/a64.rs`:
  リンク済み ELF の `e_machine` (183) で振り分け (両側が同じ ISA でなければエラー)。Stage 1 (`lake lean`, compiled) で
  証明書を作る (`--cert` の text/Lean、または `A64.Rel.infer`)、Stage 2 で定理 (`--kernel`: 反駁表を定理ごとに分けて
  `decide +kernel`、既定: `native_decide`)。証明書テキストのレジスタ名は AArch64 では x0..x30, sp (`relcert::set_a64`)。
  `--pre` は Lean 項か証明書の式記法 (`x0 + 8*x1 <=u sp - 64 || sp <=u x0`)。`--zone` が無ければ両側のフレーム
  (`sub sp, sp, #N` と sp への pre-index stp/str の合計) の大きい方。
  型付きの対 (両側に `#:` シグネチャ): 型検査器の export (A64 `Fn` レコード) を取り込み、シグネチャから入口の事実
  (`A64.Rel.sigBounds`) を足し、`chkL/chkR : fnL.check codeL = true`、`pre_ok : sigPreOk2 …`、
  `total_equiv` (`A64.Rel.equiv_of_sig` + `A64.Fn.check_sound`) を証明する。
  prove.rs の変更 (RISC-V にも効くもの): 組み立てに `cflags_for(text)` を使う (以前は RISC-V の CFLAGS 固定)、`.size` の無い
  最後の関数の大きさを .text の終わりまでにする (以前は 0)、AArch64 の export は元のソースから (`__rl_` ラベルが A64 の
  パーサでは新しい関数になるため)。RISC-V の回帰: `cargo test -p nocompiler-rel`、relcert.sh (7 ok)、
  `prove sum.s sum_endptr.s` と `alias_l ~ alias_r` は従来どおり total。
- 2026-12-02: 正規形の追加 (A64 側の記号実行だけ): `cset`/`csinc wzr, wzr` は条件の語 `b2w`、`zx32T (b2w c) = b2w c`、
  `tbnz (b2w c), #0` は `c` (-O0 の `subs; cset ge; tbnz` が `blt` と同じ条件になる)。選択 (`csel`) の値を持つカット変数を
  許す (`Gen.isWT`: 語か、語どうしの `ite`。maxv の `csel` で必要だった)。推論の候補事実に符号付き比較を追加。
  探索の経路数に上限 (`Gen.pathCap` = 4096、超えたら拒否。それまでカットの合わない候補で指数時間かかっていた)。
- 2026-12-02: **テスト `crates/nocompiler-rel/tests/a64.sh`** (`examples/rel/a64/`): 32 件中 30 件が期待どおり
  (3 分 47 秒、各 1〜10 秒)。内訳: 手書きの対 1、型付き (total) 1 + 誤り 1、clang -O1 対 -Os 12 関数、
  -O1 対 -O3 -mcpu=neoverse-n1 と -O2 -mcpu=cortex-a53 の直線関数 8、-O0 対 -O2 (sum は前提つき、直線 4)、
  異なる関数の拒否 2。失敗 2 件 (-O0 の fill, copy) は 90 秒で時間切れ (下記 4 の項目)。

- 2026-12-03: umulh/smulh の被演算子を整列 (fiat の mul で O0〜O1 が通るように)。
- 2026-12-03: **反駁表の縮小 (補足 1 の前半、途中)**。表を記録するときに証明書を刈る (`pruneCerts`: 各項目の
  反駁に使われない事実を落とす)。-O0 sum の kernel 証明が 14.5 GB 超 (OOM) → 6.3 GB / 100 s で通る。
  `subsumeRefs` (他の項目に包含される項目を落とし、リテラルを出現の少ない順に並べる)。`resolveP`: 定数距離で外れる
  ストアを越えて読む (-O0 fill の native が `--outs ''` で accept、推論 42 s + 15 s)。`disjP` はまずリテラルごとの
  `provesCases`、だめなら選言 1 回。-O0 fill の kernel はまだ通らない (表 258 項目、Stage 2 が 12 GB で停止)。
- 2026-12-03: **レビュー (`.kiro/review-a64-trusted-base.md`) の等価性部分の修正**。
  - M1: `equiv_of_sig` は観測 (outs, zone) を検査されない証明書 (`obsOf X`) から取っていた。`--outs ''` の証明書なら
    x0 = 1 と x0 = 2 を返す型付き関数が「等価」になる。`A64.Rel.outsOk σL σR X` (両シグネチャの出力レジスタが
    `X.outs` に入っている、`X.zone ≤ max σL.stack σR.stack`) を `equiv_of_sig` の仮定に追加。ドライバは型付きの対で
    outs を「`--outs` ∪ 両シグネチャの outRegs」にし、zone をシグネチャの stack の大きい方にし、Stage 2 で
    `outs_ok` を証明する。反例をテストに: `examples/rel/a64/const{1,2}.s` (x0 = 1 / 2、`--outs ''`) は reject、
    const1 同士は accept (a64.sh)。Lean 側の検査: `RelTests/A64Basic.lean` の `outs_none_rejected`
    (outs = [] なら outsOk = false)、`zone_too_big`、`outs_x0_ok`。
    void 関数の出力除外が穴を広げないか: 型付きの対では outs は outRegs との和集合なので、`--outs ''` で消えるのは
    どちらのシグネチャも約束しないレジスタだけ (void 関数の x0 は呼び出し側から見て不定であり比べる必要がない)。
    型なしの対は従来どおり `--outs` がそのまま定理の観測になる (定理の文面に出るので隠れた穴ではない)。
    なお、型検査に失敗した側があると黙って型なしの対として扱われ (`"typed": false`)、定理は partial になる。
  - M2: `sigWeaker σL σR` (右の入力レジスタが左のものに含まれる、同じ capability、右の stack ≤ 左、右の pre が左の pre から出る) と
    `sigWeaker_sound`、`mapped_weaker`、`equiv_of_sig_left` (左のシグネチャの入口条件だけで全等価) を移植。
    ドライバは sigWeaker が成り立つとき `total_equiv_left` も証明し、JSON は `"proof": "total-left"`。
  - m6: 既定 (native) モードの Stage 2 は `native_decide` を使い、公理に `…._native.native_decide.ax_…` が入る
    (この Lean では `Lean.ofReduceBool` ではなく使用ごとの補助公理。コンパイラを信頼)
    ことを relational.md の AArch64 節に明記。JSON に `"axioms"` (重複除去) を追加。`--kernel` は標準の 3 公理だけ。
  - m7: `Obs.Eq` の status の連言は終了した実行どうしでは自明 (どちらも return で `.running`)。RISC-V の文面との
    対称のために残すと Spec.lean のコメントと docs に記載。
  - 確認: a64.sh native 32/32、`--kernel` 31/31 (-O0 sum は kernel では外している)、`lake build` (468 ジョブ, 1.9 GB)、
    `cargo test -p nocompiler-rel -p nocompiler-typed`。新しい定理の公理は propext, Classical.choice, Quot.sound のみ。

- 2026-12-03: **-O0 fill/copy の kernel 証明 (補足 1 の前半)**。原因の切り分け: fill の Stage 2 は表の検査
  (`tab_k`、50 項目で 0.94 GB / 3 s) ではなく `rel_ok` (`decide +kernel` of `checkV`) が 12 GB を超えていた。
  native で数えると、`checkV` は反駁の照会 3205 回 (うち表で反駁 1757、反駁できない 1448)、表 258 項目の走査が
  延べ 515,102 項目。反駁できない照会は全項目と比べるので、照会 1 回の走査が kernel で約 0.5 s / 0.17 GB。
  照会の多くは、カットでのメモリ比較 (`memEq`) がスロット 4 つと buffer のストアをバイト単位で比べ、各バイトの
  読み出しが他方のストアを越えるたびに `disjP` (幅 1 対 8) の場合分けをしていたもの (表の 7 リテラル項目も
  バイトのオフセットごと)。
  - 記録側 (Lean の検査は不変): `orderByUse` (Rel/Infer.lean、RISC-V と A64 の `withTable` の両方) で、検査が
    実際に最初に当てる項目だけを残し、使用回数の多い順に並べる (成功する照会の走査が短くなる)。fill: 258 → 256
    項目、これだけでは 12 GB を超えたまま。
  - 検査側 (A64 の一般検査器 `Rel/Gen` のみ。RISC-V の `Rel/Check.lean` は不変): `memEq` が各ストアの足跡を
    まず 2/4/8 バイトの 1 回のロードとして比べる (`wordEq`。等しい語は等しいバイトを持つ: `readLE_eq_byte`、
    `ld_width_W`、`wordEq_byte`、`memEq_sound` を更新、標準公理のみ)。失敗したときだけバイト単位。
    語のロードは buffer のストアを 1 回の disjP で越える。fill: 表 39 項目、kernel 2.3 GB / 40 s。
  - -O0 fill/copy を a64.sh に戻した (fill は SEP1、copy は 2 つの buffer について同じ前提 SEP2、どちらも `--outs ''`)。
    a64.sh: native 34/34、`--kernel` 34/34 (-O0 sum も kernel で入れた)。RISC-V の回帰: cargo test、relcert.sh
    (13 ok)、`sum.s ~ sum_spill.s` と `sum.s ~ sum_endptr.s` の `--kernel` は total。
  - AArch64 の型検査器の記録: `certgen::generate_a64` (`--certs`) は RISC-V と同じ log モード (`decideQ .log`、
    `CheckBase.lean`) を使うので、表の項目は既に `(goal, n, keep, certs)` で `minimizeHyps` の keep を持つ
    (パーサも共通、`certgen.rs`)。移植は不要。ARM_LOG.md の残りの候補 (点の型が前の点の事実を全部持つ: O(N²)) は
    型検査側の記録の生成なので「型検査側への依頼」に書いた。

- 2026-12-03: **fiat/TFLM の AArch64 試行 (補足 1 の後半)**。
  - 命令クラスの追加 (`A64/Rel/SoundCarry.lean`、どれも健全性補題つき、標準公理のみ):
    `adc`/`sbc`/`adcs`/`sbcs` (`addSubCarry`: `a + b + C`、`a + ~b + C`。フラグ設定形は N, Z と carry out
    (`awc64_c`/`awc32_c`: carry in があれば和が `a` 以下、なければ `a` 未満のとき桁あふれ)、V と符号付き比較は未知)、
    `extr` 64 ビット (`(m >> k) | (n << (64 − k))`、同じレジスタなら `ror`。32 ビットは未対応のまま)。
    `clz`/`rev` 等 (`dataProc1`) はコーパスに出なかったので入れていない。
  - 既存の不具合: 条件の条件 (`ccmp` の後のフラグ、`adds` の後の HI、`subs` の V) は `nfIte` の項で、スロットは
    `isB` の項しか持てない (`Rel.Gen.Rep`) ため、読むと未知 (stuck) だった。`asB` (条件の `ite` を 0/1 語の比較
    `b2w t == 1` にする) で包む (`B_asB`)。requant (`cmp; ccmp; csel eq`) がこれで通る。
  - 推論の高速化 (信頼の外): 分岐のない対の推論の検査を記憶つき (`checkI`、`refutesSMT` のメモ) にし、
    表を作るときの `recordRefutation`/`shrinkRef` も記憶つきにした。fiat の 1 対で推論 65 s → 15 s
    (照会 5688 回のうち異なるもの 1967)。Stage 2 (native) はそのまま (約 50 s)。
  - コーパス: `examples/rel/a64/{fiat,tflm}` (`examples/rel/a64/gen.sh FIAT_DIR` で再生成。clang 15、
    `-mgeneral-regs-only` (SIMD を避ける)、-O1/-O3/-Os のうち -O2 と同じコードは捨てる)。テスト:
    `tests/a64-fiat.sh` (21 件、約 20 分、native のみ) と `tests/a64-tflm.sh` (12 件、native と `--kernel`)。

- 2026-12-04: **support-arm (50a2852) を merge**。M4 で `VerifiedImg` が `Protected c P` (書ける場所がコードに
  重ならない) を仮定に取るようになったので、`equiv_of_meets`/`equiv_of_sig` も両側の `Protected` を取る。
  `equiv_of_sig_left` は左の権限についての `Protected cR` から右の権限のものを導く (`protected_weaker`)。
  lake build、cargo test、relcert.sh 57、a64.sh 34/34 (両モード)、tflm 12/12 (両モード)、fiat 21/21。
- 2026-12-04: **呼び出し (image 内)**。`bl`/`blr` (定数の飛び先) は x30 に戻り番地を書いて飛ぶ (`cov_bl`/`cov_blr`)。
  呼び出し先のコードは関数の一部として記号実行する: ドライバがソースの定義する呼び出し先 (推移的) の領域を
  Dom に、そのフレームを zone に足す (リンクの stub は足さないので image 外の呼び出しは拒否のまま)。
  `examples/rel/a64/calls_O0.s` (-O0 が `bl` で呼ぶ) ~ `calls_O2.s` (inline) を native/kernel で証明。
  呼び出し先の `Meets`/`MeetsF` を仮定にする (image 外、同じ呼び出し先を同じ引数で呼ぶ) 形はまだ: 二つの呼び出しの
  結果が等しいことは呼び出し先の仕様からは出ない (決定性か、呼び出し先についての関係的な仮定が要る)。
  fiat の -O0 (carry_mul を `bl`) は呼び出しを越えて両側が return まで進むが、一般検査器では推論に 23 分かかり、
  `strb`/`ldrb` で保存した carry のマスクなどで差が残る → DAG 検査器で扱う (次項)。
- 2026-12-04: **マスクの正規形 (Rel/Norm.lean、RISC-V と共有)**: 定数マスクの合成 (両向き)、`m & addw(u,0)`、
  `m & ((k & u) >> n)`、奇数マスクと `b2w`、`~y = −1 − y`、`c << b = c·(1 << b)`、32 ビット演算の被演算子と
  シフト量の下位 32 ビット化、`sllw` 定数を乗算に、`and` の下位 32 ビット (2 段)。健全性は NormSound の
  `maskT_eval`、`and_srl_mask`、`low_mask_sext`、`low32F_eval`、`sll_strip_eval` 等。rdpot -O0 と fix16_mul -O0 が
  accept (a64-tflm.sh に追加)。requant -O0 は呼び出しを越えるが、右側の `ite(b2w(a == MIN && b == MIN) …)` を
  左の経路条件で解けず reject のまま。

## 3. メモリ・時間の記録

| 対象 | ピーク | 時間 | メモ |
| --- | --- | --- | --- |
| `A64/Rel/SoundStep.lean` の `rep_addFlags` 初版 | 13.9 GB 以上 (OOM で kill) | - | 1 定理の中で `cases` 3 段 × `simp_all <;> omega` を 7 スロット分。分割して書き直す (下記) |
| `A64/Rel/SoundStep.lean` (addFlags 抜き) | 0.58 GB | 1.4 s | |
| `A64/Rel/SoundStep.lean` (分割後の rep_addFlags 込み) | 0.60 GB | 1.2 s | 純粋な補題 (cmn_lt/hi/gt と 32 ビット版) に分けた |
| `A64/Rel/{SoundOps,SoundData,SoundMem,SoundInstr,Main}.lean` | 各 0.55〜0.75 GB | 各 0.3〜2.6 s | `cov_all` (命令 100 以上の `cases`) も 0.6 GB |
| `lake build` (全体、449 ジョブ、増分) | 1.9 GB | 21 s | |
| `RelTests/A64Basic.lean` (`decide +kernel`) | 0.6 GB | 0.8 s | |
| 型付き sum ~ sum_idx、`--kernel` (total) | | 3.5 s (kernel) | |
| a64.sh 全体 (native, 30 件) | 各 1 GB 未満 | 47 s | |
| a64.sh `--kernel` (29 件) | | 各 1〜3 s | -O0 sum を除く |
| -O0 sum ~ -O2 sum、`--kernel` の Stage 2 | **10 GB で停止 (上限なしで 14.5 GB、OOM)** | 55 s で 14.5 GB | `decide +kernel` of `checkV`。native は 11 s。原因未調査 (4 の項目) |
| -O0 sum ~ -O2 sum、`--kernel`、`pruneCerts` 後 | 6.3 GB | 100 s | accept |
| -O0 fill ~ -O2 fill、`--kernel` (`--outs ''`)、表 71 項目 | (未計測) | 約 1075 s | accept partial |
| -O0 fill、disjP 順序変更後 (表 258 項目) | 12 GB で停止 (Stage 2 `rel_ok`) | 270 s で failed | 表の 50 項目の塊 1 つは 0.94 GB / 3 s |
| -O0 copy ~ -O2 copy、`--kernel` | - | 1800 s で時間切れ | |
| 型付き sum ~ sum_idx、`--kernel` (total-left, outs_ok 込み) | | 3.7 s | |

### -O0 の kernel 証明: 前後の比較 (Stage 2 を `/tmp/lt/lean12.sh` で単独実行したピークと時間)

| 対 (`--kernel`) | 初版 | `pruneCerts` (表の証明書を刈る) | + `subsumeRefs`/disjP 順序 | + `orderByUse` | + `wordEq` (現在) |
| --- | --- | --- | --- | --- | --- |
| -O0 sum ~ -O2 sum | 14.5 GB 超 (OOM) | 6.3 GB / 100 s | - | - | **1.3 GB / 21 s** (表 28 項目、推論 7.5 s) |
| -O0 fill ~ -O2 fill | - | 表 71 項目、約 1075 s で accept (メモリ未計測) | 表 258 項目、12 GB 超で停止 (270 s) | 表 256 項目、12 GB 超で停止 (288 s) | **2.3 GB / 40 s** (表 39 項目、推論 25 s) |
| -O0 copy ~ -O2 copy | 1800 s で時間切れ | - | - | - | **4.0 GB / 63 s** (表 53 項目、推論 72 s) |

native では fill の推論が 95 s → 16 s、copy は 49 s + 9 s。

### fiat/TFLM の AArch64 試行: 対ごとの結果 (native、`nocompiler equiv prove`、一般検査器)

RISC-V の試行 (docs/typed/relational.md の fiat 表) は手で書き換えた変種を DAG 検査器 (Rust + SMT、`--lemmas`) と
`--bv` で比べた。AArch64 には DAG 検査器も `--bv` も無いので、同じ C を clang の別の水準・CPU で出したものを一般検査器
(記号実行と項の正規形、Presburger) で比べた。-O1/-O3/-Os が -O2 と同じコードになる組は表から外した (sh13 の -O3 と
fix16 の -Os だけが違う)。

| 対 | 違い | 結果 | 時間 (推論 + 証明) | 理由 |
| --- | --- | --- | --- | --- |
| w25519 (Fiat carry_mul) -O2 ~ a53、~ n1、a53 ~ n1 | 命令選択・スケジュール・レジスタ割り当て (mul/umulh/adds/adc) | accept 3/3 | 69〜88 s | adc が必要だった |
| fast25519 -O2 ~ a53、~ n1 | 同上 | accept 2/2 | 75〜86 s | |
| sh13 -O2 ~ -O3、~ a53、~ n1 | 同上 (extr) | accept 3/3 | 52〜72 s | extr が必要だった |
| sh13 -O0 ~ -O2 | スタックのスロット (784 バイトのフレーム) | accept | 138 s | |
| w25519 -O0、fast25519 -O0 ~ -O2 | -O0 は `fiat_25519_carry_mul` を `bl` で呼ぶ | reject | 1 s | 呼び出しは未対応 |
| w25519 -O2 ~ fast25519 -O2 | 別の C (128 ビット加算の carry chain を分けた) | reject (等価だが示せない) | 177 s | 入力の範囲 (limb ≤ 0x1a666666666664) で桁あふれしないことが要る。RISC-V は DAG 検査器 + 範囲で equal |
| w25519 -O2 ~ sh13 -O2 | 別の C (前シフト) | reject (等価だが示せない) | 150 s | ビット単位の補題 (RISC-V は preshift13.lem の 3 補題) が要る |
| sh13 ~ bad1、sh13 ~ bad2 | 壊したもの | reject 2/2 | 62〜74 s | 正しい |
| mul.c (mul2, mulhi, madd3) -O2 ~ a53、~ n1、-O0 ~ -O2 | | accept 9/9 | 1〜27 s | mul2 -O0 は adc で通るようになった |
| mulhi ~ madd3 | 別の関数 | reject | 1 s | 正しい |
| rdpot -O2 ~ a53、~ n1、a53 ~ n1 | | accept 3/3 | 1 s | |
| rdpot -O0 ~ -O2 | | reject (等価だが示せない) | 1 s | `(1 << k) − 1` と `~(−1 << k)` の同一視 (ビット単位) |
| requant -O2 ~ a53、~ n1、a53 ~ n1 | cmp/ccmp/csel | accept 3/3 | 1 s | `asB` の修正で通る |
| requant -O0 ~ -O2 | -O0 は補助関数を `bl` で呼ぶ | reject | 1 s | 呼び出しは未対応 |
| fix16_mul -O2 ~ -Os、~ a53、-Os ~ a53 | | accept 3/3 | 1 s | |
| fix16_mul -O0 ~ -O2 | | reject (等価だが示せない) | 1 s | マスクの正規形: `0xffffffff & (0xffffffff & x)`、`1 & srli(0xffffffff & p, 15)` と `1 & srli(p, 15)` |
| rdpot/requant/fix16 ~ 壊したもの | `>=`、nudge の符号、負の丸め | reject 3/3 | 1 s | 正しい |

`--kernel`: TFLM の 12 件は kernel でも通る (各 1〜2 s)。mul25519 の対は kernel の Stage 2 が 12 GB を超える
(sh13 -O2 ~ -O2: 表 157 項目、`rel_ok` で停止)。直線コードの項が木として大きい (carry chain の共有部分が展開される)
ためと見ている。RISC-V で fiat を kernel 証明したのは DAG 検査器 (共有グラフ) で、AArch64 版は無い。

まとめ: 同じ C の別水準・別 CPU は、呼び出しのない対はすべて accept (fiat 20/20、TFLM 9/9、壊したものは 6/6 で
reject)。示せないのは、呼び出し (-O0 の非インライン)、ビット単位の同一視 (rdpot、fix16 の -O0)、入力範囲を使う
算術 (w25519 対 fast25519)、補題が要る書き換え (sh13)。

教訓 (2): Stage 2 を手で走らせるときも必ず上限つき (`/tmp/lt/lean10.sh`)。上限なしで走らせた 1 回はセッション全体の
上限 (14 GB) に達した。

教訓: 真偽の場合分け (`cases h : decide … <;> simp_all <;> omega`) を大きな文脈 (Rep や多数の仮定) の中でやらない。
数の命題だけを取り出した小さな補題にしてから使う。

## 4. 次の作業 (常に最新)

1. (済) Lean 側の健全性、推論、Rust ドライバ (型なし/型付き、native/kernel)、a64.sh、docs、`--target`、support-arm の merge、
   レビュー M1/M2/m6/m7。
2. (済) 補足 1 (1): 表の縮小 (`orderByUse`) と `wordEq`、-O0 fill/copy を suite に (kernel 4.0 GB 以下)。
3. (済) 補足 1 (2): fiat/TFLM の AArch64 版 (`tests/a64-fiat.sh`, `a64-tflm.sh`)、adc/sbc/adcs/sbcs と extr、表。
   残り: 呼び出し、ビット単位の正規形 (マスク)、AArch64 の DAG 検査器 (fiat の kernel 証明に要る)。
4. ループ展開 (4 倍展開 + 余りループ) は証明書で表せない (RISC-V 版も同じ制限)。

## 5. 型検査側への依頼

- (記録の縮小) AArch64 の `--certs` の記録で、点の型が辿り着くまでの事実を全部持つ (直線コード N ロードで O(N²)、
  ARM_LOG.md の 96 ロードの計測で kernel 11 分)。記録の生成時に、後続の検査で使われない事実を点の型から落とせば
  Lean の検査を変えずに記録が小さくなる (等価性側の `orderByUse` と同じ考え: 検査が実際に使うものだけ残す)。
- (fiat/TFLM の試行) 型検査側に足りない規則は見つからなかった。AArch64 の型検査器は adc/extr を「値が未知の書き込み」
  として扱う (`dpDest`) ので、fiat の mul25519 にシグネチャを書けば型付きの対 (全等価) にできるはず。その場合、
  w25519 対 fast25519 に要る入力範囲はシグネチャから入る (`sigBounds`)。

