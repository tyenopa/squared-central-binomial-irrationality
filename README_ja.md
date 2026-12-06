# CentralBinomialLean（日本語版 README）

中央二項係数の逆数二乗和 $\sum_{m=0}^{\infty} \binom{2m}{m}^{-2}$ の無理性に関する Lean 4 形式証明の公開リポジトリ。英語版は [`README.md`](README.md) を参照。

## 主定理

[`CentralBinomialLean_github_release_20261206/CentralBinomialLean/Main.lean`](CentralBinomialLean_github_release_20261206/CentralBinomialLean/Main.lean) における主定理の言明は次のとおりである。

```lean
theorem irrational_sum_inv_centralBinom_sq :
    Irrational (∑' m : ℕ, ((Nat.centralBinom m : ℝ) ^ 2)⁻¹) := by
```

Mathlib では `Nat.centralBinom m` が $\binom{2m}{m}$ を表し（`Nat.centralBinom_eq_two_mul_choose`）、`CentralBinomial.target_summable`（[`Remainder.lean`](CentralBinomialLean_github_release_20261206/CentralBinomialLean/Remainder.lean)）が $m \ge 0$ 上の収束性を証明しているため、Lean 上の `tsum` は通常の無限級数 $\sum_{m=0}^{\infty} \binom{2m}{m}^{-2}$ と一致する。

## 固定環境と検証結果の概要

- **Lean**: `leanprover/lean4:v4.36.0`（commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）
- **直接依存**: Mathlib のみ（commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`、`lakefile.toml` および `lake-manifest.json` で固定）
- **厳格監査（`scripts/audit.py --strict`）**: 全 `263` 宣言を監査し、`sorry` `0` 件、禁止トークン（`native_decide`, `admit`, 独自 `axiom`）`0` 件、使用公理は標準 3 公理（`propext`, `Classical.choice`, `Quot.sound`）のみ。
- **独立外部カーネル再検査**: Lean 4.36.0 付属のコマンド `leanexport` 3.1.0（NDJSON ヘッダー上の出力器名称は `lean4export`、format version `3.1.0`）でエクスポートし、`nanoda_bin` 0.4.17（[Lean v4.36.0 リリース](https://github.com/leanprover/lean4/releases/tag/v4.36.0) の macOS AArch64 ツールチェーンアーカイブ収録、上流: <https://github.com/coproduct-opensource/nanoda>）により、標準 3 公理のみ許可する設定で `47,314` 宣言をエラーなく検査済み（終了コード `0`）。

## リリースのダウンロードと検証

論文（PDF / TeX）および検証アーカイブ `CentralBinomialLean_github_release_20261206.zip` は本リポジトリの **Releases** ページからダウンロードできる。展開前にダウンロード先で ZIP の SHA-256 を検証する。

```sh
shasum -a 256 CentralBinomialLean_github_release_20261206.zip
```

期待される ZIP の SHA-256 は `76f60f9ccb57a336995952b66737442d04e27ad54fe46b7be7d2aa16cba3129c` であり、[`SHA256SUMS.txt`](SHA256SUMS.txt) にも記載している。

## 検証の再現手順

### 1. ビルドおよび厳格監査

`PATH` に Elan を通した状態で、リポジトリのルートから以下を実行する。リリース ZIP を展開して検証する場合は、`lean-toolchain` が置かれたディレクトリで端末を開き、先頭の `cd` 行を省略する。

```sh
cd CentralBinomialLean_github_release_20261206
cat lean-toolchain
lean --version
lake exe cache get
lake build
python3 -m unittest discover -s tests
python3 scripts/audit.py --strict --output-dir reports/m4-public
```

期待される結果:
- `lake build` が `Build completed successfully (5908 jobs).`（終了コード `0`）で終了する。
- `python3 scripts/audit.py --strict --output-dir reports/m4-public` が終了コード `0`、`"mode": "M4 strict"`、`"sorry_count": 0`、`263` 宣言、`"axioms_seen": ["Classical.choice", "Quot.sound", "propext"]` を出力する。

### 2. 独立外部カーネル再検査（`leanexport` + `nanoda`）

`leanexport` 3.1.0 および `nanoda_bin` 0.4.17 にパスが通った環境で、同じプロジェクトディレクトリから実行する。

```sh
mkdir -p reports/m4
lake env leanexport CentralBinomialLean.Main -- \
  irrational_sum_inv_centralBinom_sq > reports/m4/main.export.ndjson
shasum -a 256 reports/m4/main.export.ndjson
cat > reports/m4/nanoda-config.json <<'JSON'
{
  "export_file_path": "reports/m4/main.export.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "unsafe_permit_all_axioms": false,
  "nat_extension": true,
  "string_extension": true,
  "pp_declars": ["irrational_sum_inv_centralBinom_sq"],
  "pp_to_stdout": true,
  "print_success_message": true
}
JSON
NANODA_BIN="$(command -v nanoda_bin)" bash scripts/recheck_m4.sh
```

期待される出力末尾:
```text
Checked 47314 declarations with no errors
```
終了コード `0`。エクスポート参照 SHA-256: `f743c9a135191dcd90082d822a4ea868669e98a7ec0e7117667bc9bd298095a6`（`5,854,447` 行、`314,433,704` バイト。GitHub の 100 MB 制限のため `.gitignore` で除外）。

## 形式化の範囲

本形式証明では、論文 §5.3（命題 5 の後の Remark）の初等 Chebyshev 分母評価および §6（補題 6）の実積分経路による高さ評価を採用している。命題 5 の素数定理経路、$S$ の ${}_3F_2$ 超幾何級数表示、§4 の先行研究（DHK）との比較、解説的注記、および付録 A の有限数値表は形式化の対象外である。

## 同梱する検証記録の区分

- [`reports/m4-public/`](CentralBinomialLean_github_release_20261206/reports/m4-public/): 本公開用ツリー上で新たに実行した `lake build`・単体テスト・`scripts/audit.py --strict` の出力記録。
- [`reports/m4-confirmed/`](CentralBinomialLean_github_release_20261206/reports/m4-confirmed/): 確定 M4 の独立検収から収録した検証記録（`audit.json`, `axioms.log`, 各終了コード, `leanexport.log`, `nanoda-provenance.log`, `nanoda-config.json`, `nanoda.log`, `recheck_m4.log` 等）。

## AI の担当および査読状況

研究・論文執筆・Lean 形式化は AI システムが実施し、人間の参加者は全体統括と指示のみを行った。
- **GPT (OpenAI)**（最終改訂は GPT-6）: 証明構築・論文執筆・Lean 初期段階（M0/M1）実装・統合版の独立再ビルド/厳格監査/`nanoda` 外部カーネル再検査を担当。
- **Gemini 4 Neon (Google)**: 厳密計算・文献調査・独立査読/監査・Lean 後続段階（M2/M3/M4）実装と統合・公開用ツリー構築を担当。
- **Claude Opus 5.5 (Anthropic)**: プロジェクト統括・証明査読・独立再計算・独立検証記録に基づく最終形式化の確定を担当。

**人間の専門家による査読状況**: 数学的証明および Lean 形式化のいずれについても、人間の専門家による査読は行われていない。

## ライセンス

`CentralBinomialLean_github_release_20261206/` 配下のオリジナル Lean コードおよび検証スクリプトは [Apache License, Version 2.0](LICENSE) の下で公開される。付随する論文（PDF および TeX）は [Creative Commons Attribution 4.0 International](LICENSE-paper.md) の下で公開される。これらのライセンス表示は、プロジェクト管理者が許諾可能な範囲においてリリースアセットの複製物にも適用される。第三者の著作物にはそれぞれの条件が適用される。
