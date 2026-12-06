# CentralBinomialLean

Formal proof in Lean 4 of the irrationality of the sum of the squares of the reciprocals of the central binomial coefficients.

For Japanese documentation, see [`CentralBinomialLean_github_release_20261206/README_ja.md`](CentralBinomialLean_github_release_20261206/README_ja.md).

## Main theorem

The main statement in [`CentralBinomialLean_github_release_20261206/CentralBinomialLean/Main.lean`](CentralBinomialLean_github_release_20261206/CentralBinomialLean/Main.lean) is:

```lean
theorem irrational_sum_inv_centralBinom_sq :
    Irrational (∑' m : ℕ, ((Nat.centralBinom m : ℝ) ^ 2)⁻¹) := by
```

Mathlib defines `Nat.centralBinom m` as $\binom{2m}{m}$ (`Nat.centralBinom_eq_two_mul_choose`), and `CentralBinomial.target_summable` ([`Remainder.lean`](CentralBinomialLean_github_release_20261206/CentralBinomialLean/Remainder.lean)) proves convergence over $m \ge 0$, so the `tsum` agrees with the ordinary infinite series $\sum_{m=0}^{\infty} \binom{2m}{m}^{-2}$.

## Pinned environment and verification summary

- **Lean**: `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **Direct dependency**: Mathlib only (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pinned in `lakefile.toml` and `lake-manifest.json`)
- **Strict audit (`scripts/audit.py --strict`)**: `263` project declarations audited, `0` `sorry` placeholders, `0` forbidden tokens (`native_decide`, `admit`, custom `axiom`), permitted axioms only (`propext`, `Classical.choice`, `Quot.sound`)
- **Independent external-kernel recheck**: exported with `leanexport` 3.1.0 (bundled with Lean 4.36.0; the NDJSON header records exporter name `lean4export` and format version `3.1.0`) and rechecked with `nanoda_bin` 0.4.17 (from the macOS AArch64 toolchain archive of the [Lean v4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0); upstream: <https://github.com/coproduct-opensource/nanoda>) across `47,314` declarations with exit code `0` and only the three standard axioms permitted.

## Download and verify the release

Download the paper and the verification archive, `CentralBinomialLean_github_release_20261206.zip`, from the [Releases page](https://github.com/tyenopa/squared-central-binomial-irrationality/releases). In the download directory, verify the ZIP before extracting it:

```sh
shasum -a 256 CentralBinomialLean_github_release_20261206.zip
```

The expected ZIP SHA-256 is `76f60f9ccb57a336995952b66737442d04e27ad54fe46b7be7d2aa16cba3129c`, also listed in `SHA256SUMS.txt`.

## Reproduce the verification

### 1. Build and strict axiom audit

With Elan on `PATH`, start at the root of a repository checkout and run the commands below. If you extracted the release ZIP, open a terminal in the directory containing its `lean-toolchain` file and skip the first `cd` command. Run the external-kernel recheck from the same project directory.

```sh
cd CentralBinomialLean_github_release_20261206
cat lean-toolchain
lean --version
lake exe cache get
lake build
python3 -m unittest discover -s tests
python3 scripts/audit.py --strict --output-dir reports/m4-public
```

Expected results:
- `lake build` finishes with `Build completed successfully (5908 jobs).` (exit code `0`).
- `python3 scripts/audit.py --strict --output-dir reports/m4-public` finishes with exit code `0`, `"mode": "M4 strict"`, `"sorry_count": 0`, `263` audited declarations, and `"axioms_seen": ["Classical.choice", "Quot.sound", "propext"]`.

### 2. Independent external-kernel recheck (`leanexport` + `nanoda`)

With `leanexport` 3.1.0 (bundled with Lean 4.36.0) and `nanoda_bin` 0.4.17 on `PATH`:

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

Expected output tail:
```text
Checked 47314 declarations with no errors
```
Exit code `0`. Reference export digest: `f743c9a135191dcd90082d822a4ea868669e98a7ec0e7117667bc9bd298095a6` (`5,854,447` lines, `314,433,704` bytes; excluded from Git via `.gitignore` to stay within GitHub's 100 MB file limit).

## Scope of formalization

The formal proof follows the elementary Chebyshev denominator bound (the remark following Proposition 5 in the companion manuscript) and the real-integral route for the archimedean height bound (Lemma 6). The prime number theorem proof of Proposition 5, the ${}_3F_2$ hypergeometric representation of $S$, the related-work comparison in Section 4, expository remarks, and the appendix's finite numerical checks are outside the scope of the formal verification.

## Verification records

- [`reports/m4-public/`](CentralBinomialLean_github_release_20261206/reports/m4-public/): newly executed `lake build`, unit tests, and `scripts/audit.py --strict` outputs generated directly on this public release tree.
- [`reports/m4-confirmed/`](CentralBinomialLean_github_release_20261206/reports/m4-confirmed/): confirmed M4 independent verification records, including `audit.json`, `axioms.log`, exit codes, `leanexport.log`, `nanoda-provenance.log`, `nanoda-config.json`, `nanoda.log`, and `recheck_m4.log`.

## Statement on AI involvement and review status

AI systems conducted the research, wrote the companion manuscript, and carried out the Lean formalization; the human participant provided overall supervision and instructions only.
- **GPT (OpenAI)** (final revisions prepared by GPT-6): developed proofs, wrote the manuscript, implemented the initial Lean development (M0/M1), and performed the independent rebuild, strict audit, and `nanoda` external-kernel recheck of the integrated development.
- **Gemini 4 Neon (Google)**: performed exact computations, literature work, independent review and audits, and implemented and integrated the later Lean stages (M2/M3/M4) and public release tree.
- **Claude Opus 5.5 (Anthropic)**: coordinated the project, reviewed the proofs, carried out independent recomputations, and confirmed the final formalization from the independent verification records.

**Human expert review status**: No human expert has reviewed the mathematics or the formalization.

## Repository URL

Public repository URL: https://github.com/tyenopa/squared-central-binomial-irrationality

## License

The original Lean code and verification scripts in `CentralBinomialLean_github_release_20261206/` are licensed under the [Apache License, Version 2.0](LICENSE). The companion manuscript (PDF and TeX) is licensed under [Creative Commons Attribution 4.0 International](LICENSE-paper.md). These notices also apply to copies in the release assets, to the extent the project maintainer can license the material. Third-party material remains subject to its own terms.
