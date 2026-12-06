#!/usr/bin/env bash
# M4 only: run an external kernel checker on a separately prepared export.
# Do not relabel the default Lean-kernel replay as an independent implementation.
set -euo pipefail
mkdir -p reports/m4
lake env lean --version > reports/m4/lean-version.log
if [[ -z "${NANODA_BIN:-}" || ! -f reports/m4/nanoda-config.json ]]; then
  echo 'Independent external-kernel recheck not configured: NANODA_BIN and a reviewed export/config are required.' | tee reports/m4/independent-checker.log
  echo 'leanchecker (default-kernel replay) and lean4lean (a C++-derived reimplementation) do not by themselves establish algorithmic independence.' | tee -a reports/m4/independent-checker.log
  exit 2
fi
python3 - <<'PY'
import json
c=json.load(open('reports/m4/nanoda-config.json'))
assert set(c['permitted_axioms'])=={'propext','Classical.choice','Quot.sound'}
assert c.get('unsafe_permit_all_axioms',False) is False
assert 'irrational_sum_inv_centralBinom_sq' in c['pp_declars']
PY
set +e
"$NANODA_BIN" reports/m4/nanoda-config.json > reports/m4/independent-checker.log 2>&1
code=$?
set -e
printf '%s\n' "$code" > reports/m4/independent-checker-exit-code.txt
cat reports/m4/independent-checker.log
exit "$code"
