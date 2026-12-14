#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
base="$root/SCOUT_HF_BASELINE_20261213/audit"
section="$root/SCOUT_HF_SECTION_CHECK_20261213"
w=$(mktemp -d)
mkdir -p "$w/FVLT"
cp "$base"/FVLT/*.lean "$root"/SCOUT_ORDINAL_ARITH_20261213/FVLT/*.lean "$w/FVLT/"
cp "$section"/{StageSemantics,FormulaFreeVars}.lean "$root"/SCOUT_SECOND_ORDER_20261213/FVLT/*.lean "$here"/FVLT/*.lean "$w/FVLT/"
cp "$base/Audit.lean" "$here"/{AuditComparison.lean,SHA256SUMS,verify.sh} "$w/"
cd "$w"
bash verify.sh
