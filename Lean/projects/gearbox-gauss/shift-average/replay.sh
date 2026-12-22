#!/usr/bin/env bash
# Run with the Mathlib environment active and absolute LEAN_PATH entries.
set -euo pipefail
cd "$(dirname "$0")"
base="$(pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp ../GearboxGauss.lean ../general/GearboxMetaplecticGeneral.lean \
  GearboxShiftAverage.lean GearboxWordTurns.lean GearboxCoherent.lean checks.py circuit_checks.py "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
lean --version
sha256sum -c "$base/SHA256SUMS"
for m in GearboxGauss GearboxMetaplecticGeneral GearboxShiftAverage GearboxWordTurns GearboxCoherent; do
  echo "Building $m"
  opts=()
  case "$m" in
    GearboxShiftAverage|GearboxWordTurns|GearboxCoherent) opts=(-DwarningAsError=true);;
  esac
  lean "${opts[@]}" -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
echo 'PASS'
