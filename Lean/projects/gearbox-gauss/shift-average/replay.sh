#!/usr/bin/env bash
# Run with the Mathlib environment active and absolute LEAN_PATH entries.
set -euo pipefail
cd "$(dirname "$0")"
base="$(pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp ../GearboxGauss.lean ../general/GearboxMetaplecticGeneral.lean \
  GearboxShiftAverage.lean GearboxWordTurns.lean checks.py "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
lean --version
sha256sum -c "$base/SHA256SUMS"
for m in GearboxGauss GearboxMetaplecticGeneral GearboxShiftAverage GearboxWordTurns; do
  echo "Building $m"
  opts=()
  case "$m" in
    GearboxShiftAverage|GearboxWordTurns) opts=(-DwarningAsError=true);;
  esac
  lean "${opts[@]}" -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
echo 'PASS'
