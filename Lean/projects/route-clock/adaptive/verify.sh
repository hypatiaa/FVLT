#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
cp ../{RouteWitness,Four,Upper}.lean *.lean *.py certificate.json summary.json "$tmp/"
cd "$tmp"
export LEAN_PATH=.
lean --version
python3 --version
sha256sum *.lean *.py certificate.json summary.json
for mod in RouteWitness Four Upper AdaptiveCore Depth720720 Census720720 NativeChecks Audit; do
  echo "Compiling $mod"
  lean -j2 -s32768 -M3800 -o "$mod.olean" "$mod.lean"
  leanchecker "$mod"
  echo "leanchecker $mod PASS"
done
sha256sum certificate.json summary.json > original
python3 -B replay.py
sha256sum -c original
python3 -B -m unittest -v test_replay
python3 -B verify_certificate.py
python3 -B cost.py
echo 'PASS'
