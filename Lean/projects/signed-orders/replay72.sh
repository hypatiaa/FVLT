#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for m in D55Dynamics Restrict55 D56Coupling Audit56 Coupled56 Scales56 Wheel56 Wheel57 Rough57 D57Lifts Audit57 Fibre57 Refs72; do
  (lean --version && sha256sum "$m.lean" && lean -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean" && leanchecker "$m" && echo "PASS $m") 2>&1 | tee "$m.log"
done
