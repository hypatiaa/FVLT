#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for m in SurvivorBridge CommonFibre50 Audit50 WheelRefine51 Audit51 D52Combined Audit52 PrimeExit52 CrossPrime52 D53Combined Audit53 Count53 Lock53 Triple53 Bridge53 D54Sectors Audit54 Fixed54 Blocks54 Joint54 Drift55 Jump55 D55Dynamics Audit55 Restrict55 Refs71; do
  (lean --version && sha256sum "$m.lean" && lean -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean" && leanchecker "$m" && echo "PASS $m") 2>&1 | tee "$m.log"
done
