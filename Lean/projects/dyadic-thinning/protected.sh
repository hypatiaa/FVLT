#!/bin/bash
set -eu
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in Stall Chains Spectrum Adaptive Exit Reserve Defect; do
  lean -o "$m.olean" "$m.lean"
  leanchecker "$m"
done
