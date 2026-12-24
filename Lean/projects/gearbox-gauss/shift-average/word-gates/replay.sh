#!/bin/bash
set -eu
export LEAN_PATH="$PWD:$LEAN_PATH"
for src in ../../GearboxGauss ../../general/GearboxMetaplecticGeneral ../GearboxShiftAverage ../GearboxWordTurns ../GearboxCoherent GearboxWordGates GearboxWordBounds GearboxPeak GearboxOperator GearboxChord GearboxSphere GearboxStrict; do
  m=$(basename "$src")
  lean -o "$m.olean" "$src.lean"
  leanchecker "$m"
done
lean Audit.lean
