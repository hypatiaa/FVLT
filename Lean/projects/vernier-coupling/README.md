# Vernier coupling, Hall deficiency, and Dirac nullity

For the one-dimensional Vernier matching problem at radius $H$, Lean proves that a maximum matching can be chosen monotone, that the chronological greedy rule is optimal, and that a Hall subset attains the deficiency. The number of unmatched points equals the absolute side imbalance plus twice the maximum deficiency on the smaller side. [Hall witness](VernierCouplingBridge.lean#L565) · [Unmatched count](VernierCouplingBridge.lean#L679)

For strictly increasing row and column indices, each square minor of the binomial Vernier kernel is nonnegative. It is positive exactly when the ordered pairs lie within distance $H$. Applied to the band matrix, the result identifies its rank with the maximum radius-matching size and the corresponding Dirac nullity with the unmatched count. [Minor positivity](VernierCouplingBridge.lean#L1124) · [Band rank](VernierCouplingBridge.lean#L1295) · [Dirac nullity](VernierCouplingBridge.lean#L1372)

The offset-averaged block inequality is proved without RH or GRH. A uniform square-root-scale surplus bound, or a sufficient uniform short-interval estimate, would imply RH. Those estimates remain open. [Block inequality](VernierCouplingBridge.lean#L1740) · [RH implication](VernierCouplingBridge.lean#L1843)

## Reproduce the Lean check

The [Scout transcript](SCOUT_VERNIER_COUPLING_VERIFY.log) records warnings-as-errors compilation and kernel replay of all four modules with Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Its 41 declarations, including 14 Vernier coupling declarations, list only `propext`, `Classical.choice`, and `Quot.sound`.

The three upstream modules match the published copies byte for byte. The manifest pins them in dependency order. [CrystalBridge](https://github.com/hypatiaa/FVLT/blob/e033f9f3bffacdc797468016c9bd734ecc1428ce/Lean/projects/farey-character-bridge/CrystalBridge.lean) · [ThreeToothVernierBridge](https://github.com/hypatiaa/FVLT/blob/e033f9f3bffacdc797468016c9bd734ecc1428ce/Lean/projects/farey-character-bridge/ThreeToothVernierBridge.lean) · [VernierPairingDirac](https://github.com/hypatiaa/FVLT/blob/e033f9f3bffacdc797468016c9bd734ecc1428ce/Lean/projects/farey-character-bridge/VernierPairingDirac.lean)

Run from this directory with `MATHLIB_CHECKOUT` set to a Mathlib checkout at the pinned commit with its compiled dependencies ready. The [original Scout script](replay-scout.sh) uses its prepared library directly.

```sh
set -eu
sha256sum -c SHA256SUMS.txt
replay=$(mktemp -d)
cp ../farey-character-bridge/CrystalBridge.lean \
   ../farey-character-bridge/ThreeToothVernierBridge.lean \
   ../farey-character-bridge/VernierPairingDirac.lean \
   VernierCouplingBridge.lean "$replay/"
cd "$MATHLIB_CHECKOUT"
test "$(git rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
lake env bash -e -c '
  cd "$1"
  export LEAN_PATH="$PWD:${LEAN_PATH:-}"
  lean --version
  for module in CrystalBridge ThreeToothVernierBridge VernierPairingDirac VernierCouplingBridge
  do
    lean -j1 -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
  leanchecker --verbose CrystalBridge ThreeToothVernierBridge VernierPairingDirac VernierCouplingBridge
' bash "$replay"
```

## Finite numerical readouts

The report records the Sage checks and finite cutoff measurements. The Python reproducer uses the standard library and writes the JSON beside the script. Run it from a scratch copy if you want to retain the archived JSON. A fresh run reproduced all numerical fields, with elapsed times varying between runs. [Report](VERNIER_COUPLING_AND_QUOTIENT_REPORT.md) · [Readout](vernier_quotient_probe.json) · [Reproducer](probe_vernier_and_quotient.py)
