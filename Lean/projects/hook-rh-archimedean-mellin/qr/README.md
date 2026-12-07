# Complex Gaussian QR in every finite rank

For matrices with independent standard complex Gaussian entries of density
\(\pi^{-1}e^{-|z|^2}\), Lean proves that positive-diagonal QR exists almost surely.
The unitary factor has normalized Haar law and is independent of the squared
pivots. The pivots in bottom-to-top order have independent rate-one Gamma laws
with shapes \(1,2,\ldots,n\) at rank \(n\). The proofs use no RH or GRH assumptions.

- Rank two
  [joint law](rank-two/QR2JointLaw.lean), [report](rank-two/REPORT.md),
  [Scout replay](rank-two/SCOUT_REPLAY.txt)
- Rank three
  [joint law](rank-three/QR3JointLaw.lean#L179),
  [almost-sure factorization](rank-three/QR3JointLaw.lean#L113),
  [report](rank-three/REPORT.md), [Scout replay](rank-three/SCOUT_REPLAY.txt)

- All finite ranks
  [joint law](all-rank/AllRankJointLaw.lean#L108),
  [measurable completion](all-rank/QRAllFrame.lean#L172),
  [report](all-rank/REPORT.md), [Scout replay](all-rank/SCOUT_REPLAY.txt)

## Replay

Use Lean 4.35.0 and an existing Lake project with built Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Set its Mathlib path and execute
the following from the FVLT checkout.

```bash
bash Lean/projects/hook-rh-archimedean-mellin/qr/replay.sh /path/to/lake/project
```

The script builds the Mellin dependencies, rank two, rank three, the all-rank law,
the staircase moment, and the marked Gaussian comparison in dependency order.
It treats warnings as errors, runs the Lean kernel checker, and prints the axioms. The Mellin sources are the
adjacent [archimedean Mellin project](../README.md) at FVLT commit
[`5340a4862802402307042ea623a52d4da85e3ea7`](https://github.com/hypatiaa/FVLT/tree/5340a4862802402307042ea623a52d4da85e3ea7/Lean/projects/hook-rh-archimedean-mellin).

The [Mellin project](../README.md#source-attribution) credits Paul-Olivier Dehaye
and Marcel Fröhlich, preserves the upstream notices, and pins the upstream
Hook-RH source. See the repository's [Apache-2.0 license](../../../../LICENSE).
