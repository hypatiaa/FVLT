# Zeno of Sidon and Euclid's fourth postulate

[Lean source](ZenoPostulate4.lean) | [Replay receipt](ZenoPostulate4.receipt.json) | [FVLT curvature explorer](https://hypatiaa.github.io/FVLT/viewers_latest/euclid_tensor_fvlt_explorer.html)

Which geometric conclusions depend on a choice of congruence? In this companion to the [FVLT geometry project](../README.md), two models use integer rays and the same definition of rightness.

* In the Euclidean model, perpendicular rays form right angles, and every pair of right angles is congruent.
* In the taxicab model, congruence uses the eight square symmetries and positive rescaling of rays. Both an axis pair and a diagonal pair form right angles. These symmetries preserve the coordinate axes, so they cannot identify the two angles.

Theorems `postulate4_independent` and `postulate4_unprovable` concern exactly the assumptions in `EuclidWithoutP4`. A claim about the full axioms of Euclidean geometry would require additional formalization. This example is independent of the tensor comparison proofs.

In a separate four-point incidence system, two distinct lines contain the same two distinct points. Theorem `zeno_segment_sharing_unprovable` shows that line existence and nontriviality alone leave uniqueness open. Here segment sharing is encoded by two common points.

## Posidonius, Hilbert, and Fock space

[Read the illustrated follow-up](https://hypatiaa.github.io/FVLT/viewers_latest/zeno-hilbert-fock.html) · [Detailed formalization guide](HILBERT_FOCK.md) · [New Lean file](HilbertPairing.lean) · [Local replay](HilbertPairing.replay.txt)

The companion proves the unique-join equivalence in the incidence signature and checks a finite example of pairing information lost under independent averaging. The [completed projection](../../one-particle-fock/degreewise-projection/README.md) has a separate analytic formalization.

## Verification

Run `lean ZenoPostulate4.lean` with Lean 4.35.0. The file uses Lean core without Mathlib imports. The archived kernel replay reports 389 of 389 target constants audited, zero unsafe or partial constants, and only `propext` and `Quot.sound`. It covers the target module. Full dependency replay was disabled. The public receipt omits the host and working directory. Compare the file's SHA-256 with `source_sha256` in the receipt.
