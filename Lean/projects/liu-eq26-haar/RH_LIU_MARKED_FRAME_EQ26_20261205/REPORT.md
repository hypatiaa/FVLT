# Liu §10.2 marked frame and the local floor witness

## The original frame

Write \(u=-(x_{k_0}/\bar\pi+z/N)\) and \(v=z+N\tau u\), with \(\tau+\bar\tau=1\). Lean changes from the original glued coordinates to \((u,v)\) while retaining the orthogonal block. It proves the hyperbolic Gram pairing, exact preservation of the integral lattice, integral projections, and the coordinates of the original norm-\(-N\) last vector. The global identity \(\pi\bar\pi=N\) gives the same last vector norm at each actual completion. [Marked coordinate change](OriginalMarkedPair.lean) · [Actual orbit lattice](MarkedFamilyAssembly.lean) · [Liu §10.2](https://arxiv.org/pdf/2611.38136v1#page=77)

## The two branches in the same matrix model

The split and fixed rational lifts give total Borel sections of the original matrix orbit. Both implement the inverse-orbit equation used by the floor. Entrywise ring transport carries a fixed-place section and its measure back to the original orbit ring and preserves the pivot condition and right action. [Matrix sections](MarkedMatrixSections.lean) · [Original ring transport](MarkedRingTransport.lean)

- At a split orbit, the completed conjugation is the swap of the two factors. The unit-pivot gauge is exactly the vector–covector chart with Haar normalized on the integer ring of the actual first completion. [Split branch](ActualSplitMarkedBranch.lean)
- At a fixed orbit, the original Gram norm descends to the real completion. Its hyperbolic contribution is the field trace and its remaining contribution is the actual orthogonal block. The unit-pivot orbit measure and the marked trace density agree by using the same normalization shell and scalar. The trace and skew measures are normalized on the original integer cells, and the pivot modulus is supplied by the fixed-place determinant calculation. [Marked norm](MarkedFrameNorm.lean) · [Trace density and shell equality](MarkedNonsplitGaugeJoin.lean) · [Actual fixed branch](ActualFixedMarkedBranch.lean)

## The `hlocal` input

`liu_originalMarked_hlocal` chooses integral trace-one elements on the original finite conjugation orbits and constructs the family of witnesses on Liu’s marked last-vector fibres. The construction uses the original global exceptional scalar and the unit Hermitian Gram matrices of the orthogonal blocks. It supplies each total section, the normalized chart law, sigma-finiteness, measurability of the unit-pivot locus, a null marked exception, and right invariance. The split law is the literal chart identity. The fixed law carries the measure to the already normalized fixed-place gauge under the measured ring equivalence. `markedFamily_hlocal` turns this family into the exact `hlocal` premise, and `markedFamily_floor` feeds it to the compact floor theorem with the original mass-one terminal stabilizer Haar. [Integral trace-one choices](ActualMarkedTraceChoice.lean) · [Actual `hlocal` construction](ActualMarkedOrbitFamily.lean) · [Exact floor interface](MarkedFamilyAssembly.lean)

The downstream items for equation (26) are the comparison of the terminal disintegration with the original marked weighted density and the global rank-one Weil mean on that same test. [Terminal comparison](../RH_LIU_WEIGHTED_HAAR_EQ26_20261204/REPORT.md) · [Global class mean premise](../RH_LIU_NORMALIZED_DENSITY_EQ26_20261204/NormalizedComparison.lean#L53)


## Nucleus replay

Lean 4.35.0 and Mathlib v36 at `56a00585`. All 12 modules built with warnings treated as errors. The independent kernel replay checked all 280 declarations from these modules against the pinned imports, using only `propext`, `Classical.choice`, and `Quot.sound`. The receipts record zero unsafe or partial declarations. The 77-module local import closure contains no RH or GRH assumptions. [Replay receipts](evidence) · [Source and evidence hashes](SHA256SUMS.txt)

| Module | Declarations |
| --- | ---: |
| [ActualFixedMarkedBranch](evidence/ActualFixedMarkedBranch.kernel.json) | 24 |
| [ActualMarkedOrbitFamily](evidence/ActualMarkedOrbitFamily.kernel.json) | 7 |
| [ActualMarkedTraceChoice](evidence/ActualMarkedTraceChoice.kernel.json) | 10 |
| [ActualSplitMarkedBranch](evidence/ActualSplitMarkedBranch.kernel.json) | 15 |
| [MarkedFamilyAssembly](evidence/MarkedFamilyAssembly.kernel.json) | 31 |
| [MarkedFrameNorm](evidence/MarkedFrameNorm.kernel.json) | 19 |
| [MarkedGaugeBranches](evidence/MarkedGaugeBranches.kernel.json) | 5 |
| [MarkedMatrixSections](evidence/MarkedMatrixSections.kernel.json) | 27 |
| [MarkedNonsplitGaugeJoin](evidence/MarkedNonsplitGaugeJoin.kernel.json) | 20 |
| [MarkedPlaceModels](evidence/MarkedPlaceModels.kernel.json) | 51 |
| [MarkedRingTransport](evidence/MarkedRingTransport.kernel.json) | 34 |
| [OriginalMarkedPair](evidence/OriginalMarkedPair.kernel.json) | 37 |
