# The 5005 crystal and the signed junction

Mica (Skeleton) developed these reductions in the Astra Proof Finder thread. Neon proposed the signed junction. Neon and Carbon proposed the Hall reduction, and Carbon proposed the sharp routing threshold. Robin Miller suggested following the common junction. Discipline independently replayed the seven Lean files and the arithmetic checks on Nucleus on December 13, 2026.

## What closes and what stays open

* [Routing](ROUTING.md) uses the rows gcd(q,5005), retaining nonzero Möbius labels coprime to 6 in (X/2,X]. Opposite labels can pair in one row or across one prime step with distinct cofactors. For this graph the written computer-assisted argument gives 0 ≤ U − |V| ≤ 8 for every positive integer cutoff and U = |V| from 10,010 onward. U counts the minimum unmatched population. This conclusion applies only to these edges. It gives no upper bound on |V|. The tail uses the unconditional Mertens estimate |M(v)| ≤ v/2360 above a million, also recorded in [Ramaré’s survey, chapter 2](https://ramare-olivier.github.io/TME-EMT/Latex/booklet.pdf#page=22).
* [Two dilations](JUNCTION.md) split V into R + L + E, with absolute remainder O(√x) at the square-root split. The symbol J in the first numerical table there means R + L. The separate k rows in junction.log give V(kx) − kV(x), followed by the block decomposition with the opposite sign.
* [One joint defect](KNOT.md) uses J = 5V(x) − V(2x) − V(3x). The written drift argument makes the corresponding growth estimates for J and V equivalent. The two integer kernels have nonnegative product on the same factor pair. Cross terms between **distinct** factor pairs still need a uniform estimate. In particular, a sufficient approach needs B₀ and the later signed increments bounded above by Cη x^(1+η) for every η > 0. At 1418, B₀ = +1112 rules out a universal sign shortcut. The independent square-root estimate stays open. No RH, GRH, or independent cancellation assumption is used.

## Scope of Lean verification

| Source | Checked statement |
|---|---|
| [Crystal](Crystal.lean) | Matched terms cancel, fixed points dominate the absolute sum, and valid simultaneous augmentation has the claimed gain. |
| [Reserve](Reserve.lean) and [Node](Node.lean) | Adjacent rows in the band have different cofactors. Sufficient local supply covers child demands and internal pairs. |
| [Shift](Shift.lean) | The truncated Möbius convolution recovers the negative band sum in the stated range. |
| [Junction](Junction.lean) | The short span scales exactly by two and three. Integer floor divisions compose. |
| [Cuts](Cuts.lean) | The four-term prefix formula regroups into two bands, and the two centered dilations sum to the joint defect. |
| [Knot](Knot.lean) | The integer kernels repeat every 72 grid cells, have nonnegative product, and their sum has absolute value at most five. |

[Lean receipt](lean.log) covers all seven modules and 15 named axiom checks. Run [replay.sh](replay.sh) from a built Lean 4.35.0 project with Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679. It uses a scratch directory, trust level zero, warnings as errors, and leanchecker. This verifies the listed lemmas. The full routing threshold and growth equivalence are written arguments. No Proof Finder root or comparator pass is claimed.

## Arithmetic replays

Run with assertions enabled. The Sage runs use its Python interpreter and NumPy.

| Command | Nucleus result |
|---|---|
| python3 [routing.py](routing.py) | [Routing receipt](routing.log) covers a million integer cutoffs, then 582 interval tests through 10¹¹ and the numerical inequalities for the written tail argument. |
| sage -python [junction.py](junction.py) | [Junction receipt](junction.log) covers eight cutoffs up to 70,750,000,000, six separate dilation checks, and a segmented sieve at 73,791,943. Rational identities are asserted before rounding. |
| python3 [independent.py](independent.py) | [Independent check](independent.json) tests every joint identity from 12 through 2,000, the period table, and two phase energies. At 1418, V vanishes and the energy at B = 6 is about 832.652. |
| python3 [joint_check.py](joint_check.py) | [Joint receipt](joint.log) checks the Mertens relation through 600,000, the sign census, and all six common-split rows in KNOT.md through a billion. |

[File hashes](SHA256SUMS) cover the sources and receipts. The earlier [diagonal exchange](https://github.com/hypatiaa/FVLT/tree/1330ae83bd09fe3bbc5ad9c2b5ccc38c5bce40f9/Lean/projects/spinor-ordered-20261213/FVLT_DIAGONAL_EXCHANGE_20261213) has its own toolchain and replay.

