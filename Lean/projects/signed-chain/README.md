# Signed bounds on doubling chains

For interval sums A, smaller-cutoff sums L on the doubled intervals and survivor counts K, estimate S = A·(L−K) against E/8 with E = A·A. This is a finite comparison. The original adjacent-scale inequality still charges both endpoints and a reciprocal error. Uniform cancellation remains open.

## Two ways to measure the same quantity

For Q = K·K > 0 set P = (A·K)(L·K−Q)/Q and D(v) = Q‖v‖²−(v·K)². The signed part S−P is a sum of products of two-scale minors divided by Q. Its magnitude is at most √(D(A)D(L))/Q. When K vanishes, use A·L directly.

- [Scalar estimates](ErgoIntegrated.lean), [rational example](IntegratedWitness.lean), and [Gram dominance](GramDominance.lean) give the comparison used by [the arithmetic bridge](ErgoLink.lean).
- [Chain contrast](ChainContrast.lean) measures ‖A−s(L−K)‖² by expansion and by comparison with a test vector. The remaining slack is a squared distance. [Scale bridge](ScaleBridge.lean) accounts for a fitted direction and the endpoint costs.
- [Projection test](ProjectionBudget.lean) uses the span of K and the vector with entries iKᵢ. For fitted vectors p and q the two orthogonality checks leave |S−p·q| bounded by ‖A−p‖‖L−K−q‖.
- At x=7, h=2 and three doublings the [arithmetic witness](ChainWitness.lean) gives cosine above .997. [Amplitude sign](AmplitudeSign.lean) places P/E between 2.79 and 2.80 and the signed correction between −.04 and −.03. [Contrast witness](ContrastWitness.lean) traps S/E between 2.71 and 2.77. The correction offsets only a small fraction of the amplitude.

## Adding a direction

[AtlasDirection](AtlasDirection.lean) proves that refining the residuals along any nonzero direction preserves or lowers the previous upper bound. The quartic terms cancel in the squared slack. The sufficient test also checks the sign before squaring. Which direction improves a given chain is a separate question.

## Conductor six on doubled intervals

[SixClock](SixClock.lean) uses the divisor expansion of the conductor-six Ramanujan sum. Its prefix sum repeats after six integers. Multiplication by four preserves each even endpoint modulo six. Consequently the sum on (2ⁱx, 2ⁱ(x+h)] repeats after two doublings from i ≥ 1. For even x and h it depends only on the parity of i from the start. Constant and zero traces are allowed. The statement concerns this arithmetic direction alone.

## Finite check

Run python scan.py here to regenerate [the results](scan.json). Rational inequalities decide the tests. Decimals are for display. At each length the grid takes starts 16 to 128 by fours and widths 2, 4, 8 and 16. The overlapping chains use fitted coefficients.

| Doublings | Direct Cauchy | K alone | K and iK | S ≤ E/8 |
|---|---:|---:|---:|---:|
|3|0|16|42|78|
|5|0|4|24|80|
|7|0|0|15|89|
|9|0|3|17|86|
| Total |0|23|98|333|

235 chains meet the budget without a certificate from the two directions. Another 131 exceed it. Lean checks the sufficient criterion and selected witnesses. The full grid is Python evidence.

## Rounded certificates for the remaining cases

[AtlasReceipts](AtlasReceipts.lean) checks 235 [original rows](certs16.csv) and 212 [fresh rows](certs131.csv). It verifies the counts, dimension restrictions, and integer inequality Xceil × Yceil ≤ gapFloor². The transfer theorem requires a positive scale, two orthogonality identities, a lower bound on the scaled gap, and upper bounds on the scaled residual energies. The three-step cases allow a full basis.

Python selected the chains and directions, computed the projections, and rounded outwards at scale 10⁹ relative to base energy. These steps and the assignment of rows to intervals remain outside Lean. The code in check.py compares the seven integer columns against the embedded tables. The labels and decimal ratios are supplied for inspection. The finite certificates do not establish a universal rule for selecting a successful direction.

## Can divisor readings choose a direction in advance?

1. [Blind900](Blind900.lean) proves that shifting a starting point by 900 leaves every divisor count unchanged. At starts 273 and 1173 no single entry of a 52-column menu certifies both cases. The sum of columns 75 and 90 works for both.
2. [MeetJoin900](MeetJoin900.lean) tests seven intervals of initial width eight, doubling from starts 365 and 1265. Among incomparable divisor pairs with gcd 5 and lcm 900, only (20,225) passes at 365 and only (45,100) passes at 1265. No deterministic choice from their shared count record succeeds on both.
3. [Mixture900](Mixture900.lean) excludes simultaneous nonnegative values for the two explicit quadratic forms at any nonzero common real weight vector. Weights multiply the pair sums (45,100), (25,180), (20,225), in that order. A positive combination of the forms has strictly negative diagonal entries dominating its off-diagonal entries.

For the projection interpretation let Q be the squared length of the extra residual direction, r and t its residual products with the two signals, X and Y their residual energies, and g the budget gap multiplied by eight. Use the same positive scaling for all six quantities. For Q positive, expanding the squared test and dividing by Q requires (g²−64XY)Q−16grt+64(Xt²+Yr²) ≥ 0. Lean checks this necessity. Identifying the expansion in the three weights with the two concrete polynomials, computing the original sieve inputs, and scoring the wider grid are external steps. This leaves open choices using survivor counts, other lattice intervals, or extra dimensions.

## What survivor counts add

[Survivor900](Survivor900.lean) compares five-step chains of initial width two. After removing the survivor count K and its linear trend iK, rank each remaining pair column by its squared alignment with a fixed target divided by its squared length. This selection uses only the count record and K. The doubling target selects a successful pair for both 431 and 1331. Targeting the last step does so for both 494 and 1394.

At 5133 and 21333 even the survivor vectors agree at [1,1,1,4,5]. Every count for a divisor of 900 agrees at every doubling. Only (9,300) succeeds at 5133, while (12,225) and (36,75) succeed at 21333. Thus a deterministic selector with just those two inputs cannot always choose a single successful pair when one exists. This conclusion concerns this menu and certificate. The supplied integers, including survivor counts, come from an external sieve.

[SurvivorMix900](SurvivorMix900.lean) checks a follow-up example. Add the closest pair column (36,75) to the widest (9,300). This single direction [5,1,−4,31,3] works on both 5133 and 21333. The choice was made after scoring. It establishes possibility on this example only.

## Doubling on longer chains

[Doubling](Doubling.lean) studies least squares on the three columns K, iK and 2^i. Extending the chain cannot reduce either absolute best-fit error, even after refitting. For projected inner product P and original energy E, the margin E/8 − P must stay nonnegative. If its square covers the product of residual energies initially and grows at least as much at each step, the certificate persists. Establishing those assumptions for the arithmetic chains remains open. An abstract constant-K counterexample shows why geometry alone is insufficient.

[DoublingCost](DoublingCost.lean) expresses the exact excess cost as residual norm product minus signed residual inner product. A positive residual floor can obstruct later certification. At start 519 and width 4 the certificate succeeds at length 14 and fails at 15 while both target inequalities hold. The Lean implication uses externally checked interval bounds. In the separate frozen computation on 256 starts and widths at lengths 10 through 15, doubling recovered 505 of 721 true cases missed by the baseline. Multiple lengths share data. These counts and sieve inputs are outside Lean.

## Carrying the signed residual

[Innovations](Innovations.lean) retains the previous signed residual inner product. When old residuals are orthogonal to changes in the fits, the change in that product comes from the refit on earlier rows and the new row. Cauchy–Schwarz then applies just to this change. The final inequality requires the stated decomposition, sign and budget. This gives six replayed target constants and no advance prediction of the sign or uniform bound.

## Verification

The twelve earlier modules have 173 target constants including generated declarations. The five 900 modules add 121 target constants. The two doubling modules add 39 target constants. The 17 prerequisite modules have earlier [receipts](receipts/). These target replays use compiled imports. Host identifiers and working directories are omitted. Run python check.py for hash, dependency and receipt checks and the build order.

For a source build use Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Begin with Verified, CoherentEnergyMeasure and CoherentEnergyRHBridge from the [pinned arithmetic Fourier port](https://github.com/hypatiaa/arithmetic-fourier-rh/tree/0948461bfc6d559275b2eb2db7aef129d5458512). Compile each with lean -o NAME.olean NAME.lean in a scratch directory on LEAN_PATH alongside the Mathlib libraries. Then compile the local modules in the printed order.
