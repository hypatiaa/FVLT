# Signed transport across García heights

[Fixed-height thresholds](cutoff/README.md) · [Scale comparisons](scales/README.md) · [Shared factors](shared/README.md) · [Fixed-height thresholds](cutoff/README.md) · [Scale comparisons](scales/README.md) · [Shared factors](shared/README.md) · [Predict the crossing total](latent/README.md) · [Height tests](height/README.md) · [Sign boundary at 35](CROSSING.md) · [Signed coupling and prime offset](COUPLING.md) · [Lean](Transport.lean) · [Target replay](transport.log) · [Prerequisite replay](base.log) · [Experiment](check.py) · [Results](results.csv)

Install Lean 4.35.0, build Mathlib at commit 56a005855ea17e0b0958f73ec801ae140b0a1679, and set LAKE_PACKAGES to the absolute path of the .lake/packages directory containing that Mathlib checkout. Run python3 replay.py from a clean copy of this directory on Linux. Run python check.py with standard Python. Six local prerequisite modules are included. No principal window is imported. The replay logs cover the prerequisites, transport, coupling, crossing, latent prediction, height tests, scale comparisons, shared factors, and fixed-height thresholds separately.

## Two arithmetic moves

In the upper half band coprime to six, take q < r with h = r/gcd(q,r) > Y. Each unordered pair has weight 2μ(q)μ(r). Common dilation by d coprime to both keeps h fixed and multiplies the weight by μ(d)². This compares bands N and dN at fixed Y. Recomputing the cube-root threshold may discard the pair.

Instead change a single endpoint at fixed N. For t coprime to a and b with μ(a) = −μ(b), exchanging at for bt reverses the product sign. Both endpoints must pass the band and height tests. For N=37 and Y=3, (29,35) and (29,37) have heights 35 and 37 and weights −2 and +2. This uses the signed difference rule of the 900 experiment. The sign comes from Möbius multiplicativity here. No route-clock phase law is assumed.

For any disjoint injective matching of opposite weights, the unweighted sum equals the unmatched sum. For external real weights w, pay the unmatched absolute mass plus |pairWeight| times |w(left)−w(right)| per match. See high_survivors and transport_bound. No general matching existence is assumed.

## Limits on the method

A move replacing at by bt with 2 ≤ a,b ≤ B cannot change either endpoint of a pair of primes above B. Lean proves the prime obstruction and the +2 contribution of each qualifying pair. Here is a written consequence for fixed B. With P primes in (N/2,N] and N large, the unmatched absolute budget is at least P(P−1). Even an O(N^1.5) bound for this budget would force P = O(N^0.75) in every dyadic band. Summing reciprocals over those bands would then converge by geometric comparison, contradicting divergence of the prime reciprocal sum. This rules out the absolute-budget strategy with a fixed menu. Signed interactions with other survivors remain possible.

For a denominator matching let U be its unmatched set. Lean proves exactly

    H + N C(Y) = (sum over U of μ)^2 − Q + [N C(Y) − L].

A complete choice of opposite signs leaves |V| nonzero unmatched vertices, all of one sign, by elementary counting. Thus proving a near-square-root bound for their number would already prove the desired band estimate. This is a limitation on that proof strategy.

## Finite checks

The program excludes zero weights. Scan in increasing order and match the nearest unused opposite sign with reduced ratio height ≤ B, breaking ties toward the smaller integer. For pairs of denominators, flip the endpoint in the earlier matched block (ordered by the smaller member). Leave a within-block pair alone. The chosen block stays earliest after flipping, so this is an involution wherever both pairs are high. A high pair sent below threshold is charged once to its distinct low partner. With k unmatched vertices and m blocks, the unmatched high count is at most choose(k,2) + m + the number of low pairs. This construction and the numerical checks are outside Lean.

At N=16200 the unrestricted run has 820 free, 1210 within-block, and 880 threshold losses. Of 3023240 matched high pairs, 396220 change height. H = −2540 excludes the density correction. For the separate test w=h the absolute budget falls from 76902517740 to 74126536 + 4125956324 = 4200082860. The exact signed weighted sum is 1640508. This gap measures the cost of taking absolute differences. The cap-100 control leaves 865 locked primes. The unrestricted run reads signs and never uses the final sum. Neither experiment supplies an asymptotic estimate.

The remaining question is whether arithmetic controls the signed sum across the unmatched blocks and threshold crossings before taking absolute values.

## Signed survivor accounting

Run [survivor.py](survivor.py) alongside results.csv to reproduce the [eight signed decompositions](survivor.csv). The free prime-prime, prime-composite, and composite-composite terms plus within-block and threshold losses recover H for both caps at each tested size. These are finite Python checks. The uniform bound remains open.

## What changes with height?

* [The four changing layers](divisor-layers/) explain the adjacent sign change at 64,463. The complete evaluations use native_decide and depend on the compiler.
* [The first signed increment](b0/) separates shared primes from coprime products. The same incidence pattern permits both signs.
* [Moving height](moving/) bounds changes of the corrected quantity below the cube-root scale. The absolute anchor remains open.
