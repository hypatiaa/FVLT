# The sign reversal in the García density

[Lean](Height.lean) · [Nucleus replay](height.log) · [Integer sign intervals](certified_ranges.csv) · [Direct check](direct.txt) · [Frozen predictions](frozen.csv) · [Walker measurements](observed64.csv)

## Two limits

The plan of assuming a uniformly positive coefficient beyond height 35 fails. For the García coefficient C(Y), integer interval arithmetic finds the first negative value after 35 at 8509. It is positive again at 8515. There are 48 constant-sign runs between 35 and one million, with a negative final run from 10417 through the sample end. This finite scan does not prove eventual negativity.

For fixed height y with C(y) < −1/6, Lean proves that every sufficiently large band cutoff N with 2y ≤ N has a strictly positive crossing net under the ledger hypotheses below. At height 92149 the independent arithmetic input gives C about −0.17568. That coefficient evaluation is outside Lean. The theorem gives no explicit onset. In the moving regime y = floor(cube root of N), we cannot hold y fixed while increasing N. The sign of C alone need not predict the sign of the actual crossing net there.

## Uniform control of the exceptions

Let L be the low signed sum, B the high crossing net, F the count of free low pairs and I the count of internal low pairs. A free pair joins two unmatched entries of the same sign. An internal pair is itself a matched edge. For ascending greedy matching the unpaired entries are the excess of one sign. Internal edges use disjoint endpoints. Closed low-low orbits contribute zero.

The Lean structure Exceptions specifies exactly the sign and disjointness assumptions in addition to the Latent ledger. The error B+L equals 2F−2I. The band has two eligible residues per six integers, so I ≤ floor(N/12)+2. For any U containing both endpoints of every free pair, Lean proves

    −N/6 − 4 ≤ B + L ≤ |U|².

This gives uniform control of the downward error. The upper bound depends on the unmatched set. For a complete opposite-sign matching, taking U as all unmatched vertices gives |U|=|V|, so its square remains a hard term. If the unmatched tail spans at most N/(2Y), F is zero regardless of mate jumps. This follows from the minimum separation of low pairs. The earlier condition on all jumps is sufficient for exact equality.

The lower bound combined with the fixed-height square-root error gives the reversal theorem. Once the error plus 4 is below N times the margin −1/6−C(y), even the most negative allowed exception budget cannot prevent positive crossings. No principal window enters this proof. The analytic height error at Y growing like N^(1/3) is too large to make the same inference.

## Integer coefficient verification

Write T = (π²/6) C. Put w(a)=μ(a) times the product of p/(p+1) over primes dividing a, with w(a)=0 when a shares a prime with six. Then T sums w(a)w(b)(1/b−1/(2a)) over b/2 < a < b ≤ Y with coprime a,b. The density of 6 contributes the factor 1/2 that cancels the two orders.

certify.py inserts the exact coprimality indicator sum of μ(d) over common divisors. For each d it maintains directed intervals for sums of w(a) and w(a)/(2a) over eligible multiples between the half and full endpoints. Advancing b by d removes the lower endpoint exactly when the next half-index becomes integral. All divisions round outward at scale 10^24, and multiplying by the final interval for w(b) gives scale 10^48. The sign file records extremal enclosures for each run. direct.py independently enumerates coprime pairs through 10417 using exact rational factors and integer endpoints at scale 10^24. The inequality 36 upper(T) < −10 implies C < −1/6 using π² < 10. See checkpoints.txt and audit.py. These are computational certificates with no claim of Lean replay of the million values.

## Masked test

The JEPA-inspired predictor uses only reduced arithmetic to predict the signed coordinate −NC(Y) and forecasts zero free and internal exceptions. This is deterministic and has no trained encoder. No band signs or walker matches were supplied to forecast.py. The 24 frozen forecasts use both ends of twelve cube-root windows from 251 to 500. They concern different heights from the first coefficient sign change.

measure.cpp constructs the ascending greedy matching by pairing the ith positive with the ith negative. It enumerates reduced low pairs and checks each actual mate against the height threshold. The matcher and ledger construction are tested outside Lean. All 24 runs had negative net and no nonzero exceptions. This sample does not justify a uniform tail bound.

## Reproduction

Run forecast.py and certify.py with Python and NumPy, saving the latter stdout to checkpoints.txt. Run direct.py to reproduce direct.txt. Compile measure.cpp with g++ -std=c++17 -O3 and feed it frozen.csv without its header. Save its output as observed64.csv and run audit.py. Keep CSV line endings as generated for the frozen hash. For the Lean replay, build Height after Latent in the same module directory on the pinned 4.35 toolchain.
