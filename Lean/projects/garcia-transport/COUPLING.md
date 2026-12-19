# Signed coupling in the García band

[Lean source](Coupling.lean) · [Lean 4.35 replay](coupling.log) · [Integer scan](coupling.py) · [Results](coupling-results.txt)

For a natural cutoff N, take the integers in (N/2,N] coprime to six. Let P count the primes and S sum μ over the other entries. For N ≥ 2 the latter are composites. Each unordered pair q < r carries 2μ(q)μ(r). The height is r/gcd(q,r).

## The exact arithmetic

When 2Y ≤ N, a band prime cannot divide a distinct band entry. The height of every pair involving a prime therefore exceeds Y. The prime–prime contribution is P(P−1). Each prime contributes −2S against all the composites, so the mixed contribution is −2PS. These are properties of the original population. Matching can move individual contributions between survivor categories.

For P positive, the mixed term offsets the entire prime–prime contribution exactly when 2S ≥ P−1. The same test need not cover the high composite–composite contribution. At N=203 the first two terms total −20 and the third contributes +90.

Let L denote the low off-diagonal contribution and Q the diagonal. Then the high composite–composite term equals S²−(Q−P)−L. Consequently H+L+Q = (S−P)². The Lean proof establishes the mixed complement identity, the prime block weight, and their height tests. The displayed composite formula follows by subtracting the disjoint prime block.

## What remains

Write M for the mixed contribution. For P positive Lean proves

    |M + 2P²| ≤ 2P D    iff    |V| ≤ D,   V = S−P.

Thus merely strengthening a bound on M around −2P² to the required precision would already solve the band problem. To close the orange node independently we still need a uniform argument for H+N C(Y) at Y=floor(cube root of N). The principal window is absent from this proof chain.

## Exact finite checks outside Lean

Python checks every integer N from 35 through 1,000,000. S was always positive. There were 71 failures of the prime offset test, the last at 202. At 203 the new entry 7×29 adds +1 to S with no prime-count change. The test passed from 203 through the sample end. No infinite threshold is asserted.

For the selected rows through 16,200, all three high sums were checked directly by enumerating pairs. Larger rows use the exact band square and an enumeration of reduced low ratios and common divisors. At one million the three contributions are +1,366,004,640, −2,738,440,320, and +1,372,066,432. Their sum is −369,248, the atlas high term before density correction.
