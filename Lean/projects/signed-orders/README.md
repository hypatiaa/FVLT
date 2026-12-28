# Signed mass across orders · D50–59

The open question `psAcross` asks whether the sum V(X) of μ(a) over X/2 < a ≤ X with gcd(a,6) = 1 is Oε(X^(1/2+ε)) for every ε > 0, independently of the principal window. This package leaves it **open**.

## Checked in Lean

- D50–51 group the surviving terms by cofactor, preserving the signed sum. Merging fibres may reduce absolute mass. The upper-band primes still give a lower bound for the sum of absolute fibre weights when the wheel cutoff is at most X/2.
- D52–53 examine disjoint matches. [Bridge53](Bridge53.lean) permits every negative prime to use any positive partner. Each matched negative composite must stay in one fibre at some wheel cutoff z ≤ y. For X ≥ 2655² and y ≤ √X, at least as many unmatched terms remain as there are primes in (X/2655, X/2654]. By the prime number theorem this count is asymptotic to X/(2654·2655 log X). The asymptotic interpretation is by hand and concerns unsigned counts under the specified rule.
- [D54Sectors](D54Sectors.lean) splits V = L + S according to whether a prime factor exceeds √X. For X ≥ 9 the large-prime contribution is L(X) = −Σ_{√X < p ≤ X} V(⌊X/p⌋). [Joint54](Joint54.lean) proves the reciprocal-width coefficient Σ_{1 ≤ k ≤ K} V(k)(1/k − 1/(k+1)) is nonzero for every fixed positive integer K.
- [Drift55](Drift55.lean) checks the positive constant c = 3(1 + γ + log(3)/2) and the quadratic coefficient −c/2 of 1/(s(1−3^(−s))ζ(s)) at one. [Jump55](Jump55.lean) proves L(p²) − L(p²−1) = V(p−1) and S(p²) − S(p²−1) = −V(p−1) for primes p ≥ 5. [D55Dynamics](D55Dynamics.lean) separates threshold migration from endpoint changes and proves that subtracting any common drift from L and adding it to S preserves V.

- [Restrict55](Restrict55.lean) identifies the increment at n with μ(n) when 3 does not divide n, and zero otherwise. The full Mertens sum satisfies M(X) = V(X) − V(⌊X/3⌋). This explains why a square-root estimate on V would also bound M.

## Hand derivation of the sector drifts

Write λ = log X. The [Mertens estimate of Lee and Leong](https://arxiv.org/abs/2208.06141) and [prime-counting estimate of Fiori, Kadiri and Swidinsky](https://arxiv.org/abs/2206.12557) give exponential decay in the square root of the logarithm for the respective normalized errors. Removing 2 and 3 by summing M(x/d) over d = 2^i 3^j preserves this form. Split at d = √x and use the convergent sum of d^(−1/2) above it. Thus V(x) ≪ x exp(−b√log x) for some b > 0.

In the large-prime sum, each cofactor a ≤ √X gives the prime interval (X/(2a), X/a] intersected with (√X, X]. Replacing prime counts by logarithmic integrals costs at most a constant times X exp(−b′√λ) after summing the endpoint errors with harmonic weights and reducing b′. Substitution u = X/t yields

    L(X) = −X ∫₁^√X V(u) du / (u²(λ − log u)) + O(X exp(−b′√λ)).

Integrating the contributions on [a,2a) gives the Mellin transform ∫₁^∞ V(u)u^(−s−1) du = 1/(s(1−3^(−s))ζ(s)) for real s > 1. The estimate on V makes all fixed absolute logarithmic moments finite at one. The constant, linear and quadratic coefficients give moments of orders 0, 1 and 2 equal to 0, −3/2 and −c. Expand 1/(λ−t) through t² for t = log u ≤ λ/2. The remainder is bounded by 2t³/λ⁴. The tails beyond √X decay faster than any inverse power of λ. Consequently

    L(X) = 3X/(2λ²) + cX/λ³ + O(X/λ⁴)
    S(X) = −3X/(2λ²) − cX/λ³ + O(X/λ⁴).

These expansions leave a remainder much larger than the requested square-root scale. The analytic estimates and the integral argument are separate from the Lean replay.

## Replay D50–55

Use Lean 4.35.0 with matching built Mathlib and its dependencies on LEAN_PATH. Run `sha256sum -c SHA256SUMS` before rebuilding, then `bash replay.sh` in this directory. Each module log includes its source hash and leanchecker result. [Refs71.log](Refs71.log) records direct in-package references and axiom checks for 136 named declarations. Route comparisons in the atlas do not add logical dependencies.

## D56–57 · Coupled endpoints and wheel inversion

The estimate for `psAcross` remains open. Here V(x) is the signed band defined above. Two different uses of a wheel matter.

### Restricting the multipliers

[D56Coupling](D56Coupling.lean) shows that the upper arrival and lower departure never contribute at the same step. The product of the two block sums still includes pairs at different steps. In a finite check at block length 100,000 over 160 blocks the normalized uncentered dot product was approximately −0.10735 and the energy ratio was 1.10286. These missed the proposed absolute threshold 0.05 and interval [0.95, 1.05]. The check was external to Lean. The one-step identity gives no zero-covariance conclusion for blocks.

[Coupled56](Coupled56.lean) and [Scales56](Scales56.lean) show that the sum of V(⌊x/k⌋) over positive k ≤ x with 3 ∤ k is one for x ≥ 1. [Wheel56](Wheel56.lean) filters these multipliers further. For any nonempty finite set of distinct primes excluding three, with product P ≤ x, the sum over k coprime to 3P is zero. Taking out the term k = 1 leaves exactly −V(x). Bounding that entire remainder at square-root scale still requires the original estimate. At P = 2, eligible k above x/2 each contribute one, so the sum of absolute values is at least x/6 + O(1) by elementary counting. This interpretation is by hand.

### Restricting the summands

[Wheel57](Wheel57.lean) writes M(W,x) for the sum of μ(n) through x restricted to n coprime to W. For any positive W, including those with prime powers,

    M(1,x) = Σ_{d ∣ W} μ(d) M(W,⌊x/d⌋).

For a prime p coprime to W, M(W,x) = M(pW,x) − M(pW,⌊x/p⌋). [Rough57](Rough57.lean) shows that at a primorial through y ≥ ⌊√x⌋ and positive x, M(W,x) equals one minus the count of primes in (y,x]. A large term here gives no lower bound for the entire signed inversion.

[D57Lifts](D57Lifts.lean) counts the p − 1 versus one split for the lifts r + kW with 0 ≤ k < p. Use 0 ≤ r < W to place these in [0,pW). The exact root cancellation uses all powers of a primitive root through its full period. Restricting to primitive roots alone changes the sum. The Möbius function has no positive period. [Fibre57](Fibre57.lean) gives exact cancellation of the full phase sum separately for each residue r across the p lifts, whether or not p divides W. The p − 1 versus one count additionally assumes p coprime to W. Neither formula includes the actual Möbius signs.

To replay just D56–57 and their two earlier prerequisites, run `bash replay72.sh` with the same Lean 4.35.0 and Mathlib setup. [Refs72.log](Refs72.log) includes 39 named declarations and their direct proof references within the recorded namespaces.

## D58 · Factorial orders and opposite totals

At factorial cutoff y, group the terms of V(x) by the reduced denominator m = n/gcd(n,y!). [Order58](Order58.lean) resolves each group with an arbitrary integer mask g. Taking g(n) = 1 for n coprime to six and 0 otherwise gives

    Hₘ(x,y) = μ(m) 1_{gcd(m,y!)=1} Σ_{d∣y!, x/2<md≤x} μ(d) g(md).

[Same58](Same58.lean) and [Threshold58](Threshold58.lean) prove that for y ≤ 16, any two nonzero terms in the same order have the same sign at every height. At 17!, the terms 4199 and 7315 in the band ending at 7315 have order 19 and opposite signs. [Family58](Family58.lean) proves the construction for 221m and 385m at x = 385m with positive m coprime to 17!. Their signs are nonzero when m is squarefree. The pair shows what becomes possible at 17. It gives no universal pairing.

[Mean58](Mean58.lean) and [Band58](Band58.lean) separate the band into the W-restricted prefix and the sum of its rescalings weighted by μ(d) over divisors d > 1 of B, with W = 3B and B coprime to three. For x ≥ B > 1 these parts sum separately to +1 and −1 over multipliers k coprime to W at arguments ⌊x/k⌋. The repeated small quotients matter. Opposite totals leave a single-height estimate open.

[Robin58](Robin58.lean) proves that the sum of squared weights μ(d)/√d over divisors of squarefree B is σ(B)/B. Cauchy–Schwarz then separates the coefficient factor from the energy of the input. Applied to the band, the latter uses M(W,⌊x/d⌋) divided by √(x/d), with a real quotient in the denominator. The coefficient identity does not establish an energy bound.

[D58Residue](D58Residue.lean) verifies finite expansion, grouping and centering identities. A separate numerical test used 128 heights from 31 million to 94.5 million at W = 30030. Subtracting a formal residue polynomial removed over 99% of the mean square from each normalized component. The residuals had positive centered correlation of approximately 0.6145, and the combined residual mean square was about 1.503 times the sum of the separate residual mean squares. The residue model and finite test are outside Lean. They give no uniform estimate for the joint residual.

## D59 · An exact phase collision and a cost floor

[Wilson59](Wilson59.lean) gives an address formula. When p is prime and d divides (p − 1)!, the term pd has order p and its location r satisfies rd ≡ −1 modulo p. At p = 41 the multipliers 221 and 385 coincide modulo 41. Their terms share address 23 at order 41, so the pair cancels for every complex function of that address. [Track59](Track59.lean) follows these same terms 9061 and 15785 from 17! through 40!. Their common position starts at 12/41 and ends at 23/41. Their orders stay at 41 throughout those 24 cutoffs. A uniform estimate on all other terms is still missing.

[D59Energy](D59Energy.lean) separates the square of the signed sum from its diagonal and the cross terms between distinct orders. Its Lagrange identity gives the exact difference between the Cauchy–Schwarz upper bound and the square of the inner product. The size of the difference depends on the input.

[Floor59](Floor59.lean) uses the divisor d = 1 to control the cost R of the sum-of-squares majorant from below. With W the primorial through y ≥ ⌊√x⌋ and B,x positive, the checked inequality is

    max(0, x log 2 − log(x + 1) − (y + 1) log x)² ≤ R x (log x)².

Here R is σ(B)/B times the sum of normalized restricted-prefix squares over divisors of B. At y = ⌊√x⌋ this forces R to grow at least on the scale x/(log x)² as x grows. The last asymptotic interpretation is by hand. The lower bound can vanish for larger y and only concerns the cost of this majorant. The signed square-root estimate remains open.

[Paper59](Paper59.lean) restates the Section 3 definitions locally with integer quotients in the floor sum. For prime p the eligible indices through p for the wheel (p − 1)! are 1 and p. The scalar equals M(p) + 1/p, and the weighted energy equals M(p)² + 2M(p)/p + 1. This checks the specialization of those definitions only. It imports no older paper project and gives no new bound on M(p).

To replay D58–59 with their two earlier prerequisites, run `bash replay73.sh` with the same Lean 4.35.0 and Mathlib setup. [Refs73.log](Refs73.log) records the direct references and axiom checks for 49 named declarations.
