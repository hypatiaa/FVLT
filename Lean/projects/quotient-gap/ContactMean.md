# How often do contact signs agree?

[Finite Lean lemmas](ContactMean.lean) · [Nucleus replay](ContactMean.log) · [Reproduction](mean158.py) · [RawCut](RawCut.md)

## Scope

Let V be the squarefree integers coprime to six in (n,√3 n]. A contact has a,b in V with t=floor(3n²/(2a))=floor(2n²/b). The pairs are disjoint by RawCut. Fix any modulus q≥1 and residue j, and count contacts with t ≡ j mod q. This includes q=1 and each fixed level of the 3·2^k tower. Write C_j for this count, A_j,B_j for sums of μ(a),μ(b) and P_j for the sum of μ(a)μ(b) over those contacts.

The following asymptotic conclusions are hand deductions, separate from the four finite Lean lemmas.

    C_j(n) = (C/q)n + o(n),     A_j(n), B_j(n) = o(n)
    C = 11(2√3−3)/108 × ∏_{p prime ≥5}(1−2/p²) ≈ 0.03921631
    (1/log X) Σ_{10≤n≤X} P_j(n)/n² → 0.

Consequently each ordered sign pattern has logarithmically averaged count divided by n tending to C/(4q). The normalized equal-sign and opposite-sign counts each average to C/(2q). This concerns the signed first moment of P_j, with no absolute value. It neither implies P_j(n)=o(n) at every n nor controls the residual-weighted sum in W. No principal window, RH, GRH or original bound is used.

## Exact classification

Write 3b=4a+ε with ε=±1. The possible (a,b) are (18k+u,24k+v) for

    (u,v) = (1,1), (5,7), (13,17), (17,23).

With r=3n² mod 2a, the floor test is rb≥n² for ε=1 and rb+n²<2ab for ε=−1. Lean checks these cases and the sign-pattern indicator. In real coordinates put x=a/n, α=3√3/4 and z=3n²/(2a). The band restricts x to (1,α] up to O(1) endpoint sites. The other real reading is z−ε n²/(2ab), with absolute displacement δ=3/(8x²)+O(1/n). Thus z mod q must lie in [j+δ,j+1) or [j,j+1−δ), respectively, using the exact displacement. The limiting fraction is (1−3/(8x²))/q.

## Counting and single signs

Sieve both forms for square divisors at primes up to a fixed Y. At each p≥5 the two forbidden classes of k modulo p² are distinct because 18v−24u=±6. Larger square divisors cost O(n/Y+√n) by counting multiples in either coordinate. On each remaining fixed progression and fixed x subinterval, z/q is equidistributed modulo one. Indeed every nonzero fixed Fourier mode has second derivative of size comparable to 1/n with respect to the progression index. The classical van der Corput second derivative bound gives O(√n), with constants depending on the fixed data. Approximate the moving gate by finite unions of rectangles in x and fractional phase. The boundary has measure zero, so the same approximation works with any weights bounded by one. Taking n large first and then Y large gives the factor 4/18 times the Euler product and the integral

    ∫₁^α (1−3/(8x²)) dx = 11(2√3−3)/24.

For the μ(a) sum sieve only b. This leaves a fixed periodic mask on a, an interval and the reciprocal phase. The zero mode follows from the prime number theorem for μ in fixed progressions, including nonunit classes by extracting the fixed gcd and imposing coprimality. For μ(b) interchange the roles and use the real reading 2n²/b instead, reversing the gate. In each nonzero mode write the bounded mask times the exponential as F_n(m), supported on m comparable to n. For distinct fixed primes p,r the correlation Σ_l F_n(pl) conjugate(F_n(rl)) is o(n). Split the periodic weights into fixed classes and apply the same second derivative test to a nonzero constant times n²(1/p−1/r)/l.

For clarity the prime-dilation argument works for this varying sequence. For a finite set of large primes let Z=Σ_p 1/p and w(m) count those dividing m. Over m≤2n the sum of (w−Z)² is O(nZ)+O_set(1) by counting multiples. Inserting w into Σ μ(m)F_n(m) thus costs O(n√Z) relative to Z times the original sum. Write m=pl and replace μ(pl) by −μ(l), losing O(n Σ_p 1/p²) on p|l. Cauchy–Schwarz in l and the correlation estimate give O(n√Z)+o_set(n) for the replaced sum since the diagonal costs O(nZ). Divide by nZ, take n large and then Z arbitrarily large. This establishes the two marginal claims.

## Joint signs by averaging the cutoff first

For a fixed candidate pair let n vary. Put y=n/a. Apart from O(1) endpoint changes, y ranges from 1/α to 1. The fractional part of 3n²/(2aq) is equidistributed there as a grows along each family. For each fixed nonzero harmonic its second derivative in n has size comparable to 1/a. Consequently the same rectangle approximation, now weighted by y^(-2), yields

    Σ_{n giving this contact in class j} 1/n²
      = (1/(aq)) ∫_{1/α}^1 (1−3y²/8) dy/y² + o(1/a).

Here only band, floor and class conditions enter the inner sum. Squarefree restrictions are automatic in μ(a)μ(b). The integral is the preceding integral after x=1/y. When averaging to X one may retain complete inner sums for a≤X. The omitted a between X and √3 X cost O(1) in total. The o(1/a) errors sum to o(log X) by splitting at any fixed large threshold.

The remaining sums are constant multiples of Σ μ(18k+u)μ(24k+v)/k up to bounded errors, since 1/(18k+u)=1/(18k)+O(1/k²) for k≥1. Apply [Tao, Corollary 1.5, pp. 5–6](https://arxiv.org/pdf/1509.05422#page=5) with full logarithmic range. The positive slopes have determinant ±6 with the offsets. Both functions are bounded multiplicative, and μ agrees with Liouville on every prime so the nonpretentiousness condition (1.8) follows from the Liouville discussion after Remark 1.6. The result is o(log X). Combining the three moments via ContactMean.pattern proves the stated logarithmic law.

## Checks and limit of the transfer

    n          contacts     ++     +−     −+     −−
    900              38      9     12      8      9
    10000           381     91    100     97     93
    100000         3902    925    986   1003    988
    1000000       39207   9865   9701   9706   9935

The script compares every gated pair with direct floor intersection at these sizes. At the largest size the 24 residue counts range from 1,573 to 1,707. Across n=10..5000, dividing the weighted count and product sums by Σ 1/n gives 0.038882 and 0.004206 respectively (floating diagnostics).

An equal-sign contact cancels. An opposite-sign contact doubles its signed residual. The logarithmic law measures how often each occurs. The residual itself depends on n and t and carries other Möbius values. The quadratic averaging above cannot drop that dependence. The unshared readings, coarse form and uniform linear estimate remain open.
