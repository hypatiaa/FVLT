# Which conductor sees a large-prime reversal?

[Lean](PrimeRead.lean) · [Nucleus replay](PrimeRead.log) · [Exact checks](read151.py) · [Previous obstruction](RowShadow.md)

## Recovering information lost by the ordinary pen

Let H=floor(√3 n), with n large enough that H>35². Sites are squarefree, prime to six and in (n,H]. Alter μ by reversing selected prime orientations above H/35 as in [PrimeCube](PrimeCube.md). Each changed site a=rp has exactly one such prime, necessarily its largest. Then r<35 is 1 or a prime at least 5. The change in the weight is 2μ(r). The previous two-box controls lie in this regime for large n.

Consider the additional reading Σ g(a) log(2P(a)/n), with P the largest prime factor. At r=1 the change contributes at least 2 log 2. Otherwise it contributes at least 2 log(5/(2√3)). Both are positive. This hand calculation has an integer alternative. With weight 20P(a)−10n, every changed site contributes at least 6n because p>n at r=1 and 20p≤7n otherwise. PrimeRead.score gives the half-change bound once per distinct site. Consequently this single extra reading detects all nonempty reversals in the previous controls. It uses prime labels that the ordinary position pen omits.

At r=35 the cofactor sign turns positive again and the term can be negative. For a larger range take any selected primes p>√H, still unique at each affected site. For x=n/p the whole group of cofactors is exactly

    x < r ≤ √3 x,    gcd(r,6)=1,    r squarefree.

Since r<p the site sign is −μ(r). The change at the site is 2μ(r). Different sites are counted once. A prime with no sites has no effect.

## Exact labelled channels

For each residue j of the physical site modulo q, record the signed sum of log P(a) weighted by g(a) in that lane. An exact implementation records the positive and negative prime products separately as a ratio. Equality after clearing denominators forces equal exponents prime by prime by PrimeRead.read. This is a symbolic distinction. No lower bound for the spacing of floating logarithms is implied.

A selected prime disappears from every such lane precisely when every sum of μ(r) in its cofactor residue classes is zero, since multiplication by p permutes classes for q=3·2^j and p>3. Thus different primes cannot mask each other in the exact labelled test. Once q exceeds the span of a given cofactor interval, a nonempty group is necessarily visible. The full vector of lanes is equivalent to all Fourier samples at q-th roots by finite inversion. Individual primitive samples alone are a different measurement.

## Two exact tests at p=2003

    n        cofactors       sites  μ(r) lanes mod 12 in order 1,5,7,11   mod 6
    928616   (463,803]         104            5,−2,−6,3                    −1,1
    2263139  (1129,1957]       252           −1,7,1,−7                      0,0

In the second example the two differences between paired lanes are −2 and 14. Folding erases both contrasts. As there is just one changed prime, even the ordinary signed residue totals at six are unchanged.

    n        mass before and after   actual W   reversed W   difference
    928616            127               37006       49170        12164
    2263139           −23              103886      135230        31344

Here W sums ordered signed products with kernel 1 plus the indicator of 3n² < 2ab ≤ 4n². The controls are multiplicative but do not assign the Möbius sign to 2003.

## Finite scan and verification

Run python read151.py beside omegaLocal.py. For each floor(x)=t from 1 through 125000, the possible integer upper endpoints range from floor(√3 t) to floor(√3(t+1)), inclusive by irrationality. The script skips empty supports and checks every distinct endpoint pair in this range. The first zero total occurs at (463,803]. The first zero vector modulo six occurs at (1129,1957]. None of the 341502 nonempty intervals tested had a zero vector modulo twelve. The checks at 24, 48 and 96 follow by refinement and are included as consistency tests. This is a finite result, with no assertion beyond the scan.

Lean and leanchecker on Nucleus verified product exponent uniqueness, the conditional integer margin, short-span injectivity, the two cutoff calculations, the explicit trial-division sums and their folds. Trial division through 43 suffices on these lanes because 47² exceeds 1957 and all tested positions are coprime to six. Its identification with μ is a hand argument cross-checked in Python by a sieve and independent trial division. The scan, W totals and logarithmic interpretation are outside the Lean claims.

The result distinguishes orientations without using the principal window, RH, GRH or an assumed estimate for W. The additional information still needs a quantitative inequality controlling the signed product sum for actual μ. Exact decoding alone cannot supply it.
