# Summing the common divisor first

[RoughCut](RoughCut.md) · [CutRatio](CutRatio.md) · [TurnCost](TurnCost.md) · [Lean](CommonCut.lean) · [Nucleus replay](CommonCut.log) · [Exact comparison](common232.py) · [Data](common232.csv)

**Independent hand estimate with supporting Lean lemmas.** All supported pairs, including ordinary composite entries, admit a signed density replacement for reduced distances up to a small power. The replacement error is O(X^0.63) per coarse cut, uniformly smaller than the half length. The main term must stay in the sum. The estimate does not permit deleting this sector.

## The replacement

Write X for the lower endpoint, N=floor(√3 X)−X. Use f=μ on integers coprime to six, zero otherwise. Consider a cut b in the band with left and right lengths l,u between 0 and L, clipped to the band. Assume

    X^0.64/4 ≤ L ≤ 2 X^(2/3),       1 ≤ T ≤ C X^0.05

with any fixed C. The constant in the estimate may depend on C. For x in (b−l,b] and y in (b,b+u], let m=gcd(x,y), x=mr, y=ms, t=s−r. Write U for the sum of f(x)f(y) over t≤T. Put R=2 ceil(X^0.47). Define

    w(r) = 1_{gcd(r,6)=1} μ(r) ∏_{p|r} p/(p+1)
    J(r,t) = (max((b−l)/r,b/(r+t)), min(b/r,(b+u)/(r+t))]
    V = (1/(2 ζ(2))) Σ_{1≤t≤T} Σ_{1≤r≤R, gcd(r,t)=1} w(r)w(r+t) |J(r,t)|.

Length means the nonnegative real length, zero for an empty interval. Then

    U = V + O_C(X^0.63).

The geometry is exact. Equivalently the length is the positive part of

    min(l/r, bt/(r(r+t))) − max(0, (bt−ur)/(r(r+t))).

A two-sided approximation by bt/r² alone would fail on the clipped edges. The physical lag is mt. The original two pen orientations give exp(π i v mt) at parameter v. This estimate is for v=0. A nonzero frequency would require a twisted count over m.

## Proof with the square tail pooled across the cut

A fixed m,t admits at most t choices of r by floor(b/m)−t < r ≤ floor(b/m). Also mt≤2L. Every omitted r>R requires m<2X/R≤X^0.53. The omitted pairs therefore cost O(X^0.53 T²)=O_C(X^0.63). Inside the cutoff we retain **all** m, including small ones.

Now restrict to gcd(r,t)=1 and r,s=r+t squarefree and prime to six. Then f(mr)f(ms) equals μ(r)μ(s) times μ(m)² times the indicator of gcd(m,Q)=1, where Q=6rs. This follows by fresh prime reversals and the squarefree zero. Every original pair has a unique reduced triple. Correlations are counted once and do not confer disjoint matching rights.

Expand μ(m)²=Σ_{d²|m} μ(d) and set D=floor(X^0.09). Bound the d>D part in absolute value **after summing over r**. For fixed t,d the number of m divisible by d² below 2L/t is at most 2L/(td²). Each has at most t choices of r. Consequently the entire tail costs

    Σ_{t≤T} Σ_{d>D} 2L/d² ≤ 2LT/D.

No extra rounding term per divisor is needed. The bound uses a count starting at zero, even though actual feasible intervals can be very short.

For fixed r,t and d≤D coprime to Q, write m=d²k. By inclusion-exclusion over divisors of Q, the count of eligible k in the scaled interval is

    |J| φ(Q)/(d² Q) + O(τ(Q)).

If d shares a factor with Q its term vanishes. The total rounding error costs O(RTD X^0.01). Indeed Q≪_C X^0.94 and τ(Q)≪_C X^0.01. For completeness, for sufficiently large primes p and any e≥1, e+1≤2^e≤p^(0.01e). Each of the finitely many other primes has bounded supremum of (e+1)/p^(0.01e). Multiplication proves the asserted divisor bound.

Extend the density series in d to infinity. The additional error is O(LT/D) since for each t the nonempty intervals require r>Xt/(2L) and length ≤2Xt/r². Summing this reciprocal square tail gives O(L), uniformly. Absolute convergence and unique factorization now give

    φ(Q)/Q Σ_{(d,Q)=1} μ(d)/d²
       = (1/ζ(2)) ∏_{p|Q} p/(p+1).

The factors for 2 and 3 multiply to 1/2. The remaining primes split between r and s without overlap. The main term is precisely V. The three exponents are 0.53+0.10=0.63, 0.47+0.05+0.09+0.01=0.62 and 2/3+0.05−0.09<0.63. No short-interval cancellation, assumed hit bound, principal window, RH or GRH is used.

## What transfers to the ranked reversal test

Take A,B as the original signed half sums and F=AB−U the actual signed far product. Replace AB by **F+V** before applying the nonlinear reversal measurement. Keep z=|A+B|. CutRatio.stable gives

    |d−e| ≪ X^0.315,
    d(d+z)=max(0,−AB),    e(e+z)=max(0,−F−V),    d,e≥0.

As in CutRatio take the maximizing sets separately. The top K sums differ by O(K X^0.315). For h=ceil(X^(1/3)), K=ceil(N/h²), the sum of these errors times h over all O(log X) coarse depths is

    O(X^(589/600) log X) = o(X).

Below the stated L range make no replacement. This is an order saving for the **error only**, with exponent margin 11/600 before the logarithm. Equivalently the full normalized ranked tail differs by o(1) in units Kh. For example a tail ≤Kh/8 for the replacement starting at a fixed depth suffices for the original Kh/4 test at large X. The reverse comparison has the same error. The coarse first moment remains required.

By the triangle inequality |V|≪ LT, which can exceed the desired O(L) by a power. Since the approximation error is o(L), |V|=O(L) and |U|=O(L) are equivalent here. The same applies to one-sided lower bounds, useful because negative products cause reversals. A saving relative to LT is insufficient unless its rate pays T. The new representation gives explicit multiplicative weights and boundary lengths. It supplies no proof of that further signed estimate or of independent square-root cancellation.

## Audit

Run python common232.py with the standard library. For five bands, three cuts including a clipped right edge, and T=2,6,12, it compares direct integer pair enumeration by m against the reduced count by r,t. The latter stops at R. An initial test incorrectly asserted no original pairs beyond R. The corrected check isolates their exact signed sums and counts them in full. All three T values use the fixed constant C=12. The shuffle preserves support and total sign counts. The density prediction applies to the actual signs only.

Main interval endpoints in CSV are scaled by 10^6 and rounded outward. The code bounds ζ(2) by a directed reciprocal-square sum to 100000 and integral tails. maxErrorE6 bounds the absolute signed difference from V. absoluteSiteErrorE6 sums absolute errors over reduced rows plus the physical tail count, also scaled by 10^6. At X=2097152, first cut and T=2, U=−77 with 75 pairs beyond R and V between −69.513 and −69.492. At T=12 on the clipped cut 1673 of 1777 pairs lie beyond R. Finite accuracy need not be high.

Lean on Nucleus checks the interval equivalence, exact clipping algebra, fixed-divisor budget, summation and telescoping bounds, sign-weight contraction, local density factor, exponent arithmetic and stability transfers. Divisor inversion, series, site enumeration and the uniform asymptotic theorem are hand proofs. Next test whether the tent-weighted signed correlations admit a lower bound after retaining the coprimality factor, rather than replacing it by a constant.
