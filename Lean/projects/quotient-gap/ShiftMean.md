# A mean-square saving for the mixed reading across all folds

**Hand result.** Choose the disjoint [refresh pairs](GapRefresh.md) once, independently of the translation. Write f(x) = μ(x) 1[(x,6)=1] on n < x ≤ √3 n, p for the removed weights and g = f−p. Use the [physical phase](PhysicalFold.md) z(x) = log(x⁴/(3n⁴))/log(16/9), period six, and H the unit-radius window with half endpoints. On the circle with probability measure ds/6 define

    B(s) = Σ p(x) f(y) H(z(x)+z(y)+s),
    A_j(s) = 2^(−j) Σ_{0≤r<2^j} B(s+6r/2^j).

The constant kernel contributes zero to B since Σp = 0. For every fixed A > 0,

    ‖sup_{j≥0} |A_j|‖₂ ≪_A n / (log n)^A.

In particular the same order controls the RMS of the largest absolute sum over any consecutive conductor digits A_j−A_{j+1}, by telescoping. For any fixed C > 0, outside a set of normalized measure O_C((log n)^(−C)), every such mixed band is bounded by n. This is for each n and fixed removal, uniformly in its choice. Exceptional sets can depend on both. The independent estimate for the physical shift s = 0 remains open.

## Prefix energy

Write P_k = Σ p(x) exp(2πikz(x)/6), and similarly F_k for f. In increasing phase order let R be the cumulative signed sum of p starting at the left end of a period containing the site band. It returns to zero. At each width h, an arc crossing a given cut has anchor within 2h of it. The anchors are more than h apart, so at most four cross. There are O(log n) widths. This bounds ‖R‖∞ by O(log n) with every removed endpoint assigned once. Integration by parts on the circle and Parseval with normalized measure give

    Σ_{k≠0} |P_k/k|² ≤ 4π² ‖R‖₂² ≪ (log n)².

The Fourier coefficients of B have magnitudes |Ĥ(k) P_k F_k|. Here |Ĥ(k)| ≤ 1/(π|k|) for k ≠ 0 and P_0 = 0. For K = n⁴ the part of the squared norm above K is O(n⁴/K) by the trivial site counts. Up to K it is bounded by

    O((log n)²) max_{1≤|k|≤K} |F_k|².

This is where retaining the signs of the complete input on one side matters. The same argument with two copies of f loses the logarithmic prefix bound.

## Unconditional twist estimate

For clarity, the analytic input can be obtained as follows. Write L = log n. Up to a constant of modulus one, F_k sums f(x) x^(it) for t = 8πk/(6 log(16/9)). We need a bound O_D(n L^(−D)) for every fixed D and |t| ≪ n⁴.

Use the classical Vinogradov–Korobov zero-free region and the growth bound in [Ford, Theorem 1 and application (i), pp. 1–2](https://arxiv.org/pdf/1910.08209#page=1). Set η = c L^(−2/3) (log L)^(−1/3) with c sufficiently small. Throughout σ ≥ 1−η, |v| ≤ 3n⁶, one has |1/ζ(σ+iv)| ≪ L^C for an absolute C. Here are details of the reduction.

* For |v| ≥ 4 use a disk centered at 1+2η+iv with radius 5η, contained in the zero-free region for n large. On the part left of one, Ford's bound gives log |ζ| ≪ log L because η^(3/2) L is bounded. On and right of one the elementary truncation at height comparable to |v| gives |ζ| ≪ log(2+|v|). The Euler series for log ζ at the center has absolute sum at most log ζ(1+2η) ≪ log L.
* Apply Borel–Carathéodory to this branch of log ζ on the smaller disk of radius 3η. This gives |log ζ| ≪ log L there. Further right use absolute convergence. Bounded heights use compactness and classical nonvanishing on the one-line, with a removable zero of 1/ζ at one.

Use truncated Perron at the two half-integer cutoffs floor(X)+1/2 for X = n, √3 n, on the line 1+1/L at height n⁶. The Dirichlet series for the unrestricted twisted coefficients with (x,6)=1 is

    1 / [ ζ(w−it) (1−2^(−w+it)) (1−3^(−w+it)) ].

The truncation error is O(n L/n⁶) by the ordinary Perron error sum with coefficients bounded by one. Within a factor two of the cutoff sum the reciprocal distances to the half-integer, and outside use absolute convergence. Shift to 1−η. The two Euler corrections stay bounded and there are no poles in the rectangle. The horizontal integrals cost O(n L^C/n⁶), the vertical integral O(n exp(−ηL) L^(C+1)). Since ηL/log L tends to infinity this proves the required twist estimate. Substitution above proves the bound for B = A_0. No principal window, original form estimate, RH or GRH is used.

## Why all successive folds are covered

The fold operators average over nested translation subgroups. Each next fold is the average of two translates of the current one. Thus the squared norms of successive differences telescope, by orthogonality. On a finite clock of length 6q with q dyadic these differences select successive nonconstant conductors as in [SuccessiveClock](SuccessiveClock.md). Here the estimate is on continuous physical translations.

For a finite depth J put Y = max_{j≤J} |A_j|. Partition {Y > λ} by the largest j exceeding λ. Each piece is invariant under the jth subgroup because every later average is invariant under it too. On each piece the integral of |A_j| is at most that of |B| by averaging. Therefore

    λ Pr(Y > λ) ≤ ∫_{Y>λ} |B|,
    ∫ Y² ≤ 2 ∫ Y |B| ≤ 2 ‖Y‖₂ ‖B‖₂.

Take J to infinity by monotone convergence. This gives a simultaneous estimate without paying for the number of folds. The same argument with the [removed-square estimate](RemovedBand.md) gives |W_s(g)−W_s(f)| ≤ 98n wherever Y ≤ n, and O(n) for the change on every consecutive band there. The removed-square input is a uniform pointwise bound. The mixed input is exceptional-set control.

## A test of the attempted pointwise transfer

Take L = log n, ε = L/n, and the synthetic reading

    Z(s) = nL [H(s+1−ε) − H(s+1+ε)].

It has zero mean and vanishes in frequency at all multiples of three. Its value at zero is nL. Its two pulses have total length 4ε, so its RMS is √(2nL³/3), smaller than n/L^A for every fixed A eventually. The maximal inequality applies to Z as well. Thus even the simultaneous fold estimate and these missing frequencies cannot prove the desired pointwise conclusion by themselves. This is a test of the inference only. No claim is made that Z arises from the arithmetic endpoints.

## Exact lattice check

The [script](mean82_check.py) uses 256 shifts 6r/256, integer product thresholds after raising to the 256th power and rational fold energies. The [table](mean82.csv) measures a discrete sample, separate from the continuous integral.

| n | Removed endpoints | B(0) | Grid peak | Grid mean square |
|---:|---:|---:|---:|---:|
| 251 | 44 | 9 | 20 | 59 |
| 900 | 110 | 2 | 41 | 8949/64 |
| 2045 | 292 | −12 | 70 | 83435/256 |

At n = 900 the first two mixed digits at zero are −10 and 41/4. Their sum is 1/4. The grid mean square splits into 4503/64 in the first digit and 2223/32 in the next average. No sign alternation is assumed.

[Lean](ShiftMean.lean) and the [Nucleus replay](ShiftMean.log) check six finite or conditional algebra steps. The Fourier representation, analytic inputs, integration, geometry and maximal argument above are hand proofs. Small measure alone cannot rule out an exceptional spike at zero. Even a pointwise mixed bound would leave the full W(f), including its constant mode, to be controlled.
