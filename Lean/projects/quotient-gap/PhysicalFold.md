# Which conductor signs belong to the arithmetic?

The [local tournament](LocalRound.md) approximates the common score but does not bound it. Return to the physical product. At n = 5000 the third refreshed contribution is **−565/8** on the log phases and **+137/4** on the [balanced clock](GainBand.md). Both constructions have W = −463. A conjecture about signs at depth needs a specified clock.

## A three-way product test

Keep each surviving squarefree site a coprime to six in (n,√3 n] with weight g(a) = μ(a). Let D count survivors, M = Σg, and t = z(a)+z(b), where z(a) = log(a⁴/(3n⁴))/log(16/9). Thus −4 < t < 4. On the circle of length six use H equal to one within distance one of zero, half at equality and zero elsewhere. Then H(t) tests 3n² < 2ab ≤ 4n² exactly. The ordered form W sums g(a)g(b)(1+H(t)) including the diagonal.

The [candidate crossing argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Integrals.lean#L103-L120) requires an aggregate bound for disjoint translated tests. Here translate by three and keep the omitted region as the next observation. For F(x) = 2x+3 modulo six,

    H(x) + H(x+3) + H(F(x)) = 1.

Indeed the tests occupy distances below one, above two and between one and two respectively. Shared boundaries contribute two halves. The two translated windows have disjoint support. This realizes the support condition only. The analytic crossing estimate does not follow from it.

Let A_j(t) average H over the 2^j shifts t+6k/2^j, starting at j=0. Splitting the next grid into even and odd translates and applying the partition gives

    A_j(t) − 1/3 = (−1/2)^j (H(F^j(t)) − 1/3).
    A_j(t) − A_{j+1}(t) = (−1/2)^j (H(x)−H(x+3))/2,  x = F^j(t).

This is a signed three-valued reading on the actual products. No dyadic boundary occurs. If t were dyadic, (ab/n²)² = 3(4/3)^t would force t = −2v₂(n) by the valuation at two after clearing denominators. The valuation at three would then give an even integer equal to an odd one.

## Relation to the finite instrument

On a clock of length N = 6q with q dyadic, the same average on ticks is the [fold](SuccessiveClock.md) at period N/2^j. Its difference with the next average isolates that exact conductor because nonconstant periods without a factor three vanish. The first difference is invariant under the [odd, order-preserving rank map](OrientedClock.md) commuting with unit translation. Both windows compare sums to integers, at ±1 and ±2 within the available range. Subsequent tests introduce fractions. For any finite depth a sufficiently fine dyadic clock rounding each physical z to its nearest tick preserves all these comparisons by the positive minimum distance from the finitely many boundaries. These are top-down depths, so the numerical conductor labels change with N.

Write C_j for the signed ordered sum of the j-th difference. Put P_L = Σ g(a)g(b) H(F^L(t)). Then

    W = 4M²/3 + Σ_{j<L} C_j + (−1/2)^L (P_L−M²/3).

Each centered entry has absolute value at most 2/3. The last term costs at most 2D²/(3·2^L), hence at most 2n/3 once 2^L n ≥ D². The simpler cutoff 2^L ≥ n always works. The expansion assigns one coefficient per ordered pair, split telescopically. The computation visits each unordered pair once with off-diagonal multiplicity two. A site participates in multiple products. This is an identity, with no extra matching capacity claimed at successive depths.

## Worked refreshed examples

| n | D | Constant | Physical digits in order | Tail | W |
|---:|---:|---:|---|---:|---:|
| 900 | 91 | 484/3 | 51/2, 24, 277/8, 21/16 | 347/48 | 254 |
| 5000 | 443 | 100/3 | −277, −951/4, −565/8, 845/8, −271/32, −347/32 | 131/48 | −463 |

At 900 every retained digit reinforces the constant. At 5000 the first three oppose it and overshoot. Neither behavior supplies a uniform estimate. For the earlier balanced ticks the first two digits at 900 are 51/2 and 85/2. The leading digit agrees exactly.

The [script](phase75_check.py) applies the [refresh rule](GapRefresh.md). It brackets log ratios by 60 odd terms of twice the atanh series with argument of magnitude at most 1/2. In units of 2^(−96) each floor loses less than one and the remaining tail has magnitude below one by geometric summation. Every product interval passes a unique integer-part check at every depth. The [table](phase75.csv) checks reconstruction against direct integer products and compares both clocks.

[Lean](PhysicalFold.lean) and [Nucleus replay](PhysicalFold.log) cover the abstract partition algebra, translation scaling, induction on arbitrary fold depth, contrast, loss, the simpler tail bound and conditional transfer. The mask partition, valuation argument, clock correspondence and sharper occupancy cutoff are hand arguments. The computed cases are separate. No original bound, principal window, RH or GRH enters. An independent bound on the constant together with the retained digits remains open.
