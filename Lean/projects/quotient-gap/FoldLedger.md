# Exact bilinear compression of all signed conductor totals

**Result.** On the original N-tick clock, two lists of integer multiplicities on surviving sites suffice to reproduce every signed conductor total simultaneously. Each list needs at most

    (3 + log₂(N/3)) log₂(2D²+1)

distinct addresses for D ≥ 1 active sites. Empty inputs need none. For the clocks of polynomial length used here this is O(log² n). The two lists play different roles. The result concerns the mixed form, with no guarantee for the square of either list.

**Open.** The lists retain arithmetic information through their construction. Their size alone gives no linear bound. They are an exact encoding of the measurements, not independent evidence for cancellation.

## Why two lists?

[Adaptive compression](SparseStrip.md) keeps one set of representatives but changes individual conductor readings. In the [candidate crossing proof](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Bezout.lean#L65-L79) the two inputs to a crossing can carry different amplitudes. Test that freedom here. Hold the right side fixed so that every desired quadratic reading becomes linear in the left side. Then hold the new left side fixed and change the right. Using the original left side in the second pass would lose the guarantee.

Let s_i be the sign at original tick J_i. All counts start at one. For the [successive periods](SuccessiveClock.md) d=3,6,...,N write r=N/d and A_d(t) for the mean of the half-endpoint window H on the r lifts of residue t. Define

    B_d(t) = 2r A_d(t) − 2 floor(r/3) − 1.

The interval has length r/3 in units of the lift spacing. Its count lies between the floor and ceiling, in half steps. Thus B_d is −1, 0 or 1. The centered integer records below have a bounded alphabet even at the smallest periods.

For nonnegative integer count vectors u,v put

    P_d(u,v) = Σ_{i,j} u_i v_j s_i s_j A_d(J_i+J_j).

Preserve the positive and negative counts separately in each list. This preserves M=Σ s_i on both sides. Preserving the bilinear sums for B_d therefore preserves P_d by adding back (2 floor(r/3)+1) M² and dividing by 2r. The first conductor is P_3−M²/3, every later one is P_d−P_{d/2}, and W=M²+P_N. These are signed phase products. No squared magnitudes are substituted.

## Finite integer construction

Fix the right counts v of total D. The column for a possible left address i contains two polarity indicators and, for each d,

    s_i Σ_j v_j s_j B_d(J_i+J_j).

There are k=3+log₂(N/3) coordinates. Each coordinate has absolute value at most D. On an occupied support of size m ≤ D the 2^m subset sums have coordinates in [−D²,D²]. If 2^m > (2D²+1)^k, two distinct subsets have the same record. Cancel their intersection. Both remaining sides are nonempty since the polarity indicators sum to one per address.

Choose one side to lose its minimum current count t at every address. Add t at each address of the other side. All counts stay nonnegative, an address leaves the support, and every recorded total stays fixed. Repeat until the count bound holds. Rebuild columns against the new left counts and apply the same argument on the right. This proves existence by finite descent. Exhaustive subset search could be very expensive. The worked certificates below use a separate search heuristic.

To recover a single assignment of original labels, expand the two lists in increasing address order separately within each polarity. Pair their entries in order and give each original site of that sign exactly one pair of addresses. There are at most the sum of the two support sizes distinct pairs, since a new pair begins only when one list changes address. In the ordered sum each original pair (i,j) is still counted once, with the first address of i and second address of j. This accounting does not supply two independent populations or an endpoint-disjoint matching. Individual product decisions, self-pair contributions and within-list energies can change. Representatives encode multiplicities, with no extra capacity for matching.

## The 900 lattice

The fixed balanced clock has N=12288 and 13 active periods from 3 through 12288. The full and refreshed populations both have M=−11 and W=254.

|population|sites|left|right|joint addresses|mixed W|left square W|right square W|
|---|---:|---:|---:|---:|---:|---:|---:|
|full|201|30|30|57|254|726|−333|
|refreshed|91|32|42|65|254|251|230|

On the full population the final three conductor readings are 45/2, 229/4 and 17/2. On the refreshed population they are 41/2, 85/2 and 51/2. The mixed forms reproduce every original conductor exactly even where the two separate squares have opposite signs.

For the full signed lists y,z, FVLT MultiscaleSignedEnergy gave squared totals 484 and 0 on y+z and y−z, and diagonal energies 4204 and 2944. Polarization gives mixed constant-kernel mass 121 and matching-address diagonal 315. The original unit diagonal was 201. These independent scalar checks do not evaluate the strip. Exact lift counts and direct ordered products check the strip. A separate floating FFT checks all periods using the product of the two input transforms.

## What would actually help?

All positive signs would keep W at least D² under the same construction. Small support therefore cannot establish O(n). A possible next test is whether actual arithmetic controls the difference between the two polarized forms, including the zero mode, with estimates stable under count transfers. The representation is not unique. The mixed target itself cannot serve as the new estimate.

[Exact table](fold72.csv) · [Certificates and checker](fold72_check.py) · [Lean](FoldLedger.lean) · [Nucleus replay](FoldLedger.log)

Run python fold72_check.py with NumPy beside grid_check.py. The stored multiplicities are candidates obtained on Nucleus using Sage 10.9. The optional search takes columns against the current opposite list and uses short integral relations. Its output may vary. The checker requires no optimizer. It verifies both passes using integer columns and every folded value by exact rational arithmetic before the FFT check.

Lean verifies the finite pigeonhole implication, scaled bound, transfer algebra, count legality, support drop at a minimum, two-pass identity, differencing and polarization. The interval count, application of the collision argument, asymptotic size and coupling are hand proofs. No principal window, RH, GRH or original cancellation estimate is assumed.
