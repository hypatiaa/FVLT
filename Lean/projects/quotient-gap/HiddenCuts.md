# How much can sampled prefixes miss?

[Lean](HiddenCuts.lean) · [Nucleus replay](HiddenCuts.log) · [Exact checks](cuts156.py) · [LaneSwap](LaneSwap.md) · [RealLift](RealLift.md) · [Prefix decomposition](PrimeReturn.md)

## Resolution statement (hand argument)

Let V be the squarefree sites coprime to six in (n,√3 n]. Use the true assignment f=μ and the ordered quadratic form W with kernel K(a,b)=1+1{1.5n² < ab ≤ 2n²}. Fix Q=3·2^j, j≥1. An observation gives the signed prefix in every class modulo Q at each of M common cutoffs, plus complete totals. This also gives all coarser divisor grids and their folded Fourier readings.

For every sufficiently large n, uniformly for 1 ≤ M and Q with M,Q ≤ exp(δ√log n) for a sufficiently small absolute δ, consider

    inf over choices of M cuts
        max over ±1 signings g on V agreeing with f on the observations
            |W(g) − W(f)|.

This quantity has order n²/M. The lower construction works for any placement, including the transcript of a deterministic adaptive observer using just these queries. A repeated reply forces the same next query. It does not cover a different list of M cutoffs for every residue, arbitrary weighted sensors, or retaining all moving thresholds. The altered assignments need not satisfy Möbius multiplication. This is a limitation on inference from these data alone, without the original bound, principal window, RH or GRH.

## Upper estimate

Use M equally spaced interior cuts. The total difference vanishes at every cut and at both ends. Every ordinary prefix difference is therefore bounded by H=2 ceil(n/(M+1)), by counting positions after the previous cut. The same holds for each product cutoff ab ≤ t with fixed positive a. In the symmetric difference W(f)−W(g) apply the [three-prefix row estimate](PrimeReturn.lean) to the difference input and outer coefficients f and g separately. HiddenCuts.mesh gives 6|V|H. This is O(n²/M) in the stated range. It also gives a linear ambiguity for constant spacing, which alone says nothing about the size of the measured main contribution.

## Lower estimate with disjoint endpoints

Put h=n/(100M). For i=0,…,2M−1 take

    x_i=1.20n+(2i+1)h,     y_i=2n²/x_i.

Around each center take a closed interval of radius h/2. These 4M windows are disjoint. Consecutive x gaps are 2h and the reciprocal map has derivative magnitude between 1.30 and 1.40 on [1.20n,1.24n]. The two families occupy separate parts of V's ambient band. Discard each index whose windows meet a cut. At least M indices remain. Use exactly M.

For each center z, select negative sites in (z−0.48h,z−0.32h] and positive sites in (z+0.05h,z+0.20h]. Within each unit class modulo Q take equal numbers of each, paired once. Flip both members. Let d_i denote the increment at the x window and e_i at the y window. Write k_i and l_i for the numbers of pairs there. Every sampled lane prefix is unchanged since no cut divides a window. All flipped sites are distinct.

**Supply of signs.** For an interval of length L comparable to h in the band and a unit class u, expanding the squarefree indicator as a sum over square divisors gives

    count = (L/Q) Σ_{(d,6)=1} μ(d)/d² + O(√n).

Indeed d must be coprime to Q, the simultaneous congruences give one class modulo Qd², and truncating the absolutely convergent sum at the square root of the upper endpoint costs O(√n). The series is a positive Euler product. The signed count is O(n exp(−c√log n)) by the unconditional progression prefix input derived in RealLift, applied at the two ends. Choose 2δ<c and δ within that result's modulus range. Both errors are o(h/Q). Each sign therefore occurs ≫ h/Q times in each window segment and class. Summing matched counts over φ(Q)=Q/3 classes gives k_i,l_i ≍ h. This use of the actual Möbius distribution supplies sites only.

**Geometry.** Every x-window times every y-window lies above the lower product threshold since 1.20·1.60 > 1.5. Across distinct indices the upper threshold never cuts a rectangle. Moving x by h/2 moves its reciprocal by at most 0.70h, whereas distinct y centers are more than 2.60h apart. For a corresponding pair the upper threshold excludes exactly high × high among the four selected corners. For example at x+0.20h the reciprocal is at least y−0.28h, above the low segment. At x−0.32h it is at least y+0.416h, above the high segment. The kernel on selected sites thus equals 2 minus the product of the two high indicators. This asymmetric placement avoids cancellation between opposite corners.

**Interaction.** Set D=Σ d_i and E=Σ e_i. Constant rectangles contribute zero by balance. A corresponding rectangle contributes −4k_i l_i to the ordered cross term. Both orders give

    W(f+D+E) − W(f+D) − W(f+E) + W(f) = −8 Σ k_i l_i.

One changed value must differ from W(f) by at least (8/3)Σ k_i l_i ≫ Mh² ≍ n²/M. No endpoint is paired twice. The four forms are alternative signings, not additive matching budgets. The two self-interactions and the common background disappear in this difference. The true arithmetic corner is not bounded below by it.

## Exact integer experiment

At n=1,000,000 the band contains 222,518 sites. Choose paired reciprocal cuts from the two thresholds at the rounded x centers of even indices starting at zero, M/2 rows. Use Q=24. The script checks every class at 6,12,24 and every selected cutoff plus complete totals. It evaluates full forms independently of the predicted mixed difference.

    M     actual       D only      E only       both      mixed
    2    −115046      −111822     −128954     −308130    −182400
    4    −115046      −124970     −103482     −192102     −78696
    8    −115046      −124558     −112950     −156566     −34104

Lean and leanchecker on Nucleus verified the finite tile, expansion, conditional cascade, distance and prefix transfer lemmas. The interval construction, analytic supply and resolution theorem are hand deductions. Python checks the examples. The next arithmetic question is whether the two signed errors left inside each mesh interval compensate when weighted by the original outer μ values. No control signing settles that question.
