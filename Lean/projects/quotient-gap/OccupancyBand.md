# How many successive conductors can one block afford?

**Partial result.** On a common clock of N ticks, a block of s active sites pays at most s in absolute nonconstant conductor contributions through period N/s. This includes every period for singletons. For disjoint prime blocks these costs add to at most the active population. The signed remainder is open.

## The calculation

Keep the [original clock](SuccessiveClock.md) fixed for all blocks. Its length N = 6q has q a power of two. The mask is one at cyclic distances below q, half at q and zero beyond it. Write A_d for its average on a residue class modulo d. For d = 3,6,12,...,N define the pointwise increments

    B_3 = A_3 − 1/3
    B_d(t) = A_d(t) − A_{d/2}(t)   for d ≥ 6.

On a residue of period d there are r = N/d lifts. An interval of length N/3 contains either floor(r/3) or ceil(r/3) lifts, counting boundary hits at half weight can only interpolate. This follows by dividing the interval by d and counting consecutive integers. In particular |B_3| ≤ 3/N. The two children of a residue have counts differing by at most one. The parent averages its children, so |B_d| ≤ d/(2N) for d ≥ 6.

For one block I, sum u(a)u(b) B_d(J(a)+J(b)) over its ordered pairs to get C_d(I), with |u| ≤ 1. This retains the sum of phases and includes the diagonal. There are s² terms. Consequently for D = 3·2^k,

    Σ_{d=3,6,...,D} |C_d(I)| ≤ (3 + 3 + 6 + ... + D/2) s²/N = D s²/N,

where only the initial 3 occurs at k=0. Choose the largest D ≤ N/s, or the empty band if none qualifies. The bound is s. Summing these bounds costs at most the total active population provided the blocks are disjoint. No site is allocated to two blocks. Repeated phase readings are terms of one geometric budget, never extra endpoint matches.

## Transfer to the Möbius population

The aggregate step in the [candidate code argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/IndependentConditions.lean#L134) charges conditions on inequivalent orbits to one deficit. Here the independently proved substitute for inequivalence is [unique large-prime membership](PrimeDescent.md), and the common budget is the number of active sites. No code or RH theorem is invoked.

For √(2n) < p ≤ n, let I_p contain surviving multiples of p in (n,√3 n]. Then p s_p ≤ √3 n. On clocks with N ≥ 2n the estimate covers every active period d ≤ p and may reach much farther. It uses the inherited survivors, with no new sweep. Use only one partition at the root. Adding this budget across overlapping descent levels or again for the same terms on a balanced low band would require additional accounting.

Write R for all ordered terms outside the common-prime blocks, including their constant terms. After setting aside the covered increments, the remaining expression is exactly

    R + Σ_p (4 M_p²/3 + Σ_{d > N/s_p} C_d(I_p)),

where M_p is the signed block sum and empty blocks are omitted. A linear estimate for this signed expression suffices. There is no absolute bound of this type for arbitrary signs and blocks on the clock. Place s consecutive positive ticks starting at zero with 2s < q in a single block. Every sum meets the mask. The nonconstant total is 2s²/3, of which at most s is covered. This example tests the fold argument alone and makes no assertion about the Möbius sites.

## Worked lattice

At n=900 on the balanced N=12288 clock the refreshed population has 91 sites. Of these, 37 fall in 33 selected blocks, including 29 singletons. Within these blocks the constant term totals 60, the covered increments sum to −3 with absolute cost 246019/12288, and later increments sum to +2. This gives 59 inside and 195 outside, hence 254 overall. At n=10000 the 433 labelled survivors have covered absolute cost 33196567/196608. These are finite checks.

[Exact table](occupancy68.csv) · [Python and NumPy](occupancy68_check.py) · [Lean](OccupancyBand.lean) · [Nucleus replay](OccupancyBand.log)

Run python occupancy68_check.py beside grid_check.py. The script checks the block totals against direct products and computes W independently by prefix sums. Lean checks the fold difference algebra, geometric induction, conditional block estimate, prime fit, aggregation and restoration. Counting lifts, identifying Fourier projections and applying the argument to arithmetic blocks are hand proofs. No original estimate, principal window, RH or GRH is assumed.
