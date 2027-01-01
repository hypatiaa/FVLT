# Only reversals pay at a split

[GapMean](GapMean.md) · [HitGrid](HitGrid.md) · [Lean](TurnCost.lean) · [Nucleus replay](TurnCost.log) · [Experiment](turn229.py) · [Exact results](turn229.csv)

**Deterministic transfer.** The selected crossing masks can be removed for an upper bound. A sufficient arithmetic estimate involves only the largest K local reversals per dyadic width, with K fixed across widths. A simpler sufficient moment is cubic and one-sided. Neither estimate is established for the restricted Möbius walk. There is no new unconditional exponent for its hit count.

## From the two halves to a walk with controlled variation

Let f be the actual μ on integers coprime to six in (X,floor(√3 X)], zero on excluded sites, N the band length, S its prefix starting at zero. Set h=ceil(cuberoot X), H the largest power of two ≤ h² and K=ceil(N/h²). Work at large X, so Kh² ≤ 2N. Append zeros to a multiple of H. Keep time order. Let C be the sum of the absolute displacements of these coarse H blocks.

At depth k split each parent of size H/2^k into halves of length L=H/2^(k+1), down to L=1. Write a,b for the signed child sums. Use

    d = (|a|+|b|−|a+b|)/2.

This is zero for ab≥0 and min(|a|,|b|) otherwise. It is exactly the distance from the true midpoint height to the interval between the two true endpoint heights. With pen exp(π i s j), at s=0 the parent reads a+b, and the two-cell pen a+b exp(π i s) reads a−b at s=1. Thus 2d=(|a−b|−|a+b|)_+. Retain the arithmetic signs before measuring. At each eligible site the sign is the negative of its least-prime parent's sign. Parent references give no extra physical sites.

Choose t_k≥0 with sum ≤h/4. Keep the coarse cut heights unchanged. Suppose the current endpoint errors are ≤e, the previous threshold sum. Insert a new midpoint height within e+t_k of the true value, as close as possible to the interval between the current endpoints. Moving either endpoint by ≤e changes the distance to that interval by at most e. The added variation is therefore at most 2(d−t_k)_+. Repeat on each child, keeping old cuts. This constructs a walk on every integer cut uniformly within h/4 of S. Each actual completed reset interval has displacement at least h/2 on this walk. These intervals use disjoint steps, even though they can share a cut. Consequently

    p h/2 ≤ C + 2 Σ_k Σ_cells (d−t_k)_+.                         (1)

The nested comparisons measure increments of one variation. They are never separate matches. No reset boundary appears on the right. The underlying count ignores the unfinished run, while the certificate includes the entire tail.

## A sparse sufficient test

At each depth let B_k sum the K largest d, padding the list with zeros. Put q_k equal to the Kth largest. Then B_k=K q_k+Σ(d−q_k)_+ including ties. It suffices that for some fixed integer j≥0, uniformly in X,

    C + Σ_{k<j} B_k ≪ Kh,       Σ_{k≥j} B_k ≤ Kh/4.              (2)

Indeed use zero thresholds early and q_k later. There are at most 2K coarse blocks, hence at most 2^(k+1) K cells at depth k. Their full early sum is at most 2^(k+1) B_k. The late thresholds fit by (2) and the late excess costs at most Kh/4. This proves p h² ≪ N. The j must stay bounded for this argument. Uniform geometric decay B_k ≤ A Kh ρ^k with fixed ρ<1 and C ≪ Kh suffices. All L≤h/8 together contribute ≤Kh/4 to the ranked sum by d≤L and geometric summation. For these widths the threshold can simply be L, so they cost no excess.

## A lower moment than the ordinary fourth

It suffices that C ≪ Kh and uniformly Σ_cells d³ ≪ N sqrt(L). Indeed Hölder gives B_k³ ≤ K² Σ d³, hence B_k ≪ Kh 2^(−k/6). Alternatively take t_k=(h/32)(7/8)^k in (1). Each excess costs at most d³/t_k², giving ratio 64/(49 sqrt(2))<1. This removes the need for constants small enough to fit a particular early cut. An ordinary aligned fourth bound Σ_children |a|⁴ ≪ NL implies the cubic test by Hölder since there are O(N/L) children. The coarse first moment follows from the analogous coarse fourth bound. This comparison uses the padded aligned arrays, not a silent conversion from sliding windows.

The converse fails even for unit walks with zeros. Take h a growing power of two, N=h³, one whole H block of +1 and all else zero. Then C=H=Kh and every d vanishes, but the aligned fourth ratio at L=H/2 grows like H³/N. Even the sliding fourth ratio with denominator NL² diverges by considering the windows wholly inside the block. The new test discards this drift at all refinements.

The hit target itself does not imply (2). In the same dimensions allocate K disjoint parents at each length 2L for dyadic h≤L≤H/8 in descending order. They fit since total length is below KH/2 and all starts align. In each first half take h/2 positive steps and otherwise zeros, in its second half h/2 negative steps and otherwise zeros. Leave other steps zero. No hit occurs but B_k≥Kh/2 at every chosen depth. These controls test implications for general walks only.

## Audit and next estimate

Run python turn229.py with NumPy. The four modes are actual, fixed-support sign permutation, positive first H block on the support with alternating occupied sites afterwards, and alternating runs of h occupied signs. The last two retain support only. Peak ratios are max (Σd³)²/(N²L) and max Σ_children |a|⁴/(NL). The script pays coarse depths in full until the remaining q sum fits, which may happen sooner than the sufficient condition (2). It computes (1), not a fitted constant. At X=1000000 the actual thresholds initially sum to 60, exceeding 25. Six full depths leave 20. C=3588 and paid reversal cost 12631 give p≤577 versus 26 hits. The permutation gives 2897/5 versus 25. This finite test shows no clear advantage over permutation. The number of paid depths has no proven uniform bound.

Lean checks the local insertion, sign cases, crossing, moment and rank algebra. The iterative construction, disjoint summation, Hölder transfers, examples and application to actual arithmetic are hand arguments. No randomness, original estimate, principal window, RH or GRH is assumed. Next seek a bound on simultaneous opposite tails in adjacent child sums, retaining the common prime contribution. An ordinary short-interval mean square alone has no stated control at the required cubic scale. The hit bound and further transfer to independent square-root cancellation remain open.
