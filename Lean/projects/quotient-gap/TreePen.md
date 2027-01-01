# One signed budget across the tree

[GridPen](GridPen.md) · [TurnCost](TurnCost.md) · [GapMean](GapMean.md) · [Lean](TreePen.lean) · [Replay](TreePen.log) · [Exact test](tree239.py) · [Data](tree239.csv)

**Hand transfer with a published mean-square input.** At full distance we can keep the signed interference of all gcd families, then sum the negative real part across every coarse depth. The resulting energy is O(X exp(−λ)), λ=(log X)^(1/6), with a choice of rational rotation at each parent. Summing GridPen's absolute estimates depth by depth would give O(X log X exp(−0.85λ)) on this normalization. Here the sign, full distance and common frequency within each pair matter. This does not improve the existing GapMean reset exponent.

## Exact cut and orientation

Take integer X sufficiently large, N=floor(√3 X)−X, h=ceil(cuberoot X), H the largest power of two ≤h² and K=ceil(N/h²). On (X,X+N] keep μ at sites coprime to six, zero otherwise. Pad with zeros to full roots of width H. Split dyadically through child widths L=H/2^(k+1)≥h/8. The final width D lies in [h/8,h/4).

For each j=0,…,11 use the original pen exp(π i j n/6) on the signed signal. For a parent write a,b for its left and right sums at this same j. Define

    R_j = max(0, −Re(a conjugate(b))).

The inner product in the opposite orientation conjugates the full sum of GridPen readings at T=2L, v=j/6, so its real part agrees. Take the real part and positive part only after summing every gcd family. Every crossing product belongs to just one split, the lowest common ancestor of its sites in that root. Some pairs never cross a retained split. A product does not create a second physical endpoint.

Define E by summing the maximum squared pen sum divided by H on each root and 2 max_j R_j/L at each retained parent. At a fixed rotation,

    |a+b|²/(2L) + 2R_j/L ≤ (|a|²+|b|²)/L

since 4R_j≤|a−b|². Telescoping over the forest bounds the fixed-frequency charge by Σ_leaves |sum|²/D. Bound each local maximum by a sum over the fixed frequencies first. Six suffice since increasing j by six negates the signal on odd sites. The argument does not telescope unrelated rotations on the two halves of a split.

## Terminal estimate

Let J=floor(X^0.2). Smooth the zero-extended rotated signal by its mean over shifts 1,…,J. Each leaf sum changes by at most J+1 since shift i changes at most 2i entries. Squaring with a factor two and using Cauchy on the disjoint leaves gives

    E ≪ Σ_j Σ_n |smoothed signal_j(n)|² + X(J+1)²/D².

As in [GridPen](GridPen.md), expand the rational wave on the four units modulo 12. For each of the four real characters χ the coefficients of 1/L(s,χ) are μχ. Regularity of the reciprocal at one and the contour check are given there. Apply [Ramachandra, (11) and Remark 5](https://doi.org/10.4064/aa-31-4-313-324) with B=12/5 and ε=1/300. For integer starts in [X,2X), the sum of squared normalized means for each character is

    ≪ X (exp(−λ) + X^0.34/J²).

The O(J) starts crossing the band edges cost O(J) since the signals are bounded. Both this and the leaf boundary term are absorbed. Hence E ≪ X exp(−λ). The estimate includes the root charge. No separate charge per depth is needed. The argument is independent of RH, GRH, the principal window and the desired hit estimate.

## A smaller sufficient budget

At j=0 let C be the sum of absolute root displacements. Let d=(|a|+|b|−|a+b|)/2 and B_k the sum of the largest K values of d at depth k, as in TurnCost. Define the scalar

    Q = (C² + Σ_{L≥h/8} w_k B_k²)/(K H),    w_k=2^floor(k/4).

Write E₀ for the same tree charge with only rotation zero. Then Q≤2E₀. Indeed there are at most 2K roots, d²≤R₀, B_k²≤K Σ_selected d² and w_k L≤H. The proved bound is thus Q ≪ X exp(−λ).

**Open sufficient estimate.** Q ≪ K would give p(h)h² ≪ N. To see this, C ≪ K√H and by weighted Cauchy the sum of retained B_k for k≥j is at most

    √(K H Q · 8 / 2^floor(j/4)),

because the reciprocal weights halve every four depths. Under the proposed estimate take j fixed sufficiently large for this to be ≤Kh/8. At smaller widths L<h/8 use the fact that the restricted signal is supported on odd sites. For all omitted dyadic widths L≥2 we have d≤L/2, and at L=1 adjacent sites cannot both be occupied, so d=0. The omitted cost is therefore ≤Kh/8 without changing the energy. The fixed early costs and C are O(Kh). Apply TurnCost (2), which controls a single walk and its disjoint reset steps. The same tail argument works for arbitrary signals supported on odd sites.

The earlier cubic test plus C ≪ Kh implies Q ≪ K since B_k ≪ Kh 2^(−k/6) and Σ 2^(k/4−k/3) converges. Q allows concentration within the selected cells. It also follows from the stronger E₀ ≪ K. Neither that stronger estimate nor the new sufficient estimate is established. At K of order X^(1/3), the gap between X exp(−λ) and K is still a power of X.

## Direction checks and finite evidence

Take X=h³ with h a sufficiently large power of two, so H=h² and D=h/8. Two controls use only odd sites and are not Möbius signals.

* In every complete sibling pair of D-leaves use floor(√D) positive unit steps on odd sites in the first leaf and the same number negative in the second, zero elsewhere. The walk has no hits. E₀ is of order X/D, yet only the finest retained depth pays, and Q ≪ K since B_k≤K√D and w_k D≤H.
* Inside the first H-root use odd-site unit steps, alternating sign on successive blocks of length h. Set all other steps to zero. The prefix stays between 0 and h/2 and has no hits. The h-width children give H/(2h) reversals of size h/2, all within the K selections. Thus B_k=H/4 and Q/K grows like h^(1/4). The hit target alone does not imply the proposed sufficient condition on general walks.

Run python tree239.py for the 16 exact cases. Complex norms are computed in the integer basis 1,exp(π i/3) after removing a common phase. Divide rankNumerator by KH for Q and each TimesH column by H. The code checks per-frequency telescoping, the node maxima, rank charge and both controls. At X=2097152 the actual and shuffled signals each have 26 hits. The rank numerators are 46291170 and 54860608 respectively. At X=262144 the actual numerator is higher than the shuffle. These comparisons do not establish an arithmetic advantage.

Eleven declarations on Nucleus check the complex split, finite tree recurrence, smoothing inequality, signed reversal, weighted and ranked inequalities, tail step and exponent margins. The application to the arithmetic tree, external input, asymptotic estimates and controls are hand work. Next test the weighted ranked budget directly by distinguishing persistent reversals from isolated large readings, keeping the coarse first moment explicit. Independent cancellation remains open.
