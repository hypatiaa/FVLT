# A reciprocal length bound and one triangular width

[HitLens](HitLens.md) · [PrimeWalk](PrimeWalk.md) · [HitStarts](HitStarts.md) · [ParentMix](ParentMix.md) · [Lean](GapMean.lean) · [Nucleus replay](GapMean.log) · [Integer audit](gap228.py) · [CSV](gap228.csv)

**Hand transfer using a named external theorem.** Write L=log X, h=ceil(cuberoot X). For the actual reset count p we obtain

    p h ≪ X exp(−L^(1/6)/2).

This replaces the factor 1/3 in the exponent in PrimeWalk by 1/2. With the additional assertion in Ramachandra's Remark 4, for some g>0 the bound becomes

    p h ≪ X exp(−(g/2)(L/log L)^(1/3)).

Already PrimeWalk was asymptotically stronger than arbitrary fixed logarithmic savings in the hit count. HitStarts supplied a different transfer and maximal test. The new bound still gives exponent 2/3 for p up to subpower factors, against the desired 1/3. No principal window, RH, GRH, random signs or assumed hit bound is used.

## Original steps and the external input

Use the actual μ restricted to integers prime to six in (X,floor(√3 X)], with N sites including zeros. Take integral X sufficiently large, J=floor(X^(1/4)), so 2J≤h. For each wholly contained length J block let A_i be its signed mean starting at i. Put E=Σ A_i². We use

    E ≪ X/R,   R=exp(L^(1/6)),

or separately R=exp(g(L/log L)^(1/3)) with Remark 4.

Source checked against [Ramachandra, Some problems of analytic number theory, Acta Arith. 31, pp. 315–316](https://doi.org/10.4064/aa-31-4-313-324), [scan, (8)–(11) and Remarks 4–5](https://matwbn.icm.edu.pl/ksiazki/aa/aa31/aa3142.pdf#page=2), SHA256 f4a3ee006211ffb885cc6a716a45e04d4a747e16ae7f3507ce27f19651d42fa0. Apply (8) with reciprocal zeta and extra factor 1/((1−2^(−s))(1−3^(−s))), whose coefficients are the indicator of 2,3-smooth numbers. This factor is absolutely convergent for positive real part and the product is regular near 1. Hence the small contour term vanishes. With B=12/5 and ε=1/48, φ'=3/16. Each integer start i corresponds to a disjoint unit interval [i−1,i) of real starts in [X,2X]. The mean square (11) divided by J² gives E ≪ X(1/R+X^(3/8)/J²). The second term in parentheses is O(X^(−1/8)), absorbed in either case. Remark 4 explicitly states the improvement to the exponential, without an explicit g. It is an additional external input, not a derivation here. No new zero-free region is claimed.

## The reciprocal cost

Use the consecutive visits of the original prefix walk to h times the integers as in HitLens. Keep only the gaps whose endpoint heights differ. Each corresponds to exactly one reset. The gap steps are disjoint, have signed sum ±h and length l≥h. All earlier returns to the same level are omitted. All prefix heights inside a gap lie between its two endpoint heights.

In each such gap take the first m=l−J starts. This deliberately omits the final legal start. Each of the J translates of these m steps omits exactly J steps from the gap, hence after orientation the sum of their block means lies in [h−J,h+J]. No mean crosses a boundary. The averaging shares one step over at most J blocks with coefficient 1/J. Let E_i be the sum of squares of the m means in gap i. Cauchy gives

    h² ≤ 4 m_i E_i,     Σ h²/m_i ≤ 4E,
    (p h)² ≤ 4 (Σ m_i)(Σ E_i) ≤ 4 N E.

This proves both displayed hit bounds. The same estimate gives number of gaps with m_i≤D at most 4DE/h². It also controls completed runs of length ≤D, since their crossing gaps are no longer. It requires neither a typical run length nor a favorable selection. The count alone does not recover the reciprocal estimate for a general walk. A single shortest gap costs much more per unit length than a long gap.

## One width with no scale summation

For each selected gap take the m_i means as a separate sequence v, extended by zero. For positive integer W set

    T_W(v) = (1/W) Σ_t (Σ_{t≤j<t+W} v_j)²
           = Σ_{j,k} (1−|j−k|/W)_+ v_j v_k.

All integer starts are included. Each ordered pair has exactly (W−|j−k|)_+ common starts. For a gap of m entries at most m+W−1 consecutive starts matter. Write T for the sum of these tests over gaps at W=h². There are no cross-gap products.

For m≤W the window sums add to W times the gap mass, so Cauchy gives T_W(v)≥(h−J)²/2≥h²/8. Gaps with m>W cost at most N in total hit energy by length. Conversely every contiguous subarray of v sums to a mean of J translated subinterval sums inside the same gap. The difference of any two prefix heights there is bounded by h. Thus T_W(v)≤(m+W)h²/W and

    p h² ≤ 8 T + N,       T ≤ N + p h².

In particular T=O(X) is **equivalent** to the hit target. This is a single positive test on selected arrays. The uncut whole-band test cannot replace it by simple monotonicity since terms across the omitted boundaries have both signs. With the pen exp(π i s j), T_W(v) is also the average over s in [0,2] of the squared pen magnitude times |Σ_{d=0}^{W−1}exp(π i s d)|²/W by character orthogonality. Use one transform per gap or retain gap identity in separate coordinates.

## Which signed pairs can be discarded

For any symmetric mask with absolute weights at most one and at most K entries per row, the absolute product charge is at most K E by 2|uv|≤u²+v². This applies to triangular weights, selected gaps and arbitrary geometry-dependent masks. In particular all distances ≤floor R, including the diagonal, cost O(X) independently. At floor √R they cost O(X/√R). The remaining signed sum over greater distances at W=h² needs only an upper bound O(X), and that bound is again equivalent to the target. This separation is in start indices of the smoothed readings. R is asymptotically smaller than J. Overlapping averages are not disjoint raw site pairs and supply no fresh matching capacity.

## Prime growth and compensation

Split every block mean into three components from prime sites, squarefree semiprimes and higher supported Ω. The first two have signs − and + from prime growth. The third retains both signs. For any W, let D be the sum of the three separate triangular energies, and M the signed cross terms, counting both orders. Then T_W=D+M≥0. Equivalently apply the original Fourier pen to all components before squaring. All sites are assigned once, regardless of the prime chosen as parent.

For the **full uncut band**, T_W≤W E by Cauchy and summing the W occurrences of each entry. For W≤N the prime component alone gives D ≫ W X/L². Indeed the global prime number theorem gives order X/L primes, losing at most 2J at the boundaries. Each interior prime contributes total block weight −1. Apply Cauchy to their W-window sums over at most 2N starts, whose total magnitude is ≫ WX/L. Thus uniformly for these W,

    0 ≤ 1 + M/D ≪ L²/R.

This is a quantitative relative estimate. In the selected arrays we retain T_W≤W E, but the prime lower bound is not assumed there. At W=h² even W E can exceed the linear budget by a power. Neither the proportion nor the full-band test closes the question.

## Audit and reproducibility

Lean checks trimming, the box mean, Cauchy transfers, the short-gap tail, nearby charge inequalities, triangular scalar inequalities, the two directions at one width and the algebra of compensation. The identification of visits, analytic inputs, triangular expansion, Fourier interpretation and asymptotic applications are hand work. No proof of the final Möbius estimate is claimed.

Run python gap228.py > gap228.csv with NumPy. The integer audit checks resets versus consecutive visits, block sums, selected and global costs, direct small pair expansions, triangle weights, scaling and both single-width inequalities. Divide columns globalSq through mixed by den=J², and the six after triDen by triDen=J²(D+1), where the CSV parameter D is maximum lag and W=D+1. The global array includes all legal blocks. The control signs are permuted or sorted on the same support with the original Ω categories kept. Their reset intervals are recomputed.

At X=1000000, h=100, J=31, W=10000 the actual selected ratio T/D (here D is within-family energy) is 1488591798392/447862999949056 ≈0.003324. The permutation gives 1400428162742/832757956074 ≈1.682, despite similar hit counts 26 and 25. Absolute sizes of the separate energies differ substantially. A small relative remainder does not by itself imply a smaller hit count. Next test whether the selected triangular energy admits a direct estimate from the raw shifted Möbius products after subtracting the exact crossing-boundary terms.
