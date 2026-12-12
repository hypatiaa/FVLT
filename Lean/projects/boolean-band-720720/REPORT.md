# What survives the Boolean cube at 720720

The fixed 720720 cube cannot cancel any signs **inside a clipped core**. Lean proves this at every cutoff for the actual Möbius weights. The small face totals in the Nucleus census come from combining opposite signs across different cores. That aggregate cancellation remains the missing estimate.

## The active cube and its clipping rule

The squarefree prime axes of 720720 are \(2,3,5,7,11,13\). The coprime-six restriction fixes the 2 and 3 axes at zero. The remaining squarefree wheel is \(B=5005=5\cdot7\cdot11\cdot13\). Every active denominator has a unique form \(n=md\), with \(d\mid B\), \((m,6B)=1\), and \(\mu(m)\ne0\). The sign is \(\mu(m)(-1)^{\omega(d)}\). The dyadic band keeps a vertex precisely when \(X/(2d)<m\le X/d\).

| Rank | Possible \(d\) | Sign relative to \(\mu(m)\) |
|---:|---|---:|
| 0 | 1 | + |
| 1 | 5, 7, 11, 13 | − |
| 2 | 35, 55, 65, 77, 91, 143 | + |
| 3 | 385, 455, 715, 1001 | − |
| 4 | 5005 | + |

The largest entry of each rank, doubled, is smaller than the smallest of the next rank. The four comparisons are \(2<5\), \(26<35\), \(286<385\), and \(2002<5005\). Therefore every surviving vertex at one fixed \(m\) has the same rank at every cutoff. All occupied faces of that core have a single sign, regardless of whether the face is an edge, square, cube, or the full four-dimensional cube. Lean proves the signs by multiplying the prime Möbius values and checks that the absolute signed sum on **any** clipped face equals its surviving vertex count. [Lean declarations](ClippedFaces.lean) · [Lean replay](NUCLEUS_LEAN_REPLAY.txt)

## Kashiwara colors

Each prime is an independent two-vertex \(A_1\) crystal color. The \(f_i\) operator moves from an absent prime to a present prime, multiplying the divisor by \(p_i\). It raises the divisor rank by one, lowers the corresponding crystal weight from \(+1\) to \(-1\), and flips the Möbius sign. The \(e_i\) operator reverses that step. Lean checks these identities and proves that the clipped set retains no complete color edge. The rank-separation result above also rules out opposite signs across nonadjacent vertices of one clipped core. This is the product for four independent \(A_1\) colors. The pinned PhysLib checkout was searched for Kashiwara operators; the crystal-graph material found there concerns bonds in condensed matter. The finite prime crystal is defined in this package. [Lean crystal and edge obstruction](PrimeCrystal.lean) · [Crystal conventions](https://doc.sagemath.org/html/en/thematic_tutorials/lie/crystals.html)

For example, take the prime core \(m=60013\) at \(X=720720\) on the cube with axes \(7,11,13\) and the 5-bit off. The denominators \(7m=420091\) and \(11m=660143\) lie in the band, while \(13m=780169\) is above it. The retained vertices 7 and 11 have the same rank and both contribute \(+1\), since \(\mu(m)=-1\).

## Exact arithmetic census

The sieve computes the actual \(\mu(n)\) independently of the cube decomposition. At each tested cutoff it compares the original signed total to the sum of the 16 signed vertex rows. The landmark census splits the cofactor line at \(\lfloor X/(2d)\rfloor\) and \(\lfloor X/d\rfloor\), so each interval sees a constant set of clipped vertices. It counts positive, negative, and balanced occupied core-faces and reconstructs every aggregate face. The scan tests all 16 choices of contracted axes at every cutoff in the two exhaustive windows.

The square below contracts \(\{7,11\}\), leaving four faces indexed by the fixed part \(e\in\{1,5,13,65\}\). The cube contracts \(\{7,11,13\}\), leaving \(e=1,5\). A face total in this table includes the sign of the fixed part, so the oriented totals sum directly to \(V(X)\).

| Cutoff | Square face totals in order \(1,5,13,65\) | Cube face totals in order \(1,5\) | \(V(X)\) |
|---:|---|---|---:|
| 720,720 | −109, 154, 115, −71 | 6, 83 | 89 |
| 73,791,943 | −2,543, 78, 24, −298 | −2,519, −220 | −2,739 |
| 500,000,000 | −268, 317, −19, −507 | −287, −190 | −477 |

For the full four-axis cube at 720720, there are 46,743 positive cores and 46,908 negative cores after assigning the retained face sign. Some contribute multiple vertices. Together they contribute absolute mass 109,533 and signed total 89. The occupied faces that cancel to zero in the aggregate do so across cores, even though each occupied individual core-face has one sign.

| Cutoff | Absolute mass before combining cores | Square budget after combining cores | Cube budget after combining cores | \(\lfloor\sqrt X\rfloor\) |
|---:|---:|---:|---:|---:|
| 720,720 | 109,533 | 449 | 89 | 848 |
| 2,000,000 | 303,976 | 822 | 350 | 1,414 |
| 10,000,000 | 1,519,840 | 1,050 | 708 | 3,162 |
| 73,791,943 | 11,215,059 | 2,943 | 2,739 | 8,590 |
| 100,000,000 | 15,198,162 | 1,858 | 726 | 10,000 |
| 259,573,633 | 39,450,432 | 3,304 | 1,312 | 16,111 |
| 500,000,000 | 75,990,939 | 1,111 | 477 | 22,360 |

The chosen square and cube clear the unit square-root budget at every one of the **1,279,281** cutoffs from 720720 through 2 million and every one of the **9,547,662** cutoffs in the saved excursion. The square’s worst ratios are \(722/\sqrt{779365}\approx0.818\) and \(3331/\sqrt{72368269}\approx0.392\). Its four aggregate faces are all nonzero throughout the first window, and two to four are nonzero in the excursion. The cube has one or two nonzero aggregate faces throughout both windows. The uncontracted 16-face budget fails the unit square-root test everywhere in both windows. The larger cutoffs are checkpoints. [Exact native census](NUCLEUS_CENSUS.txt)

## Exact point where the uniform estimate stalls

Summing absolute values core by core counts every active denominator, with no saving. Indeed \(\mu^2(n)=\sum_{j^2\mid n}\mu(j)\). Summing over \((n,6)=1\), the inner coprime count is \(t/3+O(1)\); the resulting density is

\[
\frac13\prod_{p\ge5}(1-p^{-2})=\frac{3}{\pi^2}.
\]

Truncating at \(j\le\sqrt X\) costs \(O(\sqrt X)\) from the inner errors and the inverse-square tail. Thus the absolute mass on the dyadic band is \(3X/(2\pi^2)+O(\sqrt X)\). This proves that a proof based on first taking absolute values on the separate cores cannot give the small-loss square-root bound on this wheel.

Combining different cores before taking absolute values gives a different object. For contracted axes with product \(R\mid B\) and remaining wheel \(C=B/R\), the exact aggregated face at \(e\mid C\) is \(\mu(e)V_C(X/e)\), where

\[
V_C(t)=\sum_{t/2<n\le t,\ (n,6C)=1}\mu(n).
\]

This follows by writing \(n=rm\) with \(r\mid R\), keeping \(\mu(r)\mu(m)\) and the same cutoff. For the square, \(C=65\); for the cube, \(C=5\). The cube’s exact budget is \(|V_5(X)|+|V_5(\lfloor X/5\rfloor)|\) and its signed total is \(V_5(X)-V_5(\lfloor X/5\rfloor)\). Lean now checks both equalities and the uniform equivalence. The triangle inequality gives one direction. In the other, use \(V_5(X)=V(X)+V_5(\lfloor X/5\rfloor)\) and strong induction. Scaling by \(\lfloor X/5\rfloor\) cuts the square-root scale with exponent loss by at least half, giving a cube budget bound with constant at most three times the band constant. The missing step is signed cancellation across the actual different cores. Both replays and the reduction use no RH or GRH assumption. [Aggregate Lean identities and equivalence](AggregateFaces.lean)

## Nous Research attribution

Nous Research’s Hermes paper constructs a **signed dual witness on a Boolean cube**. It chooses Hamming layers at zero and shifted-square nodes \(1+16j^2\), assigns barycentric weights with exact vanishing moments, and distributes each weight uniformly inside its layer. This makes its low-degree Walsh coefficients vanish and feeds its matrix bound. This is a designed signed witness. In the arithmetic test here the dyadic window admits one layer at each fixed core, with its weights fixed by arithmetic. The witness construction supplies no cross-core cancellation estimate for these clips. [Nous Research, §5](https://hexagonmath.org/pdf/2612.01007v1#page=9) · [Pinned Lean sources](https://github.com/NousResearch/math-and-science/tree/4b8b4f146622a6a6f1438a64589c05ccb72d5380/post_seth_attention_spread_barrier/lean)

Run \(\texttt{python -B replay.py}\) and \(\texttt{python -B replay\_lean.py}\) to reproduce both checks on Nucleus. The scan log records the compiler and source hash. Each `face` row gives cutoff, contraction mask, fixed divisor, signed total, number of nonzero core-faces, number of balanced occupied core-faces, positive and negative core-face counts, and absolute mass before aggregation. The contraction mask bit order is 5, 7, 11, 13.
