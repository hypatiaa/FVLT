# Six edges and the single legal pairing

[PairCover](PairCover.md) · [PairCut](PairCut.md) · [PairRows](PairRows.md) · [PrimeLift](PrimeLift.md) · [Lean](PairSix.lean) · [Nucleus replay](PairSix.log) · [Integer experiment](six216.py) · [Table](six216.csv)

**Hand result.** In the fourth moment test we can require every one of the six pairwise gcds of four distinct sites to have no prime above the following cutoff.

| Window | Exclude common primes above |
|---|---|
| 1 ≤ H ≤ √X | H^(5/6) |
| √X < H ≤ X^(2/3) | √H |

This is a comparison of running maxima. The uniform signed estimate on the surviving quadruples remains open. The new direct estimate concerns the part with exactly one legal pairing. No independent growth bound for the total is claimed.

## Definitions

Use the [PairCover](PairCover.md) real windows (y,y+H], measure dy/X on X≤y≤√3 X−H, 2≤X≤Y, H as above. Sites are squarefree integers coprime to six, with f(x)=μ(x). Write S=Σ f(x), N for the site count and B=max(1,sup ||S||₄/√H) through Y. Use brackets for integration. For fixed β in [1/2,1) two distinct sites conflict if their gcd has a prime above H^β. Split the signed ordered sum D over four distinct sites into F_j according to how many of the three perfect matchings avoid conflicts on both edges, j=0,1,2,3. Thus F₃ has no conflicts. Let P be the signed sum with one prescribed matching legal. By permutation of the four positions,

    3P = F₁ + 2F₂ + 3F₃,      F₃ = 3P − 2D + 2F₀ + F₁.

This is an identity of correlations. Each ordered tuple is classified once. Neither the three permutations nor the six pairs confer additional physical matching capacity.

## A saving for exactly one legal pairing

For 2≤H≤X^(2/3) put L=log(2H), R=H^(1−β). We prove

    ⟨|F₁|⟩ ≪ B³ H^(5/2−β)/L + B⁴ H^(2−β)/L
              + ⟨3|F₀|⟩
            ≪ B⁴ H^(5/2−β)/L.

All constants may depend on β. The blocked term F₀ is covered by PairCover. Write b_i for the indicator that matching i is blocked. The single-legal indicator is Σ_{i<j} b_i b_j − 3 b₁b₂b₃. Expanding each b as the sum of its two edge bits minus their product gives 12 wedges with free fourth site, minus 12 paths on four vertices, plus three four-cycles, then minus three times the blocked indicator. Extra edges are allowed. The terms are evaluated on distinct sites.

Use m(x),d(x),g(x) for qualifying factors up to H, conflict degree and signed neighbor sum. Write C_p for a prime clique, s_p for its signed sum, T_p=H/p. Recall the estimates of PairCover and PairRows for every fixed nonnegative integer k and finite t≥1,

    d(x) ≤ 2R m(x),    ||s_p||₄ ≪ B √T_p,
    ||Σ_{x in C_p} (1+m(x))^k||_t ≪ T_p,
    ||Σ_x d(x)(1+m(x))^k||_t ≪ H^(2−β)/L.

A useful consequence, for k=0,1, is

    ||Σ_x (1+m(x))^k g(x)²||_{4/3} ≪ B² H^(2−β)/L.

Indeed each neighbor has a unique common prime, so g(x)²≤m(x) Σ_{p|x} (|s_p|+1)² over qualifying p. Use Hölder with exponents 4 and 2 for the marked count and the squared sum, then Σ T_p² ≪ H^(2−β)/L.

**Wedge.** With center x the two distinct neighbors give g(x)²−d(x). Summing the free sign gives S with at most three excluded signs for each assignment. Thus the absolute cost per window is at most |S| Σ(g²+d)+3Σ d². Integrate by Hölder and use Σ d²≤2R Σ dm. This gives O(B³ H^(5/2−β)/L + H^(3−2β)/L).

**Path.** Fix the central ordered edge x,z. Sum both end signs, excluding z and x respectively. Removing coinciding ends costs at most min(d(x),d(z)). Using twice the product bound by squares, the total is O(Σ d(g²+1+d)). The weighted estimate above bounds its integral by O(B² H^(3−2β)/L).

**Cycle.** Four sites in one clique contribute the signed distinct fourth polynomial summed over primes, O(B⁴ Σ T_p²) after integration. In every other cycle at least one opposite pair has both connecting paths changing labels. Indeed, failure for both opposite pairs gives two monochromatic two-edge paths with adjacent centers. They share an edge, forcing one label on all four sites. Choose such an opposite pair x,z. The number c(x,z) of intermediate vertices with two different labels is ≤m(x)m(z) by unique intersection of two cliques. Therefore

    Σ_{x≠z} c(x,z)² ≤ Σ_y (Σ_{x adjacent to y} m(x))²
       ≤ Σ_y d(y) Σ_{x adjacent to y} m(x)²
       ≤ 2R Σ_{y~x} m(y)m(x)² ≪ R Σ_x d(x)m(x)³.

The first inequality uses c²≤c m(x)m(z) and then relaxes the inner constraints. Sum ordered edges and symmetrize for the last step. The integral is again O(H^(3−2β)/L). Since 3−2β≤5/2−β, these estimates prove the saving.

## Why the cutoff can move

Let E=max(1,sup ⟨F₃⟩/H²) through Y using the table. Then E ≍ B⁴ with absolute constants. No absolute value is placed on the signed average. Write G for the admissible pair sum of PairCut. That proof gives

    |⟨P⟩−||G||₂²| ≪ B²H²,      ||G||₂ ≪ B²H.

Here the common-prime label is unique, so S²=G+J+Σ s_p² with |J|≪H. The distinct fourth polynomial and the two small pairing classes give E≪B⁴. Bounded H costs an absolute constant.

First restrict both maxima to H≤√X, denoting these by B_s,E_s. Suppose B_s⁴/E_s diverges along some cutoffs. Take near maximizers for B_s, so H,B_s tend to infinity. All child bounds above use B_s in this range since dividing both H and X by d≥1 preserves the width condition. Normalize by B_s⁴ H². Then ⟨D⟩ tends to one and ⟨F₀⟩,⟨F₁⟩ tend to zero in these units. Along a subsequence let u be the limit of ||G||₂/(B_s² H). The identity for F₃ forces 3u²−2≤0. Conversely, by the p-free child bound, the error of at most one per prime and partial summation as in PairCut,

    1 ≤ u + limsup Σ_{H^(5/6)<p≤H} 1/p = u + log(6/5).

In detail ||s_p||₄≤ B_s √(H/p)+1 for large X, and the +1 is uniformly at most 1/B_s of the leading bound. The norm inequality uses the triangle inequality on S². Since log(6/5)<0.183, we have 3u²−2≥0.002467, a contradiction. Therefore B_s⁴ ≪ E_s.

Next if B⁴/E diverges, B_s/B tends to zero. Near maximizers must now have H>√X. For every p>√H we have H²≤Xp because H³≤X². Hence H/p≤√(X/p). The same row bound uses B_s instead of B, and the reciprocal prime sum is bounded. Thus ||Σ s_p²||₂/(B²H) tends to zero. This time u=1 and the normalized ⟨F₃⟩ tends to one, again a contradiction. This proves the comparison.

The small-width coefficient is a limiting margin, not a finite fraction of the tuples. A uniform E estimate would imply the HitGrid fourth moment and hence its disjoint hit budget. The argument assumes no such estimate, principal window, RH, GRH or random statistics. It does not establish a uniform bound on W(g). In particular the missing arithmetic task is a signed average on four sites mutually avoiding large common factors. A next test is the signed prime-generation recurrence for those four sites with the coprimality masks kept on all six edges.

## Verification

Lean and leanchecker on Nucleus check the two finite indicator identities, inversion, wedge and edge algebra, child width, log bound, margin and limiting contradiction from their stated inputs. The analytic estimates, graph summations and running comparison are hand proofs. Run python six216.py > six216.csv. The script enumerates unordered four-sets weighted by 24 and compares the result with the independent row-square computation of P. Shuffled and sorted signs retain support and total. The last width-120 example was chosen for an active 5/6 cutoff. At X=25427 the sites 25429 and 25547 share prime 59. F₂ is −384 on actual signs and +384 after shuffling. These are single-window diagnostics.
