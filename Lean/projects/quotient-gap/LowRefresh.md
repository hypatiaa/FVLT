# How much can disjoint refreshes change the low frequencies?

**Hand theorem.** Let f(x) = μ(x) 1[(x,6)=1] on n < x ≤ √3 n. Let p be any union of the disjoint opposite pairs from [gap refresh](GapRefresh.md), and g = f−p. Use the [physical frequencies](SharpPhase.md) in turns,

    t_x = (4 log(x/n) − log 3)/(6 log(16/9)),
    F_k = Σ_x f(x) exp(2πi k t_x),

with P_k and G_k defined likewise. For fixed 0 < ε < 2/3 put K = floor(n^(2/3−ε)). For every fixed A > 0,

    Σ_{1≤k≤K} |G_k²−F_k²|/k ≪_{ε,A} n / (log n)^A.

This is absolute control of the perturbation, uniform in the chosen pairs. It passes to arbitrary subsets of the low modes and all translations. It gives no such estimate for the original squares themselves. No bound on W, principal window, RH or GRH is assumed.

## Transfer from moving arithmetic intervals to log phases

Write L = log n. Use [Matomäki, Radziwiłł, Shao, Tao and Teräväinen, Higher uniformity of arithmetic functions in short intervals II, Theorem 3.1(i), p. 26](https://arxiv.org/pdf/2411.05770#page=26) with X = n and T = 0. Their [starred sum, p. 3](https://arxiv.org/pdf/2411.05770#page=3) takes the supremum over arithmetic progressions contained in the interval. For H = n/K and any fixed B > 0 the bound H L^(−B) applies to each progression inside (x,x+H] outside starts of measure O(n L^(−B)) in [n,2n]. Indeed H ≥ n^(1/3+ε), so one can use a smaller positive margin in the source theorem.

Put w = 1/(4K). On the unit circle take U(t) = w⁻¹ Σ f(x) over t < t_x ≤ t+w, interpreted periodically. Unwrap the occupied interval of length less than 2/3. The relevant starts lie between t_n−w and t_{√3 n} for sufficiently large n.

* On the left fringe of length w, the trivial bound is O(n) after normalization, by spacing. Its squared integral is O(n²/K).
* Elsewhere write t = t_x for a real start x in [n,√3 n]. The inverse phase derivative is at most 2n throughout this interval. After clipping at √3 n the contributing integers are in (x,x+2nw], hence inside (x,x+H]. The two classes 1 and 5 modulo six in that clipped interval are themselves progressions. Thus |U(t)| ≤ 2H L^(−B)/w = 8n L^(−B) on good starts. The exceptional set in phase has measure O(L^(−B)) since dt/dx ≪ 1/n. Use O(n) there.

Parseval now gives a low-frequency bound. The box multiplier has magnitude |sin(πkw)/(πkw)| ≥ 1/2 for |k| ≤ K. Consequently

    A_K = Σ_{k=1}^K |F_k|² ≤ 4 ∫ |U|² ≪_{ε,B} n² L^(−B).

The estimate uses one common exceptional set for the two residue classes and all clipped lengths. It never treats the survivors as a multiplicative function.

## Pair endpoints and the change of square

Let R be the cumulative signed weight of p on the unwrapped phase interval and zero elsewhere in a period. It returns to zero because P_0 = 0. By [anchor spacing](RemovedBand.md) at most four arcs per dyadic width cross a cut. Thus |R| ≪ L even for adaptively selected pairs. Integration by parts and Parseval as in [ShiftMean](ShiftMean.md) give

    B_K = Σ_{k=1}^K |P_k/k|² ≤ 4π² ∫ |R|² ≪ L².

No endpoint enters a second pair. The two spectra share an exact identity G_k²−F_k² = −2F_k P_k + P_k². With a_k = |F_k| and b_k = |P_k|/k, the absolute change divided by k is at most 2a_k b_k + k b_k². Its sum is bounded by

    2√(A_K B_K) + K B_K,
    or by A_K/t + (t+K) B_K for any t > 0.

Take t = n L^(−A−3) and B = 2A+4. Both terms in the second estimate are O(n L^(−A)), proving the claim.

## What remains for the physical form

Use the sign pattern χ = (0,1,1,0,−1,−1) repeated modulo six. Put M = Σf = Σg. With D active survivors, the [sharp cutoff](SharpPhase.md) now gives

    W(g) = 4M²/3 + (√3/π) Σ_{1≤k≤K} χ(k) Re(F_k²)/k
                 + (√3/π) Σ_{K<k≤n} χ(k) Re(G_k²)/k + error,
    |error| ≤ 3D + O_{ε,A}(n L^(−A)).

A normalized dyadic fold simply keeps multiples of its size. The same replacement works across those folds, and the [late-fold estimate](LateFold.md) can separately remove the deepest centered tail for a linear allowance. The index k here is an ordinary harmonic, distinct from both fold size and removal width.

The estimate isolates where refreshes can matter at linear scale. A proof still needs joint control of the original low modes, the constant and the remaining higher frequencies. Even the k = 1 term in isolation is not shown here to be O(n).

## Reproduction

The [script](low85_check.py) uses K = floor(√n), verifies disjoint endpoints and the exact forms using integer arithmetic, and checks the finite inequalities numerically. The [table](low85.csv) reports the unsigned change before the window multiplier and the signed change after it.

| n | K | Pairs | Absolute change | Cauchy bound | Signed change at zero |
|---:|---:|---:|---:|---:|---:|
| 900 | 30 | 55 | 234.906 | 344.537 | +11.328 |
| 4096 | 64 | 280 | 438.132 | 601.753 | +18.515 |
| 50000 | 223 | 3499 | 1425.414 | 1906.610 | −2.752 |

At 900 both exact full forms equal 254 while their low polynomials differ. The data alone yield no rate. [Lean](LowRefresh.lean) and [Nucleus replay](LowRefresh.log) cover the conditional finite inequalities including the scaled product split. The external theorem, change of variables, Fourier analysis and asymptotics are hand arguments.
