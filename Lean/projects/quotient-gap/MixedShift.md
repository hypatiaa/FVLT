# Short intervals for the mixed Möbius term

**Hand estimate using unconditional external results.** On the full initial population, uniformly over admissible disjoint removals and physical phase translations,

    Σ_pairs |B(δ_a−δ_b, f)| ≪ n (log n)^(149/150),
    |W(g)−W(f)| ≪ n (log n)^(149/150).

Here f is the full function F(k) = μ(k) 1[(k,6)=1] restricted to n < k ≤ √3 n. The survivors are g and p = f−g consists of the removed opposite pairs. B is the symmetric product form and W(x) = B(x,x). At zero translation its kernel is 1 + 1[3n² < 2ab ≤ 4n²]. The translated version uses [physical log phases](PhysicalFold.md). At every dyadic h an anchor has span at most 2h to its partner and the anchors of that width are separated by more than h. The [refresh construction](GapRefresh.md) also gives this spacing jointly for widths at least h, used in the second estimate.

This improves the O(n log n) change estimate on the full input. It neither bounds W(f) nor removes the last logarithmic factor. No original bound, principal window, RH or GRH is assumed. The initial full input is essential. The method cannot apply the multiplicative theorem directly to g or to an arbitrary preselected subset.

## A deterministic transfer that permits adaptive pairs

At scale h orient each difference to make its measured sum nonnegative. Denote the resulting sum of absolute pair readings by T_h and the number of pairs by m_h. Write d_h(k) for the sum of the oriented kernel differences at k. Constants drop out. For fixed k each crossing requires the anchor within 2h of a boundary. At most four anchors fit there and there are at most two boundaries by the [removed-square argument](RemovedBand.md). Thus |d_h(k)| ≤ 8 even with the orientations chosen after seeing the data.

As k varies, each endpoint gives one interval mask clipped to the site band. The physical phase span is less than four, the gap between successive copies of the mask. Half endpoints are handled by averaging open and closed intervals. Replacing F(k) by F(k+t) in a single interval sum costs at most 2t by moving the two prefix endpoints. A pair costs at most 4t. Keep all coefficients frozen while translating the unrestricted F. For 1 ≤ H ≤ n put

    A_H(k) = (1/H) Σ_{0≤t<H} F(k+t),    L_H = Σ_{n<k≤√3 n} |A_H(k)|.

Averaging before taking the overlap bound gives

    T_h ≤ 8 L_H + 2 m_h (H−1).

In particular exceptional short intervals can neither be sampled repeatedly by arbitrary orientation nor assumed absent. Each contributes to L_H once per scale with a bounded multiplier. The same removed endpoint never belongs to a second pair.

## Quantitative input and sum

Use H = floor(√h) and X = n. Since m_h ≤ 1+n/h ≤ 2n/h, the total endpoint allowance is O(n) by geometric summation. The bounded number of scales below any fixed H cutoff cost O(n). For all larger H the following inputs concern F on all positive integers.

* The full dyadic mean is O(1/log n). For example use the [unconditional explicit Mertens estimates in arXiv:2208.06141](https://arxiv.org/abs/2208.06141). The restricted summatory function equals Σ_d Mertens(x/d) over d = 2^a 3^b ≤ x by convolution. For d ≤ √x use the classical decay and Σ 1/d ≤ 3. For larger d the trivial estimate costs at most O(√x log² x).
* Apply [Matomäki and Radziwiłł, Multiplicative functions in short intervals, Theorem 1, pages 1–2](https://arxiv.org/pdf/1501.04585#page=1) to the real multiplicative function F bounded by one. For ℓ = log H and L = log n the short average differs from its full dyadic mean by O(δ + log ℓ/ℓ) except on a fraction

      ≪ ℓ^(1/3) δ^(−2) H^(−δ/25) + δ^(−2) L^(−1/50)

  of starts in [n,2n]. The inclusive endpoint convention changes averages by O(1/H + 1/n). Our starts lie in this interval.

Choose δ = L^(−1/150) + 100 log ℓ/ℓ for sufficiently large H. The second exceptional term is at most L^(−1/150). In the first, H^(−δ/25) ≤ ℓ^(−4) and δ^(−2) ≤ ℓ², giving at most ℓ^(−5/3). Bound bad averages by one. It follows that

    L_H ≪ n (L^(−1/150) + log ℓ/ℓ).

At h = 2^j we have ℓ comparable to j. Summing the first term over O(L) widths gives O(n L^(149/150)), and the second gives O(n (log L)²). This proves the first estimate. Finally

    W(g)−W(f) = W(p) − 2 B(p,f).

The removed square costs at most 96n by the previous hand theorem. This proves the second estimate. It holds also for any probability average of translates, and up to a factor two for the difference of two such averages. This covers consecutive bands defined by the physical dyadic folds. It does not assert cancellation among the individual absolute band values.

## Exact checks at zero shift

| n | Pairs | B(p,f) | Sum of absolute pair readings | W(p) | W(f) | W(g) |
|---:|---:|---:|---:|---:|---:|---:|
| 900 | 55 | 2 | 40 | 4 | 254 | 254 |
| 2045 | 146 | −12 | 138 | 0 | 159 | 183 |
| 4096 | 280 | 15 | 241 | 39 | −73 | −64 |
| 200000 | 13621 | −483 | 12173 | −229 | −4276 | −3539 |

The [script](shift79_check.py) verifies the exact overlap, endpoint allowance, moving averages beyond the band and reconstruction for each tested width. The [table](shift79.csv) includes the oriented and original signed readings separately. These tests do not estimate the asymptotic constant.

[Lean](MixedShift.lean) and [Nucleus replay](MixedShift.log) verify interval algebra, the finite shift average, overlap and width summation inequalities and conditional transfer. The geometric instantiation, external theorems and analytic summation are hand arguments. A summable bound for L_H/n over the chosen widths would suffice for a linear change estimate. Even then the full initial form would need independent control.
