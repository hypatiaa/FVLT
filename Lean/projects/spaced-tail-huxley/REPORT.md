# The sixth-power count and the equal-length mixed moment

Lean proves the one-polynomial count `uniform_spaced_tail` for every character modulo 12. Substituting it for each of the three polynomials proves `equal_mixed_moment` when their lengths are all $N=X^{1/3}$. The latter theorem retains the high-frequency hypothesis (3.7) on the third polynomial. [Final declarations](CloseTail.lean)

## What is counted

Fix a nonnegative integer $d$, a real $N\ge1$, and complex coefficients with $|a_n|\le\tau(n)^d$ on $N<n\le2N$. Form the actual critical-line polynomial

$$
F_\chi(t)=\sum_{N<n\le2N}\frac{\chi(n)a_n}{n^{1/2+it}}.
$$

Let $R$ be the cardinality of any finite set of observation times at least one unit apart where $W\le |t|\le T$ and $|F_\chi(t)|\ge U=2^j$, with $j\ge0$, $0<Q\le T\le QW^4$. The proved bound is

$$
R\le P\left(\frac{N}{U^2}+T\min\!\left\{\frac{1}{U^2},\frac{N}{U^6}\right\}\right).
$$

One absolute kernel constant $C\ge1$ works for every coefficient sequence, character, and length. Here $G=(1+\log(2N))^{2^{2d}}$, $H(T)=2(1+\log(\lfloor2T\rfloor+1))$, and $P=16(CG)^3 H(QW^4)$. Thus the cost is polylogarithmic for fixed divisor exponent. The classical large-values theorem keeps a sharper dependence on the actual coefficient mass in its ordinary term. The common prefactor above suffices for this mixed moment. [Coefficient mass](Mass.lean) · [Published classical count, §3.1, Lemma 1](https://doi.org/10.1007/s00039-021-00557-5)

## Where the sixth power comes from

1. Align the phases at the observation times. Cauchy–Schwarz bounds $(RU)^2$ by the coefficient mass times a double sum of absolute logarithmic kernels $K_N(t-s)=\sum_{N<n\le2N}n^{i(t-s)}$. The character goes into the coefficients, so the same kernel works for all four twists. [Gram inequality](Gram.lean) · [Exact dyadic endpoints](DyadicKernel.lean)
2. At short distances the kernel is bounded by $CN/(1+|t-s|)$. At all distances there is one additional term $C\sqrt{|t-s|}$. These two estimates use Salt’s Kusmin–Landau and van der Corput proofs. The real-length endpoint can add one integer beyond the integer dyadic block. The transfer proof covers that term. [Kernel proof and upstream credit](KERNEL_REPLAY.md)
3. Unit spacing makes the reciprocal-distance row sum at most $H(T)$. In a cell of width $D=(U^2/(2CG))^2$, the square-root term consumes at most half of the left-hand side after the Gram inequality. This bounds the number in one cell by $2CGNH(T)/U^2$. Covering the observations costs at most $1+2T/D$ cells. The $U^{-4}$ from the cell count combines with $U^{-2}$ inside each cell to give the sixth power. A second partition of width $N/2$ gives the ordinary alternative. [Separated rows and partition](Localization.lean) · [Both counts](Sixth.lean)

## What this buys in the atlas

The two time terms exchange roles at $U=N^{1/4}$. In the equal-length product, their worst cost per dyadic level is proportional to $TN^{1/4}$. At $T=Q\le X^{247/600}$ this costs at most $X^{297/600}$. That pays for the earlier $X^{47/600}$ deficit, including the allowed $W^{1/3}$ cost. The other contribution uses (3.7) and already has the required scale. Integrating the spaced counts over grid shifts yields the actual continuous integral.

For $1\le W\le X^{1/40000}$, the final bound on the integral of $|F_\chi A_\chi V_\chi|$ over $W\le |t|\le T$ is

$$
\bigl[2+3JP(4K+8)\bigr]\,\frac{T}{Q}\frac{\sqrt X}{W^{1/3}},
\qquad
J=\left\lceil(d+1)\frac{\log(2N)}{\log 2}\right\rceil .
$$

Here the remaining high-frequency premise is precisely $|V_\chi(t)|\le K\sqrt{N}/W^{1/3}$ on $W\le |t|\le QW^4$ for every character modulo 12. The full lower-edge application also needs the other admissible length triples and the passage from the Möbius coefficients to the required product families. The denominator-band square-root estimate remains open. [Project definitions](predecessors/Trilinear12.lean) · [Equal-length integration](predecessors/GridMixed.lean) · [Matomäki, Shao, Tao, and Teräväinen, Lemma 3.5(i)](https://arxiv.org/pdf/2204.03754)

## Verification

The project targets Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The logarithmic kernel uses seven upstream Salt modules at `763c222045e7b519ad0c35e042a9cbedb57584e0`. Original notices, the Apache 2.0 license, and source hashes accompany those modules. [Upstream Salt](https://github.com/jyh/salt/tree/763c222045e7b519ad0c35e042a9cbedb57584e0/Salt/ExpSum) · [Replay instructions and required historical inputs](REPLAY.md) · [Full Nucleus replay](NUCLEUS_REPLAY.log) · [Kernel-only replay](KERNEL_NUCLEUS_REPLAY.log)
