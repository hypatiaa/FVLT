# Mean values for the product and companion

[Lean](LogMean.lean) · [Kernel replay](LogMean.log) · [Finite diagnostic](mean101_check.py) · [Data](mean101.csv)

**LogMean.actual** discharges the two mean-value hypotheses of [FreqGate](FreqGate.md) for the clipped Möbius tail and its divisor-sum partner. It permits either order and both real mod-six characters. The analytic comparison motivating the estimates appears in [Matomäki et al., proof of Lemma 3.5, p. 31](https://arxiv.org/pdf/2411.05770v2#page=31). The proof here derives the mean values directly.

For $1\le M\le X$, $T\ge0$ and $S\subseteq[-T,T]$, take the first interval inside $[M,2M]$ and the second inside $[X/(3M),3X/M]$. Both use $k^{-1-it}$, with optional further half-open clips. Put $C=72(1+\log(6X))^{17}$. Then

$$
\int_S |AB|^2\le C(1+T/X),\qquad
\int_S |B|^2\le C(1+TM/X).
$$

No cancellation hypothesis, principal-window estimate, RH or GRH enters either bound.

## How an endpoint is charged

For real coefficients including reciprocal weights, group all contributions of the same integer frequency index before taking the square. On positive indices up to N the integrated cosine kernel has diagonal $2T$ and off-diagonal magnitude at most $2N/|m-n|$. Each positive gap occurs at most once on each side of a fixed index. Thus each absolute row sum is bounded by $D=2T+4N(1+\log N)$. The symmetric inequality $2|a_ma_n|\le a_m^2+a_n^2$ charges each endpoint at most $D a_m^2$ in total. **LogMean.capacity** proves the normalized row sum is at most one. This is a fractional energy budget per grouped frequency within a block.

A strict matching of the original divisor endpoints is a different requirement. At X = 5000, M = U = 30, both 35 × 143 and 55 × 91 give 5005 in the same rectangle. Both contribute +1 before the reciprocal weight for the even character. The same 55 also contributes with 97 at 5335 with sign −1. A rule using 55 only once cannot list all these contributions as separate edges. The proof retains them and pays for their multiplicity. It does not construct a globally endpoint-disjoint matching.

## Arithmetic cost

Write $\tau$ for the divisor count. The tail is bounded by one and the partner by $\tau$. At each product k there are at most $\tau(k)$ ordered factorizations and the partner's divisor count is at most $\tau(k)$. Hence the grouped coefficient is bounded by $\tau(k)^2/k$. For $S_j(N)=\sum_{k\le N}\tau(k)^j/k$ over positive integers, the divisor-pair expansion and $\tau(ab)\le\tau(a)\tau(b)$ give $S_{j+1}\le S_j^2$. The harmonic estimate yields $S_4\le(1+\log N)^{16}$.

On a strip $Y/3\le k\le6Y$ this bounds the sum of squared coefficients by $3(1+\log N)^{16}/Y$ with $N=\lfloor6Y\rfloor$. The row bound supplies the remaining logarithm. Apply this at $Y=X$ and $Y=X/M$. The common constant prioritizes a simple uniform proof over numerical sharpness.

## Remaining work

**LogMean.project** supplies the frequency comparison given the small first factor. **LogMean.dyadic** replaces that assumption by the precise dyadic residue input of [PartnerBand](PartnerBand.md). The external Möbius estimate, frequency-to-short-interval transfer, correction term and global cancellation remain separate obligations. The 32 diagnostic integrals use floating point and are independent of the kernel replay.
