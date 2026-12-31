# Quantitative passage from progression estimates to moving windows

[Lean](AnalyticPass.lean) · [Nucleus replay](AnalyticPass.log) · [Depth blocks](StarLane.md) · [Product scale](SlotPower.md)

## External analytic input

The definition **VK** specifies a specialization of the external progression estimate. It is a proposition used as an explicit premise. Lean does not prove it. The source is [Matomäki, Radziwiłł, Shao, Tao and Teräväinen, Lemma 3.2 and (3.1), p. 27](https://arxiv.org/pdf/2411.05770v2#page=27). For Möbius the lower frequency cutoff is zero. Set the paper's exponent to $2k$ for positive integer $k$. The loss exponent $c$ must be uniform in $k$, while the multiplicative constant $C_k$ may depend on it. On $3\le a<b\le 2a$, each residue slice of $(a,b]$ is an arithmetic progression of the allowed kind. Empty sums vanish. The input is

$$
(\log a)^k\left|\sum_{a<n\le b,\ n\equiv i\bmod m}
\mu(n)n^{-1-it}\right|\le C_k(\log a)^c,\qquad |t|\le a^{2k}.
$$

## What the kernel checked

For fixed nonnegative integers $p,h$ and positive real $D$, choose $k=p+c+h+1$. Once $U\ge3$ and $\log U\ge\max(1,C_kD)$, every permitted progression at every $a\ge U$ and $|t|\le U^{2p}$ costs at most $1/(D(\log U)^h)$. The threshold is independent of endpoints, frequency, modulus and residue. The proof uses a spare logarithm. It does not compute $C_k$.

* **partner** specializes directly to modulus six. It bounds both twisted factors by $F^{-K}$ for $F\le(\log U)^z$ under the stated support and doubling conditions.
* **product** takes $h=10u+2z$ for $R\le(\log U)^u$, $F\le(\log U)^z$ and pays $D=15120$ via all 7560 slots.
* **moving** takes the same $h$ and needs only $D=2$ via the direct modulus-six estimate. This gives the moving-window second moment bound with the original constant $4380/\pi$ multiplying LogMean.constant. Both product routes require $R^{21}\le X\le U^p$, $R^9\le H$ and the other explicit size and support conditions. The moving route also requires $H\le X$.
* **signedCost** uses $E$ for the common progression bound. The squared lane amplitude costs at most $E^2$ directly. Each of 1260 cell charges is bounded by $(6E)^2$, so signed cost is at most $45361E^2$. Thus **signed** with $D=213$ pays $(\log U)^{-2K}$ for every refinement path ending at 1260.

## Inventory and limits

[PartnerSource](PartnerSource.md) now has the progression-to-partner transfer in powers of $\log U$. Its specific choices of real exponents, floors and rounding in $X$ still need separate instantiation. [SixGridAnalytic](SixGridAnalytic.md) has the fixed-budget consequence by a different route. Its sharper exponential decay, zero-free region and contour proof remain external. [Moving](Moving.lean) already contains the moving-window theorem. The new results discharge its lane and saving premises under VK and the stated scales.

The signed route charges each cell once. The product arguments inherit the finite factorization accounting of [PartnerBand](PartnerBand.md). A divisor may occur with multiple cofactors, whose weights are paid by the existing harmonic bound. No global disjoint matching, uniform $W(g)$ bound or square-root cancellation theorem is asserted. The proofs do not invoke RH, GRH, the principal window or the original cancellation target.
