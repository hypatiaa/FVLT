# Both mod-six factors on a polynomial frequency band

This hand proof uses the external Vinogradov–Korobov estimate in [Matomäki, Radziwiłł, Shao, Tao and Teräväinen, Lemma 3.2, p. 27](https://arxiv.org/pdf/2411.05770v2#page=27). The finite interface and transfer are in [PartnerBand.lean](PartnerBand.lean). The external estimate remains outside Lean.

Fix $0<\delta<C$, $P>0$ and an integer $K\ge 0$. For sufficiently large $X$, take integers $X^\delta\le U\le B\le X^C$ and $0\le T\le X^P$. Put

$$
J=\lceil C\log X/\log 2\rceil,\qquad
L=(3+C+C/\log 2)\log X,\qquad
V=(2L^{K+2})^{-1}.
$$

Then $B\le 2^J U$ and $L$ dominates $1,J,1+\log\lfloor B/(U+1)\rfloor$ with Lean's convention $\log 0=0$. For $U=\lfloor X^\delta\rfloor$ use $\delta/2$ in the lower bound throughout.

## Source at the smallest scale

For $U\le a<b\le B$ and $b\le 2a$, the integers in $(a,b]$ congruent to $r=1$ or $5$ modulo six form, for each fixed $r$, a progression inside $(a,2a]$. The starred maximum in Lemma 3.2 covers this exact truncation. Empty lanes vanish and singletons cost at most $1/a$. Use the lemma at scale $a\ge 3$ with $W_\mu=0$. Writing $c$ for the absolute logarithmic loss in its numerator, choose a fixed $A$ with $\delta A\ge P$ and $A/2-c\ge K+3$. Thus $|t|\le T\le a^A$ even on the smallest block, including $t=0$, and

$$
\left|\sum_{\substack{a<d\le b\\d\equiv r\bmod 6}}
  \frac{\mu(d)e^{-it\log d}}{d}\right|
\ll_A (\log a)^{c-A/2}
\ll_{A,\delta}(\log X)^{-K-3}\le V.
$$

The spare logarithm absorbs the fixed constants uniformly. This is precisely PartnerBand.Source for every such $t$.

## Transfer and endpoints

For either character $\chi=1_{1\bmod 6}\pm1_{5\bmod 6}$ the triangle inequality costs two lanes. For $f(d)=\mu(d)1_{d>U}$, every interval $(u,v]$ with $0\le u\le v\le B$ truncates to an empty interval or starts at $\max(u,U)$. Doubling that start and clipping the last block at $v$ partitions it into at most $J$ disjoint blocks. The twisted sum of $f(d)d^{-1-it}$ therefore costs at most $2JV$.

The partner is $h=f*\mathbf 1$ by TypeTwo.partnerTail. Group its twisted sum by the complementary divisor $q\le\lfloor v/(U+1)\rfloor$. Its inner $d$ interval is exactly $(\lfloor u/q\rfloor,\lfloor v/q\rfloor]$, with the same twist by multiplicativity. Each factorization is counted once and the outside weight has modulus at most $1/q$. The harmonic sum costs at most $L$, including an empty range. Thus PartnerBand.band and PartnerBand.saving give **both** factors the bound $2L^2V=L^{-K}$.

For [Lemma 3.5(iii), p. 30](https://arxiv.org/pdf/2411.05770v2#page=30), take $W=(\log X)^R$ for fixed $R>0$, $K=\lceil R/3\rceil$, $1\le M\le\sqrt X$, $H_1\ge1$, $B=\lceil3X\rceil$ and $T=XW/H_1$. One may enlarge $C$ and take $P=2$. Floor both ends of $(M,2M]$ and $(X/(3M),3X/M]$ to obtain the exact integer ranges. Both frequency estimates are at most $W^{-1/3}$. This supplies the polynomial estimates only. The other hypotheses and analytic mean-value argument remain separate. No endpoint matching, principal-window bound, RH or GRH is assumed.
