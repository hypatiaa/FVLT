# Two companion proofs for the Möbius crossing

These are hand proofs. The first uses an external analytic theorem to discharge a hypothesis of the average estimate. The second gives an elementary obstruction to deriving the Fourier estimate from residue partitions alone. Neither establishes a uniform bound on the global signed sum.

## 1. The earlier major-arc interface

**Claim.** The Möbius estimate of Matomäki, Radziwiłł, Shao, Tao and Teräväinen implies [TileMean.MajorArc](https://github.com/hypatiaa/FVLT/blob/549f92dc111c1fe0f93a6dbdda01f1d12611c62c/Lean/projects/quotient-gap/TileMean.lean#L246-L251).

**Source.** In *Higher uniformity of arithmetic functions in short intervals II. Almost all intervals*, use [Theorem 3.1(i), p. 26](https://arxiv.org/pdf/2411.05770v2#page=26) with the maximal sum defined in [equation (1.4), p. 3](https://arxiv.org/pdf/2411.05770v2#page=3). The former allows the full range up to $H=X$. The latter takes the supremum over arithmetic progressions inside the interval.

**Proof.** Fix $A=8$, $T=0$, the allowed growth exponent for $T$ equal to $1$, and a sufficiently small fixed $\varepsilon\in(0,1/6)$. Take $X=n$ for integers $n\ge 3$. If $H$ is a natural number with $n\le H^2$ and $H\le n$, then

$$n^{1/3+\varepsilon}\le \sqrt n\le H\le n.$$

The phase is identically one. The theorem gives a constant $C\ge 0$ and threshold $n_0$ independent of $H$. For every $n\ge n_0$ and each eligible $H$, the exceptional real starts in $[n,2n]$ have measure at most $Cn/(\log n)^8$. Use a measurable hull of the same outer measure if needed, intersected with $[n,2n]$. Write $E_{n,H}$ for this set. It may vary with $H$.

Fix $s\in[n,2n]\setminus E_{n,H}$, any real $z\ge s$ and integer $k\ge0$ with $z+k\le s+H$. For either $r=1$ or $r=5$, let

$$P=\{m\in\mathbb Z: z<m\le z+k,\ m\equiv r\pmod 6\}.$$

Every element is positive. Since $k$ is an integer, $\lfloor z+k\rfloor=\lfloor z\rfloor+k$. Therefore the sum of $\mu(m)$ on $P$ equals [TileMean.ap k r z](https://github.com/hypatiaa/FVLT/blob/549f92dc111c1fe0f93a6dbdda01f1d12611c62c/Lean/projects/quotient-gap/TileMean.lean#L12-L14), including the left-open and right-closed endpoints. The empty sum vanishes. Otherwise $P$ is an arithmetic progression contained in $(s,s+H]$. Its sum in absolute value is at most $H/(\log n)^8$ by the starred estimate. One may also bound a singleton trivially since $\sqrt n/(\log n)^8\ge 1$ eventually.

All the choices of $z,k,r$ came after selecting a good $s$. The same exceptional set works for them all without summing their exceptional measures. This is the required quantifier order. Applying [TileMean.fromMajorArc](https://github.com/hypatiaa/FVLT/blob/549f92dc111c1fe0f93a6dbdda01f1d12611c62c/Lean/projects/quotient-gap/TileMean.lean#L291-L294) yields the $O(n/\log^4 n)$ normalized crossing average. A bound for each particular center does not follow.

**Scope.** This specialization by itself cannot supply the shorter length $\lfloor n^{2/5}\rfloor$ or the stronger logarithmic savings in the separate RealStarts argument. Both specializations can use the same external theorem with different parameters.

## 2. The unsigned control fails in both residue classes

**Claim.** Set $N=4n$, $D=(\log n)^{16}$ and $m=x+1$ for the representative $0\le x<N$. In each residue class $r=1,5$ replace the [signed signal](https://github.com/hypatiaa/FVLT/blob/549f92dc111c1fe0f93a6dbdda01f1d12611c62c/Lean/projects/quotient-gap/ExactDFT.lean#L86-L87) by

$$u_r(x)=\mathbf 1_{n<m\le4n}\,\mathbf 1_{m\equiv r\pmod6}\,|\mu(m)|.$$

This retains every occupied site. For every integer $n\ge400$ and every width $b$, each channel separately satisfies

$$\operatorname{low}(b,D,u_r)\ \ge\ N^2/256.$$

**Proof.** The interval contains $3n$ consecutive integers. In the fixed class it contains at least $\lfloor n/2\rfloor$ integers. None is divisible by $2$ or $3$. Any nonsquarefree member is divisible by $p^2$ for a prime $5\le p\le 2\sqrt n$. For each such $p$, the Chinese remainder theorem gives exactly one residue modulo $6p^2$ satisfying both congruences. At most $3n/(6p^2)+1$ integers in the interval lie there.

An upper bound on the number removed follows by a union bound. Overcounting multiples of two prime squares only weakens this lower bound on the number retained. Since $\sum_{k=5}^{\infty}k^{-2}\le\int_4^\infty t^{-2}\,dt=1/4$, the count $M_r$ of occupied sites satisfies

$$M_r\ge n/2-1-(n/2)(1/4)-2\sqrt n
=3n/8-2\sqrt n-1\ge n/4.$$

For the last inequality, $\sqrt n\ge20$ implies $n/8\ge(5/2)\sqrt n\ge2\sqrt n+1$. At zero frequency the raw Fourier sum is $M_r$. The chord at zero is zero, hence [the low-frequency cutoff](https://github.com/hypatiaa/FVLT/blob/549f92dc111c1fe0f93a6dbdda01f1d12611c62c/Lean/projects/quotient-gap/ExactDFT.lean#L12-L13) always retains this term. Its squared magnitude is at least $(n/4)^2=N^2/256$. In particular,

$$\frac{D^2\operatorname{low}(b,D,u_r)}{N^2}\ge\frac{(\log n)^{32}}{256}\longrightarrow\infty.$$

No choice of $b$ can make the unsigned version of [ExactDFT.ArcPower](https://github.com/hypatiaa/FVLT/blob/549f92dc111c1fe0f93a6dbdda01f1d12611c62c/Lean/projects/quotient-gap/ExactDFT.lean#L157-L162) hold.

**What the example rules out.** For $u=u_1+u_5$, the two classes remain disjoint modulo three, so $E_3$ is the sum of the two low powers. The generic [TernaryArc.ladder](https://github.com/hypatiaa/FVLT/blob/549f92dc111c1fe0f93a6dbdda01f1d12611c62c/Lean/projects/quotient-gap/TernaryArc.lean#L186-L190) still gives

$$2^J E_{3\cdot2^J}-\sum_{j<J}2^j R_{3\cdot2^j}=E_3\ge N^2/128$$

at every depth. Thus disjoint child partitions, their nonnegative difference energies and this identity alone cannot force the desired logarithmic saving. The example changes the signs. It leaves the actual signed statement intact.

## Verification boundary

The linked Lean declarations specify the interfaces and conditional steps. This document supplies paper arguments only. It adds no Lean declaration, kernel replay, or assumption of RH, GRH, the principal window or the original uniform bound.
