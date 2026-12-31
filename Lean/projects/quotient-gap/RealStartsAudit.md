# A hand proof of CellArc.RealStarts

**Verdict.** The Möbius part of Theorem 3.1(i) gives the real-start estimate required by the Lean interface. The argument below uses that theorem as an external input. Lean checks the subsequent transfer to the crossing average. The uniform pointwise estimate for $W(g)$ remains open.

## Statement checked

Use the definitions of [clip](https://github.com/hypatiaa/FVLT/blob/549f92dc111c1fe0f93a6dbdda01f1d12611c62c/Lean/projects/quotient-gap/CellArc.lean#L7-L10), [weight](https://github.com/hypatiaa/FVLT/blob/549f92dc111c1fe0f93a6dbdda01f1d12611c62c/Lean/projects/quotient-gap/BlockArc.lean#L7-L8), [outside](https://github.com/hypatiaa/FVLT/blob/549f92dc111c1fe0f93a6dbdda01f1d12611c62c/Lean/projects/quotient-gap/CellArc.lean#L78-L80) and [RealStarts](https://github.com/hypatiaa/FVLT/blob/549f92dc111c1fe0f93a6dbdda01f1d12611c62c/Lean/projects/quotient-gap/CellArc.lean#L98-L103). Write $L=\log n$ and $D=L^{16}$. The goal is one $C\ge0$ such that for every sufficiently large positive integer $n$ there are positive integers $b,h$ with

$$
b\le n,\qquad 4bL^8\le\sqrt n,\qquad 2h\le n,\qquad 4hD\le b,
$$

and one set $E$ of finite Lebesgue measure with $D^2|E|\le 4Cn$. For every $s\in[n/2,4n]\setminus E$ both $r=1$ and $r=5$ must satisfy

$$D\,|\operatorname{clip}(n,h,r,s)|\le h.$$

Here $n/2$ is real division. The witnesses $b,h,E$ can depend on $n$. The constant $C$ must be chosen before $n$.

## External estimate

Kaisa Matomäki, Maksym Radziwiłł, Xuancheng Shao, Terence Tao and Joni Teräväinen, *Higher uniformity of arithmetic functions in short intervals II. Almost all intervals*, arXiv:2411.05770v2. In [Theorem 3.1(i), p. 26](https://arxiv.org/pdf/2411.05770v2#page=26), take $T=0$, the exponent bounding $|T|$ equal to one, $A=40$, $\theta=1/3$, and a fixed admissibly small $0<\varepsilon\le1/30$. By [equation (1.4), p. 3](https://arxiv.org/pdf/2411.05770v2#page=3), the maximum includes every arithmetic progression within the integer window.

Consequently there is a fixed $K\ge0$ such that, for all sufficiently large $X$ and $X^{1/3+\varepsilon}\le H\le X$, a set $E_X\subseteq[X,2X]$ of measure at most $KX/(\log X)^{40}$ suffices. For each $s\in[X,2X]\setminus E_X$ and every such progression $P\subseteq (s,s+H]\cap\mathbb Z$,

$$\left|\sum_{m\in P}\mu(m)\right|\le H/(\log X)^{40}.$$

The exceptional set may depend on $H$. We use one $H$ at each scale. A single set works for every choice of $P$ at a given start.

## 1. Choose the lengths and check all three scales

Set $h=\lfloor n^{2/5}\rfloor$, $b=\lfloor n^{9/20}\rfloor$ and $H=h$. Use the three real scales $X=n/2,n,2n$. For sufficiently large $n$ we have

$$L\ge32,\quad 8L^{16}\le n^{1/20},\quad n^{1/30}\ge4.$$

For example $L\ge4096$ suffices for these elementary comparisons. Indeed $L/20-\log 8-16\log L$ is positive at $4096$ and increasing thereafter. The threshold of the external theorem is separate.

Both floors retain at least half their underlying powers. Thus $b,h>0$, $b\le n$, $2h\le n$, and

$$
4bL^8\le4n^{9/20}L^{16}\le\tfrac12 n^{1/2},
\qquad
4hD\le4n^{2/5}L^{16}\le\tfrac12n^{9/20}\le b.
$$

At every scale $h\le n/2\le X$. For the other direction,

$$
X^{1/3+\varepsilon}\le(2n)^{11/30}
\le 2n^{11/30}\le\tfrac12 n^{2/5}\le h.
$$

The external estimate therefore applies with the same $K$ at all three scales.

## 2. Combine exceptions once

For $X\ge n/2$ and $L\ge32$,

$$
(\log X)^{40}\ge(L/2)^{40}
=L^{32}\frac{L^8}{2^{40}}\ge L^{32}=D^2\ge D.
$$

Take $E=E_{n/2}\cup E_n\cup E_{2n}$. This set has finite measure. Subadditivity gives

$$
D^2|E|\le K(n/2+n+2n)=\tfrac72Kn\le 4Kn.
$$

We can therefore take $C=K$ in RealStarts. The two residue classes do not require two exceptional sets.

## 3. Match the actual summands

Fix $s\in[n/2,4n]\setminus E$. Choose a covering interval $[X,2X]$. Its endpoints are included, so $s=n$ or $s=2n$ causes no gap. Put $t=\lfloor s\rfloor$. Since $s\ge0$, this agrees with Lean's natural floor. Since $h$ is integral, $(s,s+h]\cap\mathbb Z=\{t+1,\ldots,t+h\}$ even when $s$ is an integer.

Under the bijection $j\mapsto m=t+j+1$ for $0\le j<h$, the test $n\le t+j<4n$ becomes $n<m\le4n$. The weight tests $m\bmod6=r$ and contributes $\mu(m)$ on that class. Thus the exact progression is

$$
P_r=\{m\in\mathbb Z\mid \max(t,n)<m\le\min(t+h,4n),\ m\equiv r\pmod 6\}.
$$

The interval cuts off only initial or final terms of the class. If $P_r$ is empty the sum vanishes, including at $s=4n$. A singleton is a progression of length one. Otherwise consecutive members differ by six. Hence the external estimate applies to the actual clipped sum, yielding

$$D\,|\operatorname{clip}(n,h,r,s)|\le Dh/(\log X)^{40}\le h.$$

This proves outside simultaneously for $r=1,5$ and completes the hand proof.

## Formalization boundary

The original [TileMean.MajorArc](https://github.com/hypatiaa/FVLT/blob/549f92dc111c1fe0f93a6dbdda01f1d12611c62c/Lean/projects/quotient-gap/TileMean.lean#L246-L251) only supplies lengths at least $\sqrt n$ and eight logarithmic powers. It cannot be substituted directly at this shorter length. A Lean port still needs the external maximal estimate or a proof of a sufficient specialization, the length comparisons and the progression reindexing above. [ScaleArc](ScaleArc.md) checks the logarithm comparisons and the union of three exceptions.

The [existing Lean transfer](https://github.com/hypatiaa/FVLT/blob/549f92dc111c1fe0f93a6dbdda01f1d12611c62c/Lean/projects/quotient-gap/CellArc.lean#L104-L123) assumes RealStarts. Its disjoint unit cells prevent duplicate charges for a failing start. Different sliding windows can share arithmetic sites. This proof gives no disjoint matching across sites or depths. It invokes neither the original cancellation bound nor the principal window, RH or GRH.
