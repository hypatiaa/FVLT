# Short intervals at zero twist, modulus six

[Lean](CompareArc.lean) · [Replay](CompareArc.log) · [Three scales](ScaleArc.md) · [RealStarts audit](RealStartsAudit.md) · [Companion proofs](CompanionProofs.md) · [Test](compare96_check.py) · [Data](compare96.csv)

## The fixed-residue problem

The model for this reduction is [Matomäki, Radziwiłł, Shao, Tao and Teräväinen, §3.4, equations (3.30)–(3.33)](https://arxiv.org/pdf/2411.05770v2#page=36). We specialize to the Möbius function, zero twist, no extra weight and two fixed classes. The Möbius approximant vanishes. This narrower problem does not require a supremum over progressions.

Write $A_k^r(s)$ for the Möbius sum on $(s,s+k]$ in class $r$ modulo six. For integer lengths $0<h<H$ let

$$U_r=(h/H)A_H^r,\quad F_r=A_h^r-U_r,\quad F=F_1^2+F_5^2,\quad L=(\log X)^{40}.$$

Lean proves integrability on $[X,2X]$. Assume $Lh\le X$, $X>0$, $2L|U_r|\le h$ throughout the interval for both classes and

$$L^3\int_X^{2X} F(s)\,ds\le CXh^2.$$

The set where $4L^2 F>h^2$ has measure at most $4CX/L$ for $L>0$. Elsewhere both sums satisfy $L|A_h^r|\le h$. The two strips $[n-h,n]$ and $[4n-h,4n]$ cost at most another $2h$. Away from them the clipped window is either empty or the full sum. This gives OneScale with constant $4C+2$. The Lean statements use multiplication to avoid division at $L=0$.

With common admissible lengths $b,h$ and a uniform $C$ at $X=n/2,n,2n$, the reference length $H$ can vary by scale. The checked route is Comparison → ThreeScales → RealStarts → ShortMoment → ArcPower and the conditional crossing average. The analytic assumptions are still required.

## Unconditional constant-factor Type I estimate

For any positive integer $d$ retain those integers divisible by $d$ in a chosen class modulo six. Let $B_d(t,k)$ count them in $(t,t+k]$. The indicator has period $6d$. A block of length at most $d$ contains at most one hit. Sliding by less than a period changes a window count by at most six, since both strips have counts in $[0,6]$. Averaging over one period therefore differs from the original count by at most six. The two period means cancel after rescaling, giving

$$\left|\sum_{d\in S}a_d\left(B_d(t,h)-\frac hH B_d(t,H)\right)\right|\le12\sum_{d\in S}|a_d|.$$

This is uniform in the starting point, divisor sizes and class. No coprimality hypothesis is needed. The proof uses a normalized period average. Divisibility predicates may overlap, so it establishes no matching of arithmetic endpoints.

Subtract this component in each class, writing $G_r$ for the remainder. The checked inequality is

$$F\le2(G_1^2+G_5^2)+576\left(\sum|a_d|\right)^2.$$

For example, a coefficient sum at most $h/(\log X)^{60}$ costs at most $576Xh^2$ after integration and multiplication by $L^3$. This last substitution is paper arithmetic. The result covers the constant second factor of a Type I convolution. It supplies no Type II cancellation or full decomposition of the Möbius function.

## Control and open work

For the diagnostic $S=\{1,5,7,11,13\}$, $a_d=\mu(d)$, $h=32$, $H=128$, all integer starts from $n$ through $2n-1$ are checked. At $n=900$ the combined energy times $H^2$ increases from 115048448 to 155200512 after subtraction. All eight tested rows increase. This component is a diagnostic choice, not the paper's decomposition. An arbitrary divisor subtraction need not improve the remainder.

The [direct hand proof](RealStartsAudit.md) uses the external maximal theorem. This alternative works toward its proof. It still needs the long-interval estimate, the signed decomposition and a Type II mean-square bound such as the one developed in [Lemma 3.5](https://arxiv.org/pdf/2411.05770v2#page=29). The paper's real reference length is not silently identified with an integer. Rounding a real length $Y$ down to $H\ge1$ changes its sum by at most one term, and changes the scaled reference by at most $2h/H$ using $|A_H|\le H$. A quantitative adoption of the paper's parameters still needs proof. The uniform bound on $W(g)$ remains open.
