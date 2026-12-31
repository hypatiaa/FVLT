# One exceptional set for two Möbius channels

[Lean](CellArc.lean) · [Kernel replay](CellArc.log) · [Short-window transfer](ShortArc.md) · [Integer diagnostic](cell95_check.py) · [Table](cell95.csv)

## Checked transfer

Assume RealStarts, with $D=(\log n)^{16}$, admissible positive integers $b,h$, $2h\le n$ and $4hD\le b$. This asks for one finite-measure exception set $E$ with $D^2 |E|\le C(4n)$ and the following estimate outside it on $[n/2,4n]$. In each class $1,5\bmod6$ the Möbius sum over integers in $(s,s+h]\cap(n,4n]$ has absolute value at most $h/D$.

Index the cyclic array by $t=0,\ldots,4n-1$. All $s\in[t,t+1)$ give the same integer window. Terms wrapping past $4n$ land below the mask. If $s<n/2$ the window has zero contribution. Lean checks both facts, including odd $n$.

Take $B$ to consist of starts whose **whole** unit cell lies in $E$. These cells are disjoint, hence $\# B\le |E|$. Every other cell has one point outside $E$ that works for both channels. Thus even a simultaneous failure consumes a single unit of exceptional measure. The two channels still have separate quadratic costs. Sliding windows can overlap and no matching of disjoint arithmetic endpoints is inferred.

The trivial bound $h$ on $B$ and $h/D$ elsewhere gives $D^2\sum_t|B_h f(t)|^2\le (1+C)4nh^2$ per channel. The checked implications are RealStarts → ShortMoment → ArcPower and the conditional crossing average $O(n/\log^4 n)$. The pointwise uniform bound on $W(g)$ remains open.

## External input

See [Matomäki, Radziwiłł, Shao, Tao and Teräväinen, Theorem 3.1(i)](https://arxiv.org/pdf/2411.05770v2#page=26) and [the starred progression convention](https://arxiv.org/pdf/2411.05770v2#page=3). The [previous argument](ShortArc.md) takes $T=0$, $A=40$, $h=\lfloor n^{2/5}\rfloor$, $b=\lfloor n^{9/20}\rfloor$ and unions the exceptions at $X=n/2,n,2n$. The external theorem, its parameter choices and the deduction of RealStarts from it have not been formalized here. No original bound, principal window estimate, RH or GRH is used in the transfer.

## Worked example

At $n=900,h=32$ with illustrative threshold $h/16$, the two classes fail at 826 and 722 starts. Their intersection has 212 starts. The union costs 1336 cells, compared with 1548 separate charges. For $n=899,900,901$ the union sizes are 1336, 1336 and 1342. The script compares the cyclic and clipped sums at every start. These finite counts do not establish the asymptotic estimate.
