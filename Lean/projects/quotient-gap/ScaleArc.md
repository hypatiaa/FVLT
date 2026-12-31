# Three real scales suffice for the upper crossing

[Lean source](ScaleArc.lean) · [Nucleus replay](ScaleArc.log) · [Real starts to cyclic windows](CellArc.md)

## Checked result

The theorem `ScaleArc.starts` proves `ThreeScales → CellArc.RealStarts` with the same nonnegative constant $C$. Consequently `ScaleArc.crossing` gives the conditional $O(n/\log^4 n)$ crossing average.

For each sufficiently large integer $n$, use the same positive integers $b,h$ on three scales $X=n/2,n,2n$. The assumptions on lengths are $b\le n$, $4b(\log n)^8\le\sqrt n$, $2h\le n$ and $4h(\log n)^{16}\le b$.

At each scale `OneScale n h C X` requires a finite-measure set $E_X$ satisfying

$$
(\log X)^{40}|E_X|\le CX,\qquad
(\log X)^{40}\left|\sum_{\substack{s<m\le s+h\\n<m\le4n\\m\equiv r\pmod 6}}\mu(m)\right|\le h
$$

for $s\in[X,2X]\setminus E_X$ and both $r=1,5$. The set can depend on $X$.

Write $L=\log n$. For $L\ge32$ and $X\ge n/2$, Lean proves $\log X\ge L/2$ and $(\log X)^{40}\ge L^{32}$ using $L^8\ge2^{40}$. This controls both the measure cost $L^{32}$ and the signal cost $L^{16}$.

Take the union of the three exceptional sets. Subadditivity gives

$$L^{32}|E|\le C(n/2+n+2n)=7Cn/2\le4Cn.$$

Outside the union, pick the left scale through $s=n$, the middle through $s=2n$, and the right thereafter. This covers the full interval $[n/2,4n]$. Shared boundaries need no extra charge. The [unit-cell proof](CellArc.md) then charges a failed integer start once across the two classes. This does not imply a disjoint matching of all window endpoints.

## Remaining assumptions

Existence of admissible common lengths and the three one-scale analytic estimates remain hypotheses. The paper specialization in [ShortArc](ShortArc.md) motivates these assumptions with $h=\lfloor n^{2/5}\rfloor$, $b=\lfloor n^{9/20}\rfloor$. No RH, GRH, principal window estimate or original uniform bound enters the checked implication. The uniform pointwise bound remains open.
