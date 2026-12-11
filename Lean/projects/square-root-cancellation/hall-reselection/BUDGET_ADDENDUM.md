# Addendum on the Hall and unmatched-weight budgets

**December 11, 2026**

Use the common per-side Hall cap as the primary target for the assignment
proof. The certified failures at radius $1.151\sqrt X$ concern the separate
unit budget for total absolute unmatched Möbius weight.

Let $P$ and $N$ be the counts of positive and negative shells. For a
matching of size $M$, let $d_+=P-M$, $d_-=N-M$, and let $B$ be the signed
boundary contribution. The three quantities are

$$
\begin{aligned}
K&=\max(d_+,d_-),\\
W&=2(d_++d_-)+|B|,\\
V&=2(d_+-d_-)+B=2(P-N)+B.
\end{aligned}
$$

An optimal matching realizes both maximum Hall deficits
$\delta_+(X)$ and $\delta_-(X)$. With $t=|P-N|$ the exact relation is

$$
W=4K-2t+|B|.
$$

Thus $W\le\lfloor\sqrt X\rfloor$ requires
$K\le\lfloor(\lfloor\sqrt X\rfloor+2t-|B|)/4\rfloor$.
The independent cancellation bridge needs

$$
K(X)=\max(\delta_+(X),\delta_-(X))
\le C_\varepsilon X^{1/2+\varepsilon}.
$$

Since $|B|\le2$, the bridge gives $|V|\le2K+2$. Equivalently
$K(X)=\delta_+(X)+\max(0,N-P)$, as checked in the
[Lean reverse-cut reduction](https://github.com/hypatiaa/FVLT/blob/6637e7eb8299b8fc999f76f5dd507406332b43fd/Lean/projects/square-root-cancellation/hall-cluster-census/DualHallCut.lean#L91).

## Worked example at 50 million

| Radius | $d_+$ | $d_-$ | $K$ | $W$ |
|---|---:|---:|---:|---:|
| $1.151\sqrt X$ | 1,817 | 2,122 | 2,122 | 7,879 |
| $1.25\sqrt X$ | 1,591 | 1,896 | 1,896 | 6,975 |

The unit budget is 7,071 and $|B|=1$. The original per-side cap clears
7,071. The original total unmatched weight exceeds 7,071. Widening
adds 226 matched pairs and lowers each deficit by 226, leaving
$d_+-d_-=-305$ and hence $V$ unchanged. The wider graph has 96
Möbius-weight units of margin, equivalent to 24 matched pairs.
The bracket $(1.236,1.237]$ locates the multiplier for the **total
weight** budget.

The original cut's interior deficit after widening is 1,426. With its
original collars still selected, its full deficit is 1,456. The new
worst full cut has deficit 1,591, a gap of 135 from the old full cut
evaluated at the wider radius. Any uniform estimate must allow that
reselection.

## Finite coverage at the original radius

The common cap clears the unit per-side budget at all 1,283 cutoffs
in the three total-weight failure windows. The Nucleus replay gives
898 exact values of $K$, and intervals of width at most two shells
for the other 385. The largest ratio $K/\lfloor\sqrt X\rfloor$ over
the windows is exactly $704/2236$, attained at 5,001,023. All 40
original point checkpoints also clear the per-side budget.

The uniform per-side bound is still open. The cut must be optimized
at each tested radius, including when the core family changes.
Neither RH nor GRH is used.

The earlier 0.22.0 overlap patch is superseded for overlapping inputs
by the released 0.22.1 checkout. The neighbor-ordering correction was
tested separately in an isolated replay.
