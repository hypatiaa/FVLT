# Re-optimizing the policy-3 Hall cut

December 11, 2026. The following computations and estimates use
no RH or GRH assumptions.

## The per-side cap in the failure windows

Let $M$ be the maximum matching size, and let $P$ and $N$ count
positive and negative shells. Their deficits and the three
quantities used in the proof are

$$
\begin{aligned}
d_+&=P-M,\qquad d_-=N-M,\\
K&=\max(d_+,d_-),\\
W&=2(d_++d_-)+|B|,\\
V&=2(d_+-d_-)+B.
\end{aligned}
$$

Here $B$ is the signed boundary contribution. The failure windows
come from $W>\lfloor\sqrt X\rfloor$. This replay independently
certifies $K\le\lfloor\sqrt X\rfloor$ at every cutoff in those same
windows at the original radius $1.151\sqrt X$.

| Window | Cutoffs | Exact $K$ values | Maximum $K$ |
|---|---:|---:|---:|
| 4,499,936–4,500,064 | 129 | 103 | 566 |
| 5,000,936–5,001,064 | 129 | 118 | 704 |
| 49,999,488–50,000,512 | 1,025 | 677 | 2,128–2,129 |

For the 385 cutoffs without coincident matching and cover counts,
their certified intervals for $K$ have width at most two shells.
The largest ratio across all 1,283 cutoffs is exactly
$704/2236$, attained at 5,001,023. The 40 previous exact point
checks also clear the per-side unit budget. Matching restrictions
give the lower bound on $M$ and the containing graph's vertex
cover gives the upper bound on $M$. The code converts these
into bounds on $K=\max(P,N)-M$ at each cutoff.

## What moves when the radius widens

Let $h_i(A)=|A|-|\Gamma_i(A)|$ denote a forward cut deficit at
radius $R_i$, where $R_0=1.151\sqrt X$ and $R_1=1.25\sqrt X$.
Write $A_i$ for an extremal cut at $R_i$. The solver reselects
the entire demand set at every cutoff, then counts the interior,
collar, and outside terms on that same set.

| $X$ | Full frozen cut $h_1(A_0)$ | New worst cut $h_1(A_1)$ | Reselection increase | Exact new $K$ |
|---:|---:|---:|---:|---:|
| 50,000,000 | 1,456 | 1,591 | 135 | 1,896 |
| 65,000,000 | 1,860 | 1,954 | 94 | 1,954 |
| 100,000,000 | 961 | 1,063 | 102 | 1,063 |
| 170,000,000 | 1,580 | 1,632 | 52 | 1,840 |

At 50 million the wider maximizer replaces the original five
cluster hulls with three. Its low ranks give a credit of 592,
and its higher ranks add 2,149. The interior leaves 1,557 after
counting their supply once. The reserved collars add 34, giving
the new forward deficit of 1,591. The 305-shell population
correction then gives the common cap of 1,896.

Relative to the frozen cut at the same wider radius, the new
cut adds 72,130 demands and drops 48,478. Its net demand
increase is 23,652 shells. Its net neighbor increase is 23,517.
Their difference accounts for all 135 additional shells of
charge. The old frozen interior deficit of 1,426 refers only
to the old core demands. The 1,456 figure includes the old
selected collars and is the full-cut comparison.

At the larger cutoffs, the corresponding signed interior
terms are

| $X$ | Low-rank term | Higher-rank term | Net interior | Net collar charge |
|---:|---:|---:|---:|---:|
| 65,000,000 | −1,951 | +3,847 | 1,896 | 58 |
| 100,000,000 | −4,397 | +5,429 | 1,032 | 31 |
| 170,000,000 | −4,632 | +6,215 | 1,583 | 49 |

All four wider extremal cuts have zero selected deep demand, zero
selected band-edge demand, and zero supply overlap across their
separated clusters. Those facts are checked at the four points.
A uniform estimate still needs to cover deep demand and overlap
when present.

## An exact bound on the increase from reselection

Set $g(A)=|\Gamma_1(A)\setminus\Gamma_0(A)|$. For any fixed
selected demand set, $h_1(A)=h_0(A)-g(A)$. Thus

$$
\begin{aligned}
h_1(A_1)-h_1(A_0)
&= g(A_0)-g(A_1)-\bigl(h_0(A_0)-h_0(A_1)\bigr)\\
&\le g(A_0)-g(A_1).
\end{aligned}
$$

The inequality uses the optimality of $A_0$ at $R_0$. Each
new worst cut gains fewer neighbors from widening than the
old worst cut does. At 50 million, the old cut gains 361 and
the new cut gains 120. The new cut starts 106 shells below
the old optimum at the old radius. The difference is
$361-120-106=135$.

There is also a geometric upper bound on $g(A_0)$. For each
target rank $j$, take the union of radius-$R_0$ intervals
centered at the compatible selected positives. If its number
of components is $c_j$, newly reachable negatives lie in two
boundary strips per component, each of width $R_1-R_0$.
The globally adjacent coprime-six shell centers are at least six
apart. Consequently

$$
g(A_0)\le
2\sum_j c_j\left(1+\left\lfloor (R_1-R_0)/6\right\rfloor\right).
$$

At 50 million the old compatible source intervals have 67
components summed across target ranks. The strip inequality
gives 15,678, compared with the measured gain of 361 and the
actual reselection increase of 135. The component count across
target ranks can be much larger than the rank-4 hull count.
Geometry alone permits order $X/R_0$ components, so this
argument can bound the movement by order $X$. To get the
uniform square-root scale one needs signed arithmetic that
controls which strips carry distinct supply and how that
supply changes between competing cuts, together with the
joint core and outside charges. The finite checks leave
that estimate open.

The exact quantitative formulation is checked in
[Reselection.lean](Reselection.lean). For nonnegative slack $s$,
bounding every wider cut by $h_1(A_0)+s$ is equivalent to
bounding $g(A_0)-g(A)$ by $s+h_0(A_0)-h_0(A)$ for every
competing cut. This uses the starting gap of each competitor.
The fixed-radius uniform cap remains the main arithmetic
target. Enlarging the graph preserves any already proved cap.

## Reverse-side test around the −2,739 peak

Policy 3 at the original radius $1.151\sqrt X$ clears the common
unit cap throughout $73{,}291{,}943\le X\le74{,}291{,}943$.
At the peak $X=73{,}791{,}943$ the exact maximum matching
leaves 1,008 positive and 2,377 negative shells, compared with
the unit per-side budget of 8,590. Across the 1,000,001 cutoffs
the largest certified upper ratio for $K/\sqrt X$ is
$2589/\sqrt{73782454}\approx0.3014$. The same bound is attained by
the reverse-side upper envelope. This is a certificate upper
bound throughout the interval, with an exact matching-and-cover
solve at the peak.

## Evidence and replay

- [Budget addendum with the worked formulas](BUDGET_ADDENDUM.md)
- [Audited per-cutoff intervals and radius transitions](MOVING-CUT-AUDIT.json)
- [Nucleus window certificates](NUCLEUS-window_slots.tsv)
- [Nucleus re-optimized cuts and rank ledgers](NUCLEUS-moving.tsv)
- [Nucleus per-side excursion scan](NUCLEUS-slot_peak.tsv)
- [Reselection Lean kernel replay](NUCLEUS_RESELECTION_LEAN.txt)
- [Pinned Lean reduction and prior replay](https://github.com/hypatiaa/FVLT/tree/6637e7eb8299b8fc999f76f5dd507406332b43fd/Lean/projects/square-root-cancellation/hall-cluster-census)

The numerical counts are native matching and cover certificates.
The Lean replay checks the cut identities and inequalities.

### Reproduce the Lean replay

Use Lean 4.35.0 and Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`.
From the repository root, run `python Lean/projects/square-root-cancellation/hall-reselection/replay_lean.py` with the pinned Mathlib build libraries on `LEAN_PATH`.
The script checks each source against the kernel receipt, compiles
with warnings as errors, and invokes leanchecker in dependency order.

### Reproduce the native certificates

On Linux with a C++20 compiler, from this directory run
`python replay.py window_slots`, `python replay.py moving`,
and `python replay.py slot_peak`. Output goes to stdout.
To reconcile the committed window and moving-cut receipts
and regenerate the JSON, run `python audit.py`.
