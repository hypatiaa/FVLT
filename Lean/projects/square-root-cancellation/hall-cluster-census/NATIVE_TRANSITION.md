# What the wider radius pays at 50 million

At \(X=50{,}000{,}000\) the original policy-3 extremal cut has 466,069
selected interior shells and 157 selected collar shells. Freeze all
466,226 demand identities and the five interior intervals. Count each
neighbor once as the radius grows from \(1.151\sqrt X\) to
\(1.25\sqrt X\).

| Negative target rank | New interior neighbors on the frozen cut | New full-cut neighbors |
|---:|---:|---:|
| 2 | 35 | 35 |
| 4 | 143 | 143 |
| 6 | 95 | 113 |
| 8 | 68 | 70 |
| 10 | 0 | 0 |
| **Total** | **341** | **361** |

All 68 new rank-8 interior neighbors have rank-8 interior donors.
The counts from the five cores in order are 8, 0, 22, 20, and 18.
One example is the negative shell (25047185, 25047187) reached by
the selected positive shell (25038503, 25038505). The other 273 new
interior neighbors all have a rank-2, rank-4, or rank-6 interior donor.
Some of the new rank-6 targets also have rank-8 donors, and the
union counts them once.

The rank-8 gain pays 68 of the 152 shells by which the original
interior exceeded its allowance. All 341 new interior neighbors
lower the frozen interior deficit from 1,767 to 1,426. Of these,
35 rank-6 neighbors were already reached by the old full cut,
so they add no new full-cut supply. The same frozen collars and
interior together gain 361 distinct neighbors, reducing the full
cut from 1,817 to 1,456. The collar charge after paying the interior
changes from 50 to 30.

## The extremal cut changes

The new optimum at \(1.25\sqrt X\) has forward deficit 1,591 and
reverse deficit 1,896. The new extremal forward demand shares
417,748 shells with the old one, drops 48,478, and adds 72,130.
The old frozen cut therefore understates the new worst cut by
135 shells. The number of matched pairs rises from 947,804 to
948,030, an increase of 226. The total unpaid Möbius weight falls
from 7,879 to 6,975, a reduction of 904 units.

The critical radius multiplier for the *unit total unpaid-weight*
budget is in \((1.236,1.237]\). The exact matching and dual cover
certify 7,075 unpaid units at the left endpoint and 7,071 at the
right. The cutoff budget is 7,071. At 1.25 the margin is 96
Möbius-weight units, or 24 matched pairs.

Two mixed-radius controls widened only the edges leaving one positive
rank class at a time. Widening ranks 2, 4, and 6 gives an optimum of
7,103 unpaid units, eight matched pairs short of the unit budget.
Widening only ranks 8 and above gives 7,747. Widening both gives 6,975.
Each mixed optimum has a matching and vertex cover of equal size.
The separate controls count the actual cross-rank reassignments in
each graph.

## What the unit failure establishes

The per-side spare-slot cap is the larger of the two Hall deficits.
It is 2,122 at the original radius and 1,896 at the wider radius.
The original total-weight failure therefore leaves the per-side
cap \(k\le\lfloor\sqrt X\rfloor\) intact at this cutoff. Across the
40 fresh checkpoints the largest recorded ratio \(k/\lfloor\sqrt
X\rfloor\) is \(702/2236\), at 5,001,000. This is a finite census.

A uniform argument must control the largest cut after it is
allowed to change with \(X\) and the radius. The extra supply
measured on these five fixed cores gives no such bound. The
arithmetic target remains the combined signed interior charge,
distinct higher-rank supply, reserved collars, and deep demand,
over arbitrary selected families. No RH or GRH assumption enters.

## Replay

- [Audited transition, both sign classes, and all 68 higher-rank identities](TRANSITION.json)
- [Native receipt with all added targets and selected donors](NUCLEUS_TRANSITION.tsv)
- [Mixed-radius certificates](NUCLEUS_MIXED.tsv) · [Mixed-radius code](mixed.cpp)
- [Native computation](transition.cpp) · [Nucleus runner](transition_replay.py) · [Independent audit](transition_audit.py)

The audit checks the actual Möbius signs, primitive ranks, and
new source-to-target distances. It independently excludes old
neighbors for every new full-cut target using the earlier verified
rank-component profiles. The radius bracket uses exact monotone
matching and cover certificates at both endpoints.
