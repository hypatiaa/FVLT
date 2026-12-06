# The joint Hall charge at the Möbius-band collars

6 December 2026. This follows the [published Lean interval-union proof and
Scout band replay](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/evidence/mobius-interval-union/).
The new result is an exact prefix formula for the rank-6 collar charge
when the core \(I\) and the other outside positives \(T\) are fixed.
Scout regenerated the arithmetic at eight saved full-graph cuts from
250,000,001 through 500,000,000. All computations and arguments below
are independent of RH and GRH.

## The 30 shells at the tight cut

At \(X=259{,}573{,}633\), \(R=1.151\sqrt X\). Three rank-4 components
define the core intervals. The saved cut has 198 outside positives,
all in one-radius collars. Of these, 195 are rank 6 and three are
rank 8. The 168 distinct fresh negatives are all rank 6.
The selected rank-6 positives reach all 168 by themselves. The three
rank-8 positives reach 11 of those same negatives.

Standing alone, rank 6 has deficit \(195-168=27\). Pay the rank-8 part
first in the Hall count. Its charge is \(3-11=-8\). Removing those
11 negatives raises the rank-6 prefix maximum from 27 to 38. The
exact joint charge is \(-8+38=30\). At this cutoff only the first
core's right side changes under that removal. Its maximum rises from
5 to 16. The largest rank-6 prefix deficit before removing the
rank-8 neighbors is 13 at the second core's left side.

| Side | All rank-6 collar candidates | Selected rank-6 positives | Worst prefix | Worst prefix after removing \(T\)'s neighbors |
|---|---:|---:|---:|---:|
| First core right | 259 | 29 | 5 | 16 |
| Second core left | 248 | 70 | 13 | 13 |
| Second core right | 234 | 5 | 2 | 2 |
| Third core left | 243 | 47 | 4 | 4 |
| Third core right | 275 | 44 | 3 | 3 |
| Upper band end | 216 | 0 | 0 | 0 |

The core contributes 3,001, so the full deficiency is 3,031 against
3,926 allowed. The square-root residual at this finite point is 12,530
against 16,111. The two-anchor cut at the same \(X\) is a different
control. In that earlier replay its exterior charge was 81 and its
interior credit was 2,720.

## Why the collar is a prefix problem

Use the actual policy-3 graph. Write \(F_I(A)=N(A)\setminus N(I)\).
Let \(b\) be the right end of one connected component of selected
rank-4 centers. Consecutive centers in the component are at distance
at most \(2R\), so their expanded intervals cover the whole component
and its \(R\)-padding. Policy 3 gives each of those selected positives
an edge to every rank-6 negative within \(R\). Thus a rank-6 positive
at \(b+t\), \(0<t\le R\), can only have fresh rank-6 neighbors in
\((b+R,b+R+t]\). Within that interval every rank-6 negative excluded
from \(N(I)\) and from the fixed \(T\)-payment is eligible. The left
end uses the reflected intervals and the band endpoints use the
one-sided band truncation.

Order the positives outward from an endpoint \(e\). Their fresh
neighborhoods \(F_{e,1}\subseteq\cdots\subseteq F_{e,m_e}\) are nested.
Deleting \(F_I(T)\) preserves nesting. For any nonempty selected
subset whose last positive is number \(k\), its union is the
neighborhood of number \(k\). The subset can be filled back to a
prefix of size \(k\) without increasing the neighborhood. With the
empty choice allowed, the greatest charge is therefore

\[
C_e(T)=\max\left(0,\max_{1\le k\le m_e}
       (k-|F_{e,k}\setminus F_I(T)|)\right).
\]

If the endpoint neighborhoods are disjoint, the exact greatest
outside charge over all choices of rank-6 **collar** positives with
\(I,T\) fixed is

\[
|T|-|F_I(T)|+\sum_e C_e(T).
\]

The audit checks nesting and disjointness directly in all eight
arithmetic streams. Separate core collars in the same gap have
disjoint outward supply once the gap is more than \(4R\). For closer
endpoints, assigning the supply on each side of the midpoint to its
own collar gives disjoint counted neighborhoods. The resulting sum
then gives an upper bound. Counting the two endpoints against the
same available supply would spend the same neighbor twice.

## Scaling checks

Each row below fixes the saved core and the saved non-rank-6 outside
set \(T\), then optimizes over **all** available rank-6 collar positives.
The prefix calculation reproduces the full witness's exterior charge
without solving another joint matching. The fixed \(T\)'s were
obtained from the existing full-graph witnesses. A separate check
confirmed that \(10\to8\) adds zero fresh neighbors to each fixed
interior, as well as to each full saved cut.

| \(X\) | Cores | Outside / fresh | Rank-6 cap \(C(\varnothing)\) | Charge from \(T\) | Rank-6 cap \(C(T)\) | Joint charge |
|---:|---:|---:|---:|---:|---:|---:|
| 250,000,001 | 3 | 150 / 108 | 37 | −18 | 60 | 42 |
| 258,284,003 | 3 | 193 / 158 | 32 | −6 | 41 | 35 |
| 259,573,633 | 3 | 198 / 168 | 27 | −8 | 38 | 30 |
| 260,000,000 | 4 | 187 / 150 | 34 | −8 | 45 | 37 |
| 275,000,000 | 4 | 536 / 458 | 67 | −125 | 203 | 78 |
| 350,000,000 | 3 | 163 / 120 | 37 | −5 | 48 | 43 |
| 450,000,000 | 4 | 427 / 332 | 89 | −75 | 170 | 95 |
| 500,000,000 | 4 | 593 / 525 | 52 | −278 | 346 | 68 |

All selected outside positives at these eight cuts are in the one-radius
collars, apart from the few other-rank terms for which this localization
is unnecessary in the prefix calculation. No rank-6 positive in the
selected outside set is in the deep pooled stream. At 500 million the
joint optimization matters numerically. The 49 positives in \(T\)
reach 327 fresh negatives, so \(T\) has charge \(-278\), while their
shared use of rank-6 supply raises the prefix cap by 294.

## What can bound this uniformly

There are two useful unconditional reductions.

1. **Packing bound per endpoint.** Consecutive integers coprime to six
   have alternating gaps two and four. Two distinct ordered disjoint
   pairs \((q,r)\), \((q',r')\) from this support satisfy
   \(q'\ge q+6\) and \(r'\ge r+6\). By \(q+r\ge2\sqrt{qr}\),
   \(\sqrt{(q+6)(r+6)}\ge\sqrt{qr}+6\). Therefore a one-sided
   collar of length \(R\) contains at most \(\lfloor R/6\rfloor+1\)
   shell centers. With \(m\) cores and full localization in their
   collars and the two band collars, the exterior charge is at most
   \((2m+2)(\lfloor R/6\rfloor+1)\). For bounded \(m\) this gives a
   square-root bound for the exterior term. At the tight cut the
   packing bound is 24,728, above the available allowance of 3,926
   and the actual headroom of 925. Geometry alone permits a number of
   cores proportional to \(X/R\), so it only gives a linear bound in
   the unrestricted case.
2. **Count the other ranks against exclusive supply.** Put
   \(S_6=\bigcup_e F_{e,m_e}\), the entire fresh rank-6 collar
   neighborhood before removing \(T\)'s neighbors. For disjoint
   counted neighborhoods,
   \[
   |T|-|F_I(T)|+\sum_e C_e(T)
   \le
   \sum_e C_e(\varnothing)+|T|-|F_I(T)\setminus S_6|.
   \]
   Deleting the shared neighbors can raise the sum of prefix maxima
   by at most \(|F_I(T)\cap S_6|\). This gives a concrete way to pay
   the non-rank-6 terms without charging their shared supply twice.
   For example, rank-8 and rank-10 targets are outside the rank-6
   supply by rank, and any reachable fresh rank-6 target outside the
   collar ranges can also be counted. The upper bound is exact at
   seven of the eight saved cuts with \(T\) fixed. At 275 million it
   gives 79 against the actual 78. At 500 million it reads
   \(52+49-33=68\), using 33 neighbors exclusive of the entire
   rank-6 collar supply.

For a single right collar the core arithmetic estimate would compare
rank-6 positive counts in \((b,b+t]\) to fresh rank-6 negative
counts in \((b+R,b+R+t]\), uniformly for \(0<t\le R\) and for the
actual endpoints selected by a Hall cut. This compares two shifted
short intervals and has to retain the neighbors that the interior
has already used. The full-band sign sum cannot supply that
rank-specific estimate. To turn the calculation into a uniform line
of proof, one must sum the positive prefix deficits over potentially
many endpoints, bound the exclusive-supply deficit of the other
ranks and any deep demand, and combine those charges with \(h(I)\).
No such uniform estimate has been proved here.


## Replay files

- [Scout archive](SCOUT_JOINT_CHARGE.tar.gz) contains the C++ source,
  eight exact profiles, the regenerated shell-pair witnesses, and
  the full rank-6 collar streams. SHA-256
  `47922f3b237908b64a58e2bffd2d2d0265e819f1377bf1a9e8fd7159bfae73b2`.
- [Joint summary](joint-summary.tsv), [prefix maxima by endpoint](collar-prefixes.tsv),
  and [fresh rank masks](fresh-rank-masks.tsv) are generated by
  the [local exact audit](audit.py).
- The pinned Scout archive contains the instrumented C++ source and its input profiles.
- [Earlier Lean replay](https://github.com/hypatiaa/FVLT/blob/ff3e6d66349949c038e219a7ebef555ed279320d/Lean/projects/square-root-cancellation/interval-union/SCOUT_BAND_LEAN.log)
  certifies the recurrence and its executable updates. The new [collar prefix test](CollarPrefix.lean) and [exclusive supply bound](ExclusiveSupply.lean)
  are formalized and have a [separate Scout kernel replay](SCOUT_COLLAR_LEAN.log).
  The actual Möbius counts come from the finite Scout computation.

Run bash replay_lean.sh in the pinned Scout Mathlib environment for the kernel audit. To repeat the finite audit, extract SCOUT_JOINT_CHARGE.tar.gz in this directory and run python -B audit.py.
