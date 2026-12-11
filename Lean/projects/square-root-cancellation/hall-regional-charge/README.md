# Joint regional Hall charges as signed Möbius intervals

Policy 3, radius \(R=1.151\sqrt X\). All counts use the actual coprime-six denominator band. The maximizing cut is recomputed in each orientation at each checkpoint. No RH or GRH assumption enters the argument or the calculations.

## An exact signed aggregate

Write \(\sigma=+1\) when positive shells demand negative supply and \(\sigma=-1\) for the reverse orientation. Start with the inclusion-minimal maximizing cut, obtained by alternating reachability from the unmatched demand. Break consecutive selected centers when their gap exceeds \(2R\). In each resulting region \(I\) let

- \(D_I,S_I\) count **all** demand and supply shells with centers in the closed hull, before taking the cut or imposing reachability.
- \(O_I\) count omitted demand inside the hull, and \(H_I\) count unreached supply inside it.
- \(E_I\) count the region's distinct reached supply strictly outside the hull. Each such shell lies in a one-radius exterior collar. The gaps between hulls make these exterior neighborhoods disjoint.

Then the charge is

\[
q_I=(D_I-O_I)-(S_I-H_I+E_I)
=D_I-S_I+H_I-O_I-E_I.
\]

Each reached neighbor also carries a mask of the reaching demand ranks. Let \(L_I\) be demand from ranks 2 and 6, and \(T_I\) the rest. Counting the union once gives the second identity

\[
q_I=|T_I|-|\Gamma(T_I)|+|L_I|-|\Gamma(L_I)\setminus\Gamma(T_I)|.
\]

There is an ordinary denominator interval \([u_I,v_I]\) behind each shell hull. Set \(u_I\) to the first denominator of its first paired shell and \(v_I\) to the last denominator of its last paired shell. All complete support pairs between those two pairs are consecutive and ordered by the products of their entries, so a hull selects an interval of such pairs. Opposite-sign pairs contribute zero. An equal-sign pair contributes twice its shell sign. Therefore

\[
D_I-S_I=\frac{\sigma}{2}\sum_{u_I\le n\le v_I\,,\ (n,6)=1}\mu(n).
\]

The intervals are disjoint within an orientation. Summing the joint charges gives a signed expression with two parts

\[
\delta_\sigma(X)=\frac{\sigma}{2}
\sum_{n\in\bigcup_I[u_I,v_I]\,,\ (n,6)=1}\mu(n)
+\sum_I(H_I-O_I-E_I).
\tag{1}
\]

Both terms use the same reselected family. Lean now proves (1) for an aligned regional certificate in the actual policy-3 graph. It proves that the product hull and denominator interval select the same pairs, counts each reached neighbor once, and accounts for the omitted gap sum on the full paired support. It also proves that bounding the joint charge of a maximizing cut in each orientation is equivalent to `UniformHallCap`. One-sided bounds for the signed interval term and the positive part of the correction give a sufficient criterion. The proof uses an integer ceiling to produce the required spare slots. [RegionalHall.lean](RegionalHall.lean) · [Lean cap-to-band theorem](https://github.com/hypatiaa/FVLT/blob/69154543297f052429961ab72adf9c27f14930dc/Lean/projects/square-root-cancellation/hall-aggregate/Policy3BandHall.lean#L207)

The Lean certificate requires a partition of the cut into aligned hulls with disjoint demand, supply, and denominator intervals. Lean proves existence of an inclusion-minimal maximizing cut and of a certificate for any cut, using a single enclosing hull if needed. The native code constructs the specific \(2R\)-separated census partitions. The Lean replay checks the formal reduction and the native receipts check the selected partitions and matching optima.

## The excursions and reselected cuts

The regional census gives exact matching and cover bounds at 14 points in the million-cutoff window. This includes both window endpoints, the location of the previous envelope maximum, and three consecutive cutoffs at the peak. The earlier envelope certifies the cap throughout the window. It does not report each exact cut. [Earlier whole-window receipt](../hall-reselection/NUCLEUS-slot_peak.tsv)

| Cutoff | Forward deficit | Reverse regions | Largest reverse charge | Total reverse charge | Reverse signed hull total |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 73,291,943 | 1,019 | 24 | 758 | 2,063 | 4,653 |
| 73,782,454 | 1,008 | 24 | 909 | 2,327 | 4,904 |
| 73,791,942 | 1,008 | 24 | 950 | 2,376 | 4,952 |
| 73,791,943 | 1,008 | 24 | 950 | 2,377 | 4,953 |
| 73,991,943 | 1,002 | 23 | 798 | 2,085 | 4,637 |
| 74,291,943 | 1,076 | 23 | 677 | 1,790 | 4,724 |
| 259,573,633 | 3,031 | 5 | 1,548 | 3,233 | 6,880 |
| 500,000,000 | 1,824 | 4 | 1,316 | 2,063 | 7,593 |

The direct Möbius sieve validated all 407 hull sums across both orientations and all 16 cutoffs in the main census. Each of their signed hull totals by orientation fits the unit budget. The largest ratio to \(\lfloor\sqrt X\rfloor\) is \(4953/8590\), attained at the peak and at the following cutoff. The tight and 500-million matching and cover counts reproduce the earlier saved checkpoints. [Independent interval receipt](NUCLEUS-intervals-all.tsv)

At the peak, the reverse sum uses the following terms. The interior consists of points inside the hull farther than \(R\) from both endpoints. The remaining points inside form the interior collars.

| Term | Reverse count |
| --- | ---: |
| Signed full-hull population, \(\sum(D_I-S_I)\) | 4,953 |
| Interior correction, holes minus omitted demand | −614 |
| Interior-collar correction, holes minus omitted demand | −160 |
| Reached exterior supply, subtracted | 1,802 |
| **Exact joint charge** | **2,377** |

Across these hulls, 466,837 supply shells are reached by both demand groups. The reserved other-rank charge is \(-122{,}248\) and the ranks 2 and 6 then cost \(+124{,}625\). Separately charging the full neighborhoods would spend the overlap twice. At \(X=259{,}573{,}633\) this shared supply is 1,441,520, and the two exclusive terms are \(-354{,}815\) and \(+358{,}048\). This gives the observed 3,233. At 500 million, 2,231,560 shared shells are counted once. The two exclusive terms are \(-529{,}470\) and \(+531{,}533\), giving 2,063. Its signed-hull ledger reads \(7593-1148-1077-3305=2063\).

The total hull correction is negative on both orientations at all 16 exact points. The same weak inequality holds on the exhaustive control \(1\le X\le1500\), including empty cuts. Region by region the correction can be positive. At the peak, the reverse region with denominator interval \([53{,}352{,}341,53{,}393{,}005]\) has signed hull count \(-156\) and actual charge \(+12\), because \(-156+126+56-14=12\). Ten of the peak's 24 reverse regions have an actual charge above their own signed hull count.

Even the total correction depends on the partition. Merge all 24 peak reverse regions into the one enclosing denominator interval \([36{,}895{,}979,73{,}791{,}943]\), keeping exactly the same selected demand and neighbor union. In this hull \(A_-=1{,}369\) and \(C_-=+1{,}008\). In the separated partition \(A_-=4{,}953\) and \(C_-=-2{,}576\). Both give the same deficit 2,377. The sign of the correction therefore cannot be a property of arbitrary admissible hull partitions of a maximizing cut. Any sign conjecture for the native separated partition would need that additional structure. [Merged-hull control](REGIONAL_AUDIT.json)

## Where the uniform proof stalls

All regional charges of the minimal maximizing cut are positive. Removing an independent negative-charge region would improve the maximum, and removing a zero-charge region would contradict inclusion-minimality. Thus ordering the charges themselves gives increasing partial sums and no telescoping cancellation.

The signed interval part of (1) can cancel, but it does not telescope directly. In terms of the coprime-six partial sum \(M_6(t)=\sum_{n\le t,(n,6)=1}\mu(n)\), the signed interval sum is a sum of \(M_6(v_I)-M_6(u_I-1)\). It would telescope over adjoining intervals. Here the gaps contribute their own signed differences, and the intervals are chosen by the maximizing cut. For example, the peak reverse full-hull sum is 4,953 in shell units, while the full paired reverse population difference is only 1,369. The omitted gaps carry a signed count of \(-3{,}584\). Dropping those gaps would lose exactly the distinction that (1) makes.

A sufficient route is to bound the signed sum on these selected denominator intervals from above, and to bound the positive part of the **total** correction \(\sum_I(H_I-O_I-E_I)\), each by \(O_\varepsilon(X^{1/2+\varepsilon})\). An estimate for their joint sum would also suffice. The first estimate must handle interval selection by the Möbius signs. The second must compare unreached supply to omitted demand and exterior supply on the same hulls. Geometry yields disjointness, while still allowing \(O(X/R)\) terms. A bound of order \(R\) per term gives only order \(X\). The finite computations establish neither uniform estimate.

## Reproduction

Run these commands from this directory. The native programs require a
C++20 compiler and sufficient memory for the chosen cutoffs. Output goes
to stdout. The replay uses the exact cutoff lists in the committed
receipts. It checks source hashes and regenerates the solver include
from the published reverse-cut source.

```sh
python -B replay_native.py census window
python -B replay_native.py census tight
python -B replay_native.py census large
python -B replay_native.py census small
python -B replay_native.py check-intervals
python -B audit.py
```

- Native matching and cover [source](census.cpp) and [window](NUCLEUS-window.tsv),
  [tight-cut](NUCLEUS-tight.tsv), [500-million](NUCLEUS-large.tsv), and
  [small-cutoff](NUCLEUS-small.tsv) receipts.
- Independent Möbius [sieve](interval_check.cpp) and [interval receipt](NUCLEUS-intervals-all.tsv).
- [Ledger audit](audit.py) regenerates [REGIONAL_AUDIT.json](REGIONAL_AUDIT.json)
  from the committed receipts.
- [Lean source](RegionalHall.lean), [runner](replay_lean.py), and
  [clean Nucleus replay](NUCLEUS_REGIONAL_LEAN.txt).

For the Lean replay, use Lean 4.35.0 and Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Put the pinned Mathlib
build libraries on `LEAN_PATH`, then run `python -B replay_lean.py`.
All seven modules passed `leanchecker` and all 12 audited declarations
in `RegionalHall` use `propext`, `Classical.choice`, and `Quot.sound`.
