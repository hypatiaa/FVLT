# The reverse Hall cut at the −2,739 excursion peak

With policy 3 and radius \(R=(1151/1000)\sqrt X\), the inclusion-minimal maximizing reverse cut at \(X=73{,}791{,}943\) has **702,262 negative shells and 699,885 distinct positive neighbors**. Its exact Hall deficit is **2,377**, below the per-side budget \(\lfloor\sqrt X\rfloor=8{,}590\). The calculation starts from the actual Möbius signs in \(X/2<n\le X\), \((n,6)=1\), and uses no RH or GRH assumption.

## The reverse cut and its supply

The native replay reconstructed the policy-3 graph on the globally paired squarefree denominators, using centers \(\sqrt{qr}\) and exact distance comparisons. An admissible matching and a vertex cover both have size 1,399,408. There are 1,400,416 positive shells and 1,401,785 negative shells, so

\[
d_+=1{,}008,\qquad d_-=2{,}377,\qquad
V=2(d_+-d_-)+B=-2{,}739,\qquad B=-1.
\]

The replay also sums the actual band coefficients directly and checks this identity. The signed population correction \(N-P=1{,}369\) separates the two exact Hall deficits here.

| Primitive rank | Selected negative shells | Distinct positive neighbors of this target rank |
| ---: | ---: | ---: |
| 2 | 86,894 | 31 |
| 4 | 326,442 | 445,871 |
| 6 | 269,127 | 231,364 |
| 8 | 19,666 | 22,541 |
| 10 | 133 | 78 |
| **Total** | **702,262** | **699,885** |

Each positive shell is recorded once, with a mask of the negative ranks reaching it. In particular, 445,721 rank-4 positive shells are reached by all three negative ranks 2, 4, and 6. Counting by incident source rank and adding would report 1,615,199 neighbors, including 915,314 duplicate incidences.

For example, take \(L\) to be the selected negative rank-2 and rank-6 shells and \(T\) the other selected negatives. Their neighborhoods share 466,837 positive shells. Charge \(T\) with its 468,489 neighbors first, then count the 231,396 remaining distinct neighbors of \(L\). The exact charge is

\[
(346{,}241-468{,}489)+(356{,}021-231{,}396)
=-122{,}248+124{,}625=2{,}377.
\]

The two counts using the full neighborhoods separately would sum to \(-464{,}460\). The one-time reservation is essential even at this single cutoff.

## Which reverse cut is being measured

For a maximum matching, let \(U\) be its unmatched negatives. Every reverse cut \(A\) satisfies \(|A|-|\Gamma_-(A)|\le |U|\) because the matched demand in \(A\) has distinct matched neighbors. Equality forces \(U\subseteq A\) and requires the matched negative partner of every neighbor of \(A\) to lie in \(A\). Starting from \(U\) and repeatedly applying that requirement gives the unique inclusion-minimal maximum cut. A reached unmatched positive would give an augmenting path. Thus the closure itself attains \(|U|\).

The replay independently counts the complementary cut from forward reachability. It has 709,790 demands and 707,413 distinct neighbors, also giving 2,377. The additional 7,528 demands come with exactly 7,528 additional neighbors. The Lean dual-cut reduction explains the reverse maximum from a forward extremizer. The points here were checked by native matching and cover certificates. [Lean dual-cut reduction](https://github.com/hypatiaa/FVLT/blob/6637e7eb8299b8fc999f76f5dd507406332b43fd/Lean/projects/square-root-cancellation/hall-cluster-census/DualHallCut.lean)

Splitting the minimal cut at consecutive demand-center gaps larger than \(2R\) gives 24 geometric regions with disjoint supply. The largest charge is 950, the next is 806, and every region has positive charge. Indeed a negative charge would improve the maximum upon deletion, and a zero charge would contradict inclusion-minimality. The corresponding complement cut has one extra region with zero charge.

## Larger cutoffs and the uniform frontier

The accompanying audit records seven fresh Nucleus solves and eight Scout profile rechecks through 500 million. The larger Scout entries reconstruct the complementary reverse cut from its saved forward cut and verify the population correction. They carry no newly measured source-rank overlap or minimal-region counts. All 15 entries fit the unit per-side budget. The million-cutoff Nucleus window around the peak separately certifies the per-side cap at every cutoff in that window with an upper envelope.

| Cutoff \(X\) | Forward deficit | Reverse deficit | Per-side budget | Evidence |
| ---: | ---: | ---: | ---: | :--- |
| 73,791,943 | 1,008 | 2,377 | 8,590 | Nucleus exact |
| 100,000,000 | 1,231 | 869 | 10,000 | Nucleus exact |
| 170,000,000 | 1,979 | 2,187 | 13,038 | Nucleus exact |
| 259,573,633 | 3,031 | 3,233 | 16,111 | Scout profile recheck |
| 450,000,000 | 2,264 | 3,362 | 21,213 | Scout profile recheck |
| 500,000,000 | 1,824 | 2,063 | 22,360 | Scout profile recheck |

For a chosen reverse region \(I\), write \(A_I\) for its selected negative shells, \(T_I\) for its selected other-rank demand, and \(L_I\) for its selected ranks 2 and 6. The joint charge on that same cut is

\[
|T_I|-|\Gamma_-(T_I)|
+|L_I|-|\Gamma_-(L_I)\setminus\Gamma_-(T_I)|.
\]

The needed arithmetic estimate bounds the **sum of these positive joint charges** across the minimal maximizing reverse cut, with the forward side controlled as well. Equivalently, for the whole assignment route the missing statement is

\[
\forall\varepsilon>0\ \exists C_\varepsilon\ \forall X\ge1,\qquad
K(X)=\max(\delta_+(X),\delta_-(X))\le C_\varepsilon X^{1/2+\varepsilon}.
\]

Spatial separation gives disjoint supply between regions. It allows on the order of \(X/R\) regions, and a region itself can have a long chain of centers and much larger populations. An \(O(R)\) bound per region combined with the packing count would give only an \(O(X)\) bound. At the peak, the exclusive-supply split on the selected cut leaves opposing terms of order \(10^5\). Their small difference depends on how the actual signs populate the **same** regions and rank intervals. The current method gives no uniform estimate for those differences with the worst family reselected at each cutoff. Using the exact population correction alone would require independent control of \(N-P=(B-V)/2\), the signed band sum in another form.

## Reproduction

From this directory on Linux, place the two C++ sources together in a
temporary directory and build the native solver with a C++20 compiler.

```sh
src="$PWD"
scratch="$(mktemp -d)"
cp "$src/reverse.cpp" "$src/../../../../tools/fvlt-fourier/rank_transport_policy3_base.cpp" "$scratch/"
cd "$scratch"
g++ -O3 -std=c++20 reverse.cpp -o reverse
./reverse 73791943 68226537 77774198 6494029 50000000 100000000 170000000
```

- [Raw Nucleus receipt](NUCLEUS_REVERSE.tsv) gives source hashes, the compiler, each distinct-neighbor mask, and every geometric region of each cut.
- [Audit script](audit.py) regenerates [checked totals](REVERSE_AUDIT.json) from the Nucleus receipt and the eight included [Scout profiles](scout-profiles). Run it with `python -B audit.py` in this directory.
- [Nucleus million-cutoff receipt](../hall-reselection/NUCLEUS-slot_peak.tsv) and [Lean moving-cut identity and replay](../hall-reselection/README.md).
