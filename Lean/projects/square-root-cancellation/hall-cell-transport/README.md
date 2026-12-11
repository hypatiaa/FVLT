# A fixed adjacent-cell bound for the joint Hall charge

At radius \(R=1.151\sqrt X\), a fixed graph that uses only same-cell and adjacent-cell edges certifies the per-side square-root budget at all 12 tested cutoffs through 500 million. It also certifies **all 1,000,001 cutoffs** in the peak window via 41 block certificates. The uniform weighted cut inequality for this fixed graph remains open. All band populations use actual Möbius signs. No RH or GRH assumptions were used.

## The fixed graph

Pair the globally ordered nonzero coprime-six support as in policy 3 and keep the same-sign pairs whose denominators lie in the band. A shell \((q,r)\) uses center \(\sqrt{qr}\), sign \(\mu(q)=\mu(r)\), and its original primitive rank. Partition the center axis from zero into half-open cells of width \(w\le R/2\). The native calculation uses \(w=2^{-16}\lfloor 2^{16}R/2\rfloor\). Integer coordinates and the exact policy-3 distance predicate certify the edges.

Group by sign, rank and cell. Keep a complete group edge precisely when the ranks are policy-3 compatible and the cell indices differ by at most one. Every pair of shells across such an edge is at distance at most \(2w\le R\). An integral capacity flow assigns distinct demand shells and distinct supply shells to its group edges, and then pairs them within each complete edge. Thus the group optimum is a **lower** bound on the original matching size, and the remaining per-side population is an **upper** bound on the original Hall deficit. The native program verifies conservation, integral capacities, and equality of the flow and a weighted cover.

Lean proves that the weighted group cut formula is exact for these complete group graphs and that any group cap transfers to the original graph when its edges are contained there. It checks the real adjacent-cell radius inequality and the general loss bound for a pair of cell diameters. The calculation of the actual group populations and the finite flow/cover certificates is native. [Lean source](CellTransport.lean) · [Nucleus replay](NUCLEUS_LEAN.txt)

## Finite checks

The table uses \(K=\max(d_+,d_-)\) in shell units. The isolated-cell control keeps the same rank rules but uses cells of width \(R\) rounded down and allows no edge across cells.

| Cutoff | Original exact \(K\) | Adjacent-cell \(K\) | Isolated-cell \(K\) | \(\lfloor\sqrt X\rfloor\) |
| ---: | ---: | ---: | ---: | ---: |
| 50,000,000 | 2,122 | 3,748 | 32,626 | 7,071 |
| 73,791,943 | 2,377 | 4,390 | 44,245 | 8,590 |
| 100,000,000 | 1,231 | 3,561 | 53,881 | 10,000 |
| 170,000,000 | 2,187 | 5,173 | 81,878 | 13,038 |
| 259,573,633 | 3,233 | 6,838 | 110,102 | 16,111 |
| 350,000,000 | 2,981 | 7,553 | 139,325 | 18,708 |
| 500,000,000 | 2,063 | 7,229 | 177,930 | 22,360 |

At the peak, 52,616 occupied groups represent 2,802,201 shells. The exact group flow matches 1,397,395 pairs at \(R\). The native original optimum is 1,399,408. The returned group flow routes 1,161,813 pairs across cell boundaries. The FVLT `RankShellTransport` replay independently supplied the original exact comparison at the tight 259-million checkpoint. The isolated-cell control exceeds the unit budget at all 12 tested cutoffs, including the early 4.5-million and 5.001-million controls.

For the entire window \([73{,}291{,}943,74{,}291{,}943]\), in each block \([l,h]\) build the matching only on shells present at **every** cutoff of the block. Use radius \(R(l)\). The resulting matching is valid throughout the block. Count each sign in the larger set of shells present at **some** cutoff in the block to bound the two deficits. The weakest of the 41 normalized bounds is \(5{,}820/\sqrt{73{,}766{,}943}\), below 0.678. This certifies every point of the window and uses one grid width per block. [Point receipts](NUCLEUS-ledger.tsv) · [Whole-window receipt](NUCLEUS-window.tsv) · [Audit](CELL_AUDIT.json)

## An explicit arithmetic inequality

Write \(P_{j,r},N_{j,r}\) for the two populations of rank \(r\) in cell \(j\). A forward group cut is a mask \(S_j\) of selected occupied demand ranks in every cell. Write \(T(S)\) for the set of policy-3 supply ranks reached by the mask. With masks set to the empty set outside the band, its exact charge is

\[
\sum_j \left[P_j(S_j)-N_j\bigl(T(S_{j-1}\cup S_j\cup S_{j+1})\bigr)\right]
=\sum_j B_j(S_j)-\sum_j E_j,
\]
where \(P_j\) and \(N_j\) sum the appropriate rank counts,
\(B_j(S)=P_j(S)-N_j(T(S))\), and
\[
E_j=N_j\bigl(T(S_{j-1}\cup S_j\cup S_{j+1})\setminus T(S_j)\bigr).
\]
The union counts every neighbor once, even if different ranks and both adjacent cells reach it. Reverse the sign populations and transpose the rank table for the other cut. The cut maximization now uses this explicit nearest-neighbor functional of the actual Möbius rank counts. A uniform upper bound of order \(X^{1/2+\varepsilon}\) for its maximum in both orientations would give the original `UniformHallCap`.

| Reverse cutoff | Net same-cell term \(\sum B_j\) | Distinct fresh supply \(\sum E_j\) | Exact joint charge of the adjacent-cell graph |
| ---: | ---: | ---: | ---: |
| 73,791,943 | 7,400 | 3,010 | 4,390 |
| 259,573,633 | 15,772 | 8,934 | 6,838 |
| 500,000,000 | 18,480 | 11,251 | 7,229 |

## Where the proof stalls

Define the signed prefix potential \(F_j(S)=\sum_{i\le j}B_i(S)\) for each constant rank mask. With the mask after the last cell empty, summation by parts gives
\[
\sum_j B_j(S_j)=\sum_j\big(F_j(S_j)-F_j(S_{j+1})\big).
\]
The natural pointwise proposal that each positive jump is paid by the fresh supply in the adjacent cells is false on the actual maximizing cut. At the peak one interior reverse switch has jump **38,405** and only **51** fresh neighbors in both cells combined. Across that cut the positive prefix jumps total 662,261 and the negative jumps total −654,861. Even giving each switch both neighboring credits, which can reuse a credit, leaves 248 locally unpaid positive jumps. At 500 million the corresponding signed totals are 4,780,280 and −4,761,800. Bounding absolute jumps separately discards the cancellation already present in the arithmetic.

This pins down an aggregate requirement for the direct attack. Control the **signed sum of rank-mask changes minus the distinct fresh supply**, uniformly over maximizing mask paths. An amortized estimate on groups of switches or an explicit global assignment could suffice. Isolated-cell estimates and pointwise prefix-jump payments are both inadequate at finite cutoffs. There is currently no uniform estimate for the joint functional.

## Reproduction

From this directory, run the commands below. The native programs need a
C++20 compiler and enough memory for the chosen cutoffs. They write
output to stdout. The runner uses the exact cutoff list saved in the
ledger and checks the source SHA-256 digests against the Nucleus receipts.

```sh
python -B replay_native.py ledger
python -B replay_native.py window
python -B audit.py
```

- [Native cell solver](cell_transport.cpp), [whole-window driver](window.cpp),
  [point receipts](NUCLEUS-ledger.tsv), and [whole-window receipt](NUCLEUS-window.tsv).
- [Ledger audit](audit.py) regenerates [CELL_AUDIT.json](CELL_AUDIT.json)
  from the two receipts and the original [regional](../hall-regional-charge)
  and [reverse](../hall-reverse-peak) full-graph certificates.
- [Lean source](CellTransport.lean), [replay runner](replay_lean.py), and
  [clean Nucleus replay](NUCLEUS_LEAN.txt).

For the Lean replay, use Lean 4.35.0 and Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Put the pinned Mathlib build
libraries on `LEAN_PATH`, then run `python -B replay_lean.py`.
All seven source modules match the hashes recorded in the Nucleus receipt.
The six audited declarations use `propext`, `Classical.choice`, and
`Quot.sound`.
