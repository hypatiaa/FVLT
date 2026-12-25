# Fold the unit classes modulo 36

Continue from [signed surpluses modulo 36](MOD36.md). Let V be the sum of the twelve unit-class surpluses vₐ, D their sum of squares and Cᵤ the correlation under multiplication by u. Compare these two upper bounds on V².

* Pick a unit minimizing 6(D + Cᵤ) after observing the vector.
* Fix the subgroup {1, 17, 19, 35}. Add the four entries in each of its three cosets, square each total, add those squares and multiply by three. The representatives are 1, 5 and 7. The grouping is fixed before seeing the vector.

## Seven fresh blocks

The [first implementation](hold29.cpp) tested every integer X from 30,000,001 through 100,000,000. Each [row](hold29.csv) gives the inclusive block end, failures of the minimum bound to stay within X, failures of 6D ≤ X, failures of the subgroup bound to stay within X, then the numerator and cutoff at the highest observed ratio for the minimum bound.

The frozen forecast expected only the minimum bound to stay within X in each block. Both the minimum and the fixed subgroup bound stayed within X in all seven blocks. Even 6D stayed within X in four blocks. The forecast got 10 of 21 block outcomes right.

## Independent computation

A [linear sieve with direct sums of squares](ind29.cpp) covered every integer X from 1,000 through 100,000,000. The [output](ind29.txt) records a peak ratio of 5,592 / 6,227 for the minimum bound and 5,091,048 / 5,240,129 for the subgroup bound. Neither exceeded one. By comparison, 6D exceeded X at 8,954,685 cutoffs.

The programs and finite observations are separate from the kernel replay. An estimate valid for all sufficiently large X remains open. The fixed grouping uses the signed surpluses, so its success in the scan does not establish independent cancellation.

## Lean 4.35.0 and kernel replay

### Fold twelve surpluses into three groups

Fix the grouping before observing the signed vector. The transfer holds at every cutoff. Proving a uniform bound on the three grouped sums remains open.

- [Recover the total from three groups](Fold29.lean#L5) · [replay](Fold29.log) — Group the twelve units modulo 36 into the cosets of {1, 17, 19, 35} represented by 1, 5 and 7. On this band these are the residue pairs ±1, ±4 and ±2 modulo 9. Adding the three group sums recovers the total.
- [Measure the extra cost of folding](Fold29.lean#L9) · [replay](Fold29.log) — Three times the sum of the three squared group totals equals the squared overall total plus the three squared differences between group totals. Those differences measure exactly how much the bound leaves unused.
- [Bound the band with three fixed groups](Fold29.lean#L15) · [replay](Fold29.log) — At every natural cutoff X, the squared signed Möbius band sum is at most three times the sum of the squared group totals. The numerical check through 100 million is separate from this Lean inequality.
