# Pairing neighboring prime counts

## Neighboring occupation levels

Group the squarefree integers coprime to six in (X/2, X] by their number of prime factors. An edge joins any two integers at neighboring levels. This relaxed graph can have more edges than a transport rule that also requires particular divisor edits. Each integer is available once. Adjacent levels have opposite Möbius signs.

[Eight finite cutoffs](results28.csv) compare pairings across edges whose lower level is odd, edges whose lower level is even, and the union after reassigning partners. The three columns count unmatched integers. V records the signed sum. The phaseUnion column allows only pairs within one residue modulo 36. The phaseFloor column sums the absolute imbalances of those residue classes. The final columns give the populations at each prime count.

At X = 570,001 the two families individually left 35,500 and 43,980 integers. Their union left 26. Requiring the same residue left 708, including 367 positive and 341 negative terms. At all eight cutoffs the unrestricted remainder equaled the absolute signed imbalance. The prediction that the same-residue count would exceed √X failed on four cutoffs. These are finite observations. Knowing the level counts already determines the signed sum.

Lean checks the count identities and the cancellation of supplied disjoint actual pairs. The numerical observations, the existence of a suitable arithmetic matching under stricter transport rules, and a uniform bound on the remaining imbalance are outside those proofs.

## Lean 4.35.0 and kernel replay

### Pair neighboring prime counts on the Möbius band

The count model allows every partner in the next level. The band identity needs disjoint actual pairs. A uniform estimate for the remaining imbalance is open.

- [Keep the squarefree integers in the band](Ledger28.lean#L8) · [replay](Ledger28.log) — Summing the coefficient c over X/2 < n ≤ X gives the Möbius sum over just the squarefree integers in that band coprime to six.
- [One more prime reverses the sign](Ledger28.lean#L18) · [replay](Ledger28.log) — Two active integers whose prime factor counts differ by one have opposite Möbius signs. Neither integer needs to divide the other.
- [Cancel each actual pair once](Ledger28.lean#L24) · [replay](Ledger28.log) — Suppose an injection sends each selected active integer to an active integer with one more prime factor. If the source and image are disjoint, removing both leaves the signed band sum unchanged.
- [Pair from the outside toward the peak](Merge28.lean#L19) · [replay](Merge28.log) — For level counts that decrease away from a peak, the outward list has alternating sum equal to the count carried inward. This remainder fits in the next larger level, and the population is twice the pairs plus that remainder.
- [Combine both slopes at the peak](Merge28.lean#L31) · [replay](Merge28.log) — When both slopes decrease weakly away from a peak, twice the joined pair count plus the absolute alternating imbalance equals the whole population.
- [Bound every feasible list of pair counts](Merge28.lean#L49) · [replay](Merge28.log) — For adjacent levels, every feasible list of pair counts is bounded above by the greedy total when the two starting carries are zero. The general inequality also accounts for different starting carries.
- [A single peak can leave one in five](Ledger28.lean#L39) · [replay](Ledger28.log) — The abstract counts n, 3n, n have a single peak for n positive and leave an absolute imbalance of n. The shape alone cannot bound the imbalance on a square-root scale. Whether such counts arise in the arithmetic band is a separate question.
