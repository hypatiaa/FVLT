# Signed transport and the limits of matching

Start with the [composite stopping rule](STOPPING.md). For each unresolved integer b write b = a r, with a the stripped part and r the remaining cofactor. An opposite pair can disappear from the signed sum without changing the need to justify its removal from any separate positive ledger.

## What the finite checks measured

The common-cofactor experiment found 74 disjoint pairs across 31,365 sampled clocks. Each used 35 and 37. In a separate run on different heights, folding clocks into 36 coordinates yielded 403,832 extra cross-clock pairs, 400,110 with nonzero contributions. Deduplicating witnesses narrowed 27,709 intervals but gave no new strict sign.

The next experiment allowed a prime exchange through 83. In 178 rows at heights 100003, 220009 and 460021, it found 211,662 nonzero cancelling pairs. The squared residual count exceeded the unresolved population in every row. The signed energy exceeded that population in 104 rows.

These numbers come from external computations. The Lean results below use the hypotheses in each statement. Counting survivors and bounding their signed effect are separate problems. Uniform independent cancellation remains open.

## Lean 4.35.0 and kernel replay

### Pair common cofactors before counting

The pairing acts on actual integers. A small signed sum can survive even when the unmatched count is large.

- [Cancel without knowing the cofactor sign](CommonPair.lean#L4) · [replay](CommonPair.log) — Two stripped parts with opposite Möbius values give opposite contributions when each is coprime to the shared cofactor.
- [Remove disjoint matched pairs](CommonPair.lean#L9) · [replay](CommonPair.log) — An involution that pairs distinct unresolved integers with the same cofactor and opposite stripped signs leaves precisely the signed sum over the remainder.
- [Count the residual terms](BareFloor.lean#L4) · [replay](BareFloor.log) — The absolute Möbius sum over the remainder cannot exceed its cardinality.
- [Restrict candidate products to survivors](ResidualPool.lean#L4) · [replay](ResidualPool.log) — Under the factorization and coverage hypotheses, every surviving composite cofactor contributes a distinct witness whose product belongs to the remaining set.

### Which multipliers fit inside a clock?

The multiplier classification assumes the stated shape restrictions. Larger heights can admit more shapes.

- [Constrain the multiplier ratio](ClockGate.lean#L3) · [replay](ClockGate.log) — For a shared cofactor in clock n at least 12, the two endpoint inequalities force 12b below 13a.
- [Only 35 and 37 fit these shapes](ClockGate.lean#L14) · [replay](ClockGate.log) — When a is one, 35 or at least 55 and b is a prime from 5 through 41, the two ratio inequalities force a = 35 and b = 37.
- [Stop at clock 17](ClockGate.lean#L19) · [replay](ClockGate.log) — The overlap inequality for 35 and 37 fails at every clock from 18 onward.

### Count distinct candidate products

The sign intervals can stay inconclusive even when duplicate witnesses are removed.

- [Construct the least-factor witness](VernierTransfer.lean#L7) · [replay](VernierTransfer.log) — For each nonprime residual cofactor satisfying the sieve conditions, the pool includes a triple with the original product and stripped part.
- [Count each product once](DistinctProducts.lean#L5) · [replay](DistinctProducts.log) — When witnesses cover all nonprime cofactors, distinct products bound their number from above and never outnumber the triples.
- [When filtering reveals compositeness](DistinctProducts.lean#L14) · [replay](DistinctProducts.log) — Under the coverage, factorization and nontriviality assumptions, selecting triples matching the actual integer and its own stripped part identifies precisely the nonprime cofactors.
- [Nest the corrected sign interval](VernierTransfer.lean#L4) · [replay](VernierTransfer.log) — Reducing the capacity on either sign can only move the corresponding endpoint inward or leave it fixed.

### Vernier transport across clocks

These cancellations preserve the folded vector. They do not guarantee separate clock signs or a payment assignment.

- [Reverse the clock sign](VernierFold.lean#L6) · [replay](VernierFold.log) — Reflection about the midpoint of residues zero through 71 preserves the folded phase and negates the clock sign.
- [Shift by 72](VernierFold.lean#L10) · [replay](VernierFold.log) — Adding 72 to a clock keeps its folded phase and sign.
- [Classify equal folded phases](VernierTransfer.lean#L28) · [replay](VernierTransfer.log) — Two clocks share a phase exactly when their residues modulo 72 agree or sum to 71.
- [Cancel a reflected contribution](VernierFold.lean#L12) · [replay](VernierFold.log) — In the same phase, opposite clock-weighted stripped values cancel coordinate by coordinate when both parts are coprime to their common cofactor.
- [Keep the full signed vector](VernierFold.lean#L21) · [replay](VernierFold.log) — A disjoint involution with opposite contributions in every coordinate preserves the sum in every coordinate when the pairs are removed.

### Exchange one prime under reflection

Exact cancellation of selected pairs leaves the total signed energy unchanged. The remaining energy still requires a bound.

- [Reflection can reinforce at height 100003](PrimeExchange.lean#L16) · [replay](PrimeExchange.log) — In row 5051, clocks 96 and 47 share a phase and have opposite signs. The Möbius values at 40837 and 82507 also reverse, giving a sum of two before the outer row sign.
- [Exchange primes over a common factor](PrimeExchange.lean#L4) · [replay](PrimeExchange.log) — If the stripped signs agree, the clock signs reverse and phases match, multiplying the common factor by either prime cancels the contributions under the stated coprimality hypotheses.

### Unmatched integers in narrow intervals

These lower bounds concern counts. They give no lower bound on the absolute signed sum.

- [No room for a distinct multiple](CommonPair.lean#L32) · [replay](CommonPair.log) — In an interval open on the left whose upper endpoint is at most twice its lower endpoint, no positive multiple of a member can stay inside unless it equals that member.
- [Count unavoidable survivors](BareFloor.lean#L10) · [replay](BareFloor.log) — If every integer coprime to Q in the interval survives or has a distinct multiple there, the progression jQ + 1 supplies a lower bound on survivors.
- [Rule out a square-root count for wide intervals](ResidualPool.lean#L32) · [replay](ResidualPool.log) — Given the floor bound and a population no larger than the interval length, a length exceeding 4Q² forces the squared survivor count above the population.
- [Place the upper half inside the row](RowFloor.lean#L4) · [replay](RowFloor.log) — For the specified row, height and numerator ranges, every integer in the upper half satisfies the clock and cutoff inequalities.
- [Extend the count obstruction across clocks](RowFloor.lean#L21) · [replay](RowFloor.log) — With the upper-half eligibility assumption and width above 8Q², the square of the survivor count exceeds every population bounded by the height.

### How sparse must the matching be?

The ratio bounds assume eligibility and U = R + 2M. Here U counts unresolved terms, R survivors and M disjoint pairs. Signed cancellation remains open.

- [Limit losses to one divisor](SparseCount.lean#L7) · [replay](SparseCount.log) — Among L successive terms of the chosen progression, at most floor(L divided by p) + 1 are divisible by a positive p coprime to six.
- [Combine the sieve losses](SparseCount.lean#L33) · [replay](SparseCount.log) — The survivor count plus the sum of the individual loss allowances covers all L indices, even when exclusions overlap.
- [Bound exclusions through 41](SparseRatio.lean#L4) · [replay](SparseRatio.log) — The sum of loss allowances through 41 is at most four fifths of L plus eleven.
- [Keep at least one term per 64 height units](SparseRatio.lean#L19) · [replay](SparseRatio.log) — From height 12000 the progression sieved through 41 retains at least h divided by 64 terms.
- [Common-cofactor matching cannot exhaust the row](SparseRatio.lean#L24) · [replay](SparseRatio.log) — From height 12000, the common-cofactor hypotheses imply 128M ≤ 63U and R² > U.
- [Bound exclusions through 83](ExchangeCount.lean#L6) · [replay](ExchangeCount.log) — The larger sieve has total loss allowance at most nineteen twentieths of L plus 21.
- [Keep at least one term per 300 height units](ExchangeCount.lean#L31) · [replay](ExchangeCount.log) — From height 100000 the progression sieved through 83 retains at least h divided by 300 terms.
- [Prime exchanges still leave too many terms](ExchangeCount.lean#L36) · [replay](ExchangeCount.log) — From height 100000, the extended eligibility assumptions imply 600M ≤ 299U and R² > U.

### Signed balance and transport across heights

The cumulative gain condition restates the endpoint bound until arithmetic supplies an independent estimate. Uniform cancellation remains open.

- [Read the imbalance in each phase](SignedBalance.lean#L10) · [replay](SignedBalance.log) — For integer contributions between −1 and 1, each coordinate total is the number of positive entries minus the number of negative entries.
- [Square the 36 imbalances](SignedBalance.lean#L21) · [replay](SignedBalance.log) — The signed energy equals the sum of the squared differences between positive and negative counts across all 36 phases.
- [Characterize exact cancellation](SignedBalance.lean#L25) · [replay](SignedBalance.log) — For these unit contributions the energy vanishes exactly when the two counts agree in every phase.
- [Follow surviving integers to the next height](HeightTransport.lean#L8) · [replay](HeightTransport.log) — Update the previous vector by adding the changes on shared integers, adding new contributions and subtracting departures.
- [Track the signed cross term](HeightTransport.lean#L21) · [replay](HeightTransport.log) — The new energy is the old energy plus twice the dot product with the change plus the energy of the change itself.
- [Measure the change in excess](HeightTransport.lean#L29) · [replay](HeightTransport.log) — The gain equals the drop in energy above budget. It accounts for the budget change, the signed cross term and the energy of the update.
- [Sum gains across successive heights](HeightTransport.lean#L35) · [replay](HeightTransport.log) — The intermediate excesses cancel. Total gain is the initial energy above budget minus the final energy above budget.
- [When does the final budget hold?](HeightTransport.lean#L46) · [replay](HeightTransport.log) — If cumulative gain covers the initial excess, the final energy is within budget. This implication still needs a separate arithmetic estimate of the gain.
