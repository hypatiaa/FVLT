# Primitive conductors and the middle strip

The strip is 1/2 < Re(s) ≤ 7/8. [Primitive.lean](Primitive.lean) reduces nonvanishing there to primitive characters, including conductor one. [StripGate.lean](StripGate.lean) connects this to EveryCharacter **assuming RightStrip**. Neither proves the missing nonvanishing. [Loss.lean](Loss.lean) shows why deleting Euler factors can preserve nonvanishing while losing any conductor-independent positive lower bound along a fixed real argument in (0,1).

## Two orders of quantification

For integer X, let U count squarefree integers n coprime to 6 in (X/2, X]. Let V sum μ(n)χ(n) on the same band.

* **Choose χ after X.** [Align](Align.lean) and [Band](Band.lean) prescribe finitely many prime values via quadratic reciprocity. [Obstruction](Obstruction.lean) obtains V = U for arbitrarily large prime conductors and [Count](Count.lean) supplies U ≥ X/24 for X divisible by 12. This rules out a common sublinear envelope starting at a common threshold over all such characters.
* **Fix χ first.** [Fixed](Fixed.lean) gives arbitrarily late negative terms. [Loss38](Loss38.lean) goes further. Given primes 150 ≤ a < b ≤ 1.02a with χ(a) = −χ(b), put k = floor(X/(12b)). For X ≥ 2400b, at least k/8 squarefree cofactors m survive the exclusions. The disjoint pairs am and bm lie in the same band and cancel. Thus |V| + k/4 ≤ U. The prime pair is an explicit input and both the threshold and the saving depend on it.

[Boundary39](Boundary39.lean) proves that for fixed primes 150 ≤ a < b and prime q ≥ 150 distinct from a, arbitrarily large X have at least X/(4225ab) squarefree band entries coprime to 6q divisible by a but not b for which swapping a to b overshoots X. This obstructs a power saving by counting survivors of a fixed first exchange chosen by occupancy without retry. The theorem counts exits. It does not bound their signed sum or address moving first pairs.

[Exchange39](Exchange39.lean) proves that all those exits survive for every list after the fixed first swap. Separately, when the maps are commuting involutions that negate weights on the entries they move, the sum on a finite set reduces to the fixed and escaping entries. The abstract hypotheses of this identity are not asserted for arbitrary prime swaps on all naturals.

[Order39](Order39.lean) proves the signed exit sum is invariant under permutations of the same commuting involutions reversing moved weights. It does not assert that the exit sets coincide or that their common signed sum is small.

[PrimePairSwap](PrimePairSwap.lean) proves exact cancellation by first occupancy for a list of disjoint prime pairs, coprime to six with opposite nonzero values. QuadChar models completely multiplicative values in {−1,0,1} with value 1 at 1. Appending more pairs shrinks the unhit set but preserves all previous exits. A bound C X^θ on the combined counts at every positive integer height implies a bound of the same order on the cumulative sum restricted to integers coprime to six, for θ > 0. A power saving needs θ < 1 and the count hypothesis. Neither is derived. [Replay](PrimePairSwap.log).

The second estimate still has a linear upper bound. Independent cancellation and the complex middle strip remain open. Neither band argument assumes a principal-window estimate.

## Replay

[Kernel replay and source hashes](Replay.log) · Lean 4.35.0. Reuse Mathlib, [ZeroDomains](../ZeroDomains.lean), [FourierMap](../FourierMap.lean) and [CrystalBridge](../../farey-character-bridge/CrystalBridge.lean) on the import path. Compile the thirteen modules in log order, each with `lean -o NAME.olean NAME.lean`, then run `leanchecker NAME`. The Comparator check is an application of the replayed theorem.

[Prime occupation, signed layer sums and parity](Occupation40.md) extends the prime-pair analysis. Replay Parity40, Character40 and LayerBalance after the original modules. Their individual logs and theorem hypotheses are linked in the study.

[Returning to the signed endpoint](Endpoint41.lean) imports Character40. [Replay log](Endpoint41.log).

[Cost of restoring signs](Price41.lean) imports Endpoint41 and Count. [Replay log](Price41.log).

[The square support identity](Collapse41.lean) imports Parity40. [Replay](Collapse41.log).

[The occupation polynomial](PolyParity.lean) imports LayerBalance. [Replay](PolyParity.log).
