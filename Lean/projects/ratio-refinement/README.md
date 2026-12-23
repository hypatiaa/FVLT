# Same-sign rows and removable uncertainty

For a pair of half sums with the same sign, order the magnitudes as a ≤ c. Their signed cross contribution is positive, 2ac. Group these rows by the ratio a/c and retain the two sums of squares X and Y in each group. Refinement splits a group at its midpoint. The saving is the old interval width minus the combined widths of both children.

The JEPA experiment masks the children, predicts the saving per row from the parent, then reveals the children. Its score uses thousandths of a width unit per visit. The cost counts the initial rows and every row revisited by a split. The target is at most floor(√x) visits at cutoff x. This is distinct from bounding signed mass. Independent cancellation remains open.

## What Lean checks

Lean 4.35.0 compiled each file separately using Init. Run `lean +leanprover/lean4:v4.35.0 FILE.lean` in this directory. The companion logs record the compiler result, source digest and any axiom queries present in that file. No independent kernel replay is claimed. The arithmetic row generator, model predictions, masking protocol and freshness of the cutoffs are outside these proofs. Finite checks use the lists or summaries embedded in Lean. Each conditional bound requires its stated assumptions.

### Locate the missing cross term

Given pairs (a,c) with i c ≤ m a ≤ (i+1)c, the two sums of squares bound the scaled cross term 2 Σ ac. For positive m and nonnegative i the scale is positive. Add the within-half contribution to bound signed excess.

[Lean · bin](PhaseCross.lean) · [Compiler log](PhaseCross.log)

### What splitting can save

Two integer bounds whose squares fit the separate products of nonnegative energies have a sum whose square fits the pooled product. Taking floor square roots shows that the upper estimate cannot increase on splitting. The saving may be zero.

[Lean · mergeBound](Merge.lean) · [Compiler log](Merge.log)

### An allowance for revisiting rows

Let n be the initial population and let r list revisits by depth. Suppose each depth two levels later costs at most one quarter as much. If 3n plus four times the sum of the first two revisit counts fits three times the budget, total visits fit the budget. This decay hypothesis fails on some samples.

[Lean · sufficient](Budget.lean) · [Compiler log](Budget.log)

### A persistent ratio in unrestricted rows

For any natural C, choose a population n of identical rows with ratio 1/3. The rounded lower estimate for the cross product stays below 3n through depth 5C. Charging every copy at each split would exceed C times the square root of (5n)². Whether the arithmetic produces such rows remains separate.

[Lean · obstruction](Adaptive.lean) · [Compiler log](Adaptive.log)

### One visit over at 2,747,079

For the supplied counts, widest first costs 1,658 visits against a cap of 1,657. Width per row costs 1,596. Both supplied intervals contain 476. The comparison was made after observing the overrun.

[Lean · contrast](Contrast.lean) · [Compiler log](Contrast.log)

### Width per row on 24 fresh cutoffs

All 24 supplied visit totals fit the square-root cap. Width per row costs fewer visits than widest first in 20 cases. The totals are 22,610 and 23,031. Lean checks the counts supplied to it.

[Lean · sample](Frozen.lean) · [Compiler log](Frozen.log)

### The sign is settled before the overrun

At 46,201,627 both initial endpoints are negative. Narrowing the interval to width 6,662 costs 8,522 visits against 6,797 allowed. Lean checks the arithmetic and the 44 split choices on supplied bin data. This rules out the unit cap for this trace. A larger uniform constant remains possible.

[Lean · excess](Trace.lean) · [Compiler log](Trace.log)

### A conditional charge for each split

Suppose each winner beats an available bin of width at least k per row, k positive, and its children keep at most half its width. If total width removed is at most w, revisits cost at most 2w/k. Add the initial population and check the resulting budget. The hypotheses need separate justification.

[Lean · enough](PerRow.lean) · [Compiler log](PerRow.log)

### Can the parent predict the saving?

Two lists of three rows have the same energies 6 and 275, width 32 and sum of products 40. Splitting at ratio 1/8 removes 28 units from one and 30 from the other. No function of those five readings recovers the exact saving on all such lists. These are abstract rows.

[Lean · impossible](Removable.lean) · [Compiler log](Removable.log)

### When predicted gains pay for the visits

Suppose the best gain per visit clears k plus twice the error in thousandths, and the chosen score loses at most twice that error on every split. If its score times visits is covered by 1,000 times the width removed, a total saving cap W and k n + 1,000 W ≤ k √x suffice for the visit budget when k is positive. The arithmetic hypotheses are open.

[Lean · sufficient](Removable.lean) · [Compiler log](Removable.log)

### Three overruns on sixteen cutoffs

Summing initial rows and split populations gives 43,263 visits with predicted saving per row. Supplied costs for current width per row and widest first total 43,287 and 44,163. Each policy exceeds the unit square-root cap three times on these sixteen cutoffs. Lean does not derive the populations from the cutoffs.

[Lean · costComparison](Gains.lean) · [Compiler log](Gains.log)

### No split order fits both caps

At 46,201,709, 46,201,141 and 57,234,748 no plan on the supplied midpoint trees keeps both visits and final width at or below floor(√x). At each bin the lower cost is the smaller of stopping at 100 times the width or paying p per row and continuing into both children. Including initial visits, that cost exceeds (100+p) times the cap. Lean checks the three trees of four bins each and the obstruction. Python supplied the trees with zero-width leaves pruned. Other splits, other costs and larger constants remain open.

[Lean · impossible](Dual.lean) · [Compiler log](Dual.log)

## Additional finite checks

- [Adaptive24Score](Adaptive24Score.lean) · [Compiler log](Adaptive24Score.log)
- [PerRow241Score](PerRow241Score.lean) · [Compiler log](PerRow241Score.log)
- [Removable241Score](Removable241Score.lean) · [Compiler log](Removable241Score.log)
- [Samples](Samples.lean) · [Compiler log](Samples.log)
- [Signs](Signs.lean) · [Compiler log](Signs.log)
- [VisitCount](VisitCount.lean) · [Compiler log](VisitCount.log)

## Follow-up

[Signed neighboring bins](SIGNED.md) changes the first-pass readings after the midpoint obstruction.
