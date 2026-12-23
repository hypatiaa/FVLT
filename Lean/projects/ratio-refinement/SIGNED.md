# Signed neighboring bins

The [midpoint obstruction](Dual.lean) rules out changing the order of splits on three supplied trees under two simultaneous caps. What if the first pass retains more information?

## Keep a signed residual

For ordered half-sum magnitudes a ≤ c, pair adjoining ratio bins around j/m with |ma − jc| ≤ c. Group rows by b = floor(c/h) with h a positive integer. Record Y = Σc², S = Σe and R = Σ|e| where e = ma − jc. Set k = 2bh + h − 1. Then

    m (2 Σac) = 2jY + kS + Σ(2c − k)e
    |Σ(2c − k)e| ≤ (h − 1) R.

The final error estimate uses absolute values throughout. It requires no cancellation between groups. Round the resulting endpoints inward to even integers, since each cross contribution is even. With m positive, the total width is bounded by 2(h − 1) Σc / m. The signed term places the interval. One can obtain S from m Σa − j Σc. A scan allowed to store the product sum itself could answer directly.

## Three previously difficult cutoffs

Predictions were made with measured widths hidden and the predictor design supplied. There was no training. These are repeated measurements on three known cases. Six separate settings per cutoff use h in {2,4} and m in {4,16,64}. At h = 2 and m = 64 the supplied sums alone guarantee the width cap.

| Cutoff | Rows | Σc | Cap | Predicted width | Measured width | Occupied groups | Singletons |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 46,201,709 | 1,947 | 128,504 | 6,797 | 2,008 | 954 | 1,106 | 697 |
| 46,201,141 | 1,901 | 123,172 | 6,797 | 1,924 | 876 | 1,088 | 706 |
| 57,234,748 | 2,046 | 105,784 | 7,565 | 1,652 | 774 | 1,003 | 595 |

The unsigned comparison bounds |2 Σce| by 2(bh+h−1)R. The stronger comparison intersects this with the ratio interval from X = Σa² and Y for the same groups. At h = 4 and m = 64 the signed intervals fit the cap on all three cases while this stronger unsigned comparison exceeds it. This comparison leaves open whether other decoders could do as well without pairing. The number of singleton groups matters when judging the cost of this pass.

## Evidence and limits

Each setting charges one row visit per survivor, excluding input generation, storage, group processing and validation. Width and visit caps do not by themselves bound signed mass. No uniform cancellation estimate follows. Python generates the inputs. Lean 4.35.0 checks the algebra, the conditional inequalities and the indicated supplied arithmetic. The logs report compiler checks and the axiom queries present in the sources. The masked experiment and data generation are outside those checks.

## Six larger cutoffs with storage charged

The settings are fixed at h = 4 and m = 64. Let n count survivors, g count occupied groups and w denote final width. The joint test requires both w and the bill for visits plus payload to fit floor(√x) separately. Four words per group and two packed words per group pass all six. A stricter follow-up adds width to the same bill. It passes 3 of six with four words and 4 of six with two.

| Cutoff | Cap | n | g | w | n + 4g | n + 2g | n + 4g + w | n + 2g + w |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 73,109,413 | 8,550 | 1,768 | 762 | 3,656 | 4,816 | 3,292 | 8,472 | 6,948 |
| 98,321,267 | 9,915 | 1,919 | 770 | 4,482 | 4,999 | 3,459 | 9,481 | 7,941 |
| 127,410,679 | 11,287 | 2,081 | 1,015 | 6,584 | 6,141 | 4,111 | 12,725 | 10,695 |
| 169,038,419 | 13,001 | 2,036 | 914 | 6,330 | 5,692 | 3,864 | 12,022 | 10,194 |
| 241,903,817 | 15,553 | 3,297 | 1,297 | 11,612 | 8,485 | 5,891 | 20,097 | 17,503 |
| 353,041,357 | 18,789 | 3,611 | 1,524 | 14,894 | 9,707 | 6,659 | 24,601 | 21,553 |

The payload covers only the signed table records. Each packed group occupies 16 bytes. This comparison excludes row generation, indexing, temporary space, validation and runtime. The additive comparison is a separate accounting convention. The field bounds for packing are assumptions in Lean. The finite Python replay checked the packed records against their input values. Lean verifies the supplied charges and cap comparisons. The six cases do not establish growth rates.
### Three larger cutoffs at the same settings

The test keeps h = 4 and m = 64. Both visits plus four words per group and visits plus two words per group fit the cap at all three cutoffs. The width fails at the largest.

| Cutoff | Cap | Rows | Groups | Σ absolute residual | Predicted width | Measured width | Four-word bill | Two-word bill |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 490,071,113 | 22,137 | 4,126 | 1,620 | 228,566 | 20,117 | 18,796 | 10,606 | 7,366 |
| 719,320,417 | 26,820 | 5,744 | 1,917 | 317,435 | 28,528 | 26,546 | 13,412 | 9,578 |
| 1,049,021,083 | 32,388 | 7,095 | 2,152 | 403,176 | 40,218 | 34,200 | 15,703 | 11,399 |

The middle prediction missed a pass by forecasting a width above the cap. At the largest cutoff the observed width exceeds the cap by 1,812. The [failure theorem](Stress.lean) uses this supplied width directly. For any word charge the joint test still requires the width to fit.

For g occupied groups the supplied values satisfy 64w ≤ 6R ≤ 64w + 256g, allowing for inward rounding. A separate sufficient obstruction would require 64 times the cap plus 256g to be less than 6R. That stronger premise fails here. The test leaves open how other summaries behave and whether any uniform estimate holds. The reported predictions and generation of the rows are outside Lean.

### Post-reveal retry at 1,049,021,083

After seeing the failure, keep h = 4 and try one finer table. Discard the first table before the second scan. Count all 7,095 visits in each scan and charge four words per record at peak occupancy. The two options below are alternatives. Neither includes the cost of trying the other.

| Resolution | Second groups | Width | Two scans + peak payload |
|---|---:|---:|---:|
| 64 → 128 | 2,915 | 14,464 | 25,850 |
| 64 → 256 | 3,581 | 5,078 | 28,514 |

Each width and each bill separately fits 32,388. The [two examples in Lean](Retry.lean) verify the supplied inequalities. These choices were explored after the reveal. Nothing here proves that one retry will always suffice.

### Keep the sign inside each bin

The midpoint obstruction assumes fixed information. Change the first pass. Near ratio j/m, record e = ma − jc with its sign. In a band bh ≤ c < bh + h set k = 2bh + h − 1. Subtracting 2jc² + ke from 2mac leaves (2c − k)e. Its size is at most (h − 1)|e|. The signed sum can also be recovered from the first moments.

[Lean · row](Center.lean) · [Compiler log](Center.log)

### A width guarantee from a single sum

If |ma − jc| ≤ c and the band estimates apply, m times the final width is at most 2(h − 1) times the sum C of c. At h = 2 and m = 64 it suffices that C ≤ 32 times the cap. All three supplied totals pass. This controls width. Locating the interval uses the signed information.

[Lean · cap64](Center.lean) · [Compiler log](Center.log)

### Seven passes on three known cutoffs

Across 18 settings on three known difficult inputs, the predicted and measured widths agree on which side of the cap they fall. Seven pass. With h = 2 and m = 64 the predictions exceed twice the actual widths. Each setting uses a separate scan. Lean checks supplied numbers. Storage, group processing and input generation are outside the visit count.

[Lean · prediction](Center.lean) · [Compiler log](Center.log)

### Two words per occupied group

A 24-bit key, a 32-bit code for the signed residual, a 32-bit absolute residual sum and a 40-bit energy fit together in 128 bits. On these field ranges the packed value uniquely determines all four inputs. Checking that real inputs stay in range is a separate task.

[Lean · injective](Storage.lean) · [Compiler log](Storage.log)

### Charge storage as well as visits

Count one visit per survivor and two 64-bit words per occupied group. To fit both caps the width and initial population must each fit, and the groups must use at most half the remaining allowance after visits. This is a charge for the record payload. Indexing, workspace, input generation and processing time are excluded.

[Lean · breakEven](Storage.lean) · [Compiler log](Storage.log)

### Six cutoffs with storage charged

All six supplied cases fit the separate caps for width and visits plus signed table payload, using either four or two words per group. Add width to the same bill and only three pass with four words, four with two. Row generation, runtime, indexing and temporary space are excluded. This finite comparison leaves uniform growth open.

[Lean · six](TableTrial.lean) · [Compiler log](TableTrial.log)

### The width breaks first

At 490,071,113 and 719,320,417 both caps hold. The second width leaves 274 units. At 1,049,021,083 the width is 34,200 against 32,388, although visits plus four words per group cost only 15,703. No packing change can repair this measured width with the same decoder. These are supplied cases for h = 4 and m = 64. Other settings and uniform bounds remain open.

[Lean · extension](Stress.lean) · [Compiler log](Stress.log)

### After reveal, retry at finer resolution

After the width failure at 1,049,021,083, discard the first table and charge both scans. Changing m from 64 to 128 gives width 14,464 and a bill of 25,850. Trying 256 instead gives 5,078 and 28,514. Both alternatives fit the separate caps of 32,388. These are post-reveal choices on one supplied case. No general retry guarantee follows.

[Lean · example128](Retry.lean) · [Compiler log](Retry.log)

