# Farey mediants, real distance and prime depth

[Earlier dyadic experiment](../farey-depth/README.md) · [Signed intervals](../ratio-refinement/SIGNED.md) · [Masked predictions](predictions.csv) · [Original measurements](data.csv) · [Post-reveal measurements](alt.csv)

## Frozen comparison

The Farey sequence of order 12 gives 46 parents. Each adjacent pair a/b and c/d has center j/m = (a+c)/(b+d). Splitting at that mediant gives two children, each centered at its own mediant. Boundary values belong to the interval on the right except at 1.

For a survivor x/y the real score sums y times the ordinary distance to the center, or |mx − jy| / m. The hybrid score multiplies each contribution by D+1 where D counts prime factors with multiplicity of gcd(720720, |mx − jy| / gcd(x,y)). Zero gaps contribute zero. Both rankings select twelve parents, breaking ties to the left. The selectors use neither the child widths nor the exact cross terms. Unsplit summaries were available for numerical forecasts. All six hybrid width forecasts were high.

The signed interval decoder keeps band height h = 4 fixed for this comparison. The width and the bill must each fit floor(√cutoff). The bill counts two scans of n survivors, 47 packed endpoints, 46 scores, one split mask and four 64-bit words per occupied group. This gives 2n + 94 + 4g. It excludes generation, temporary storage, indexing, validation and runtime.

## Widths and post-reveal controls

The first three width columns after the cap use h = 4. Best means retrospectively keeping every positive gain at this single level. That comparison has access to the outcomes. Its displayed bill excludes the cost of discovering the best set. The last three columns use h = 2 **after reveal**. Each run has a standalone cost. These are not retries with earlier scans charged.

| Cutoff | Cap | Real 4 | Hybrid 4 | Best 4 | Real 2 | Hybrid 2 | Unsplit 2 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 176,549,213 | 13,287 | 11,122 | 11,122 | 10,286 | 3,146 | 3,146 | 3,874 |
| 368,715,233 | 19,201 | 17,894 | 17,894 | 15,968 | 4,854 | 4,854 | 6,282 |
| 587,409,617 | 24,236 | 22,962 | 23,012 | 20,394 | 6,412 | 6,426 | 8,098 |
| 822,953,471 | 28,687 | 39,954 | 39,954 | 36,058 | 11,602 | 11,602 | 14,698 |
| 1,043,189,027 | 32,298 | 38,820 | 38,820 | 34,908 | 11,218 | 11,218 | 14,090 |
| 1,310,728,319 | 36,203 | 61,452 | 61,452 | 56,676 | 18,632 | 18,632 | 22,762 |

In the supplied tables only the height-four comparison was frozen. The smaller height permits more occupied groups. For these cases their payload still fits even when the unsplit control is charged the full two-scan overhead. This gives no evidence of a necessary depth advantage and no uniform square-root theorem.

## Proof scope

Each module compiles separately with `lean +leanprover/lean4:v4.35.0 FILE.lean`. Compiler logs include the source digest and the displayed axiom checks. Formation of the Farey data, arithmetic row generation, masking and measurements are external to Lean. The bounds on all selections require the given additive parent gains. The post-reveal unsplit inputs are listed in [Unsplit.lean](Unsplit.lean).

### Split the Farey interval itself

Use the 46 adjacent pairs of the Farey sequence of order 12. Each split inserts the mediant. If bc − ad = 1, the two children also have determinant one. This experiment replaces the equal dyadic bins in the previous trial.

[Lean · split](Geometry.lean) · [Compiler log](Geometry.log)

### Read both endpoint distances

For x/y inside the parent interval set L = bx − ay and R = cy − dx. Then y = dL + bR and x = cL + aR. The signed offsets from the parent and two child centers are L − R, 2L − R and L − 2R.

[Lean · coordinates](Geometry.lean) · [Compiler log](Geometry.log)

### When is the new center closer?

On the left side with L ≤ R and positive denominators, the child improves ordinary distance exactly when (4b + 3d)L < (3b + 2d)R. Exchange the sides for the right child. This tests distance alone. A narrower signed interval needs separate evidence.

[Lean · closer](Geometry.lean) · [Compiler log](Geometry.log)

### Choose twelve of 46 parents

At band height four both selectors pass three of six cases. All twelve bills fit. Weighting distance by one plus prime depth changes the selected set only at 587,409,617. It saves 36 words there but adds 50 units of width. Lean checks the supplied bills and overall pass count.

[Lean · finite](Trial.lean) · [Compiler log](Trial.log)

### Even choosing every helpful split falls short

With independent additive gains, no selection can save more than the sum of positive gains. At height four, the best possible widths at the last three cutoffs are 36,058, 34,908 and 56,676. Each exceeds its cap. The three Lean certificates use supplied gain lists at one level.

[Lean · ceiling](Trial.lean) · [Compiler log](Trial.log)

### After reveal, halve the band height

As a follow-up, set the band height to two and retain the same ranking rules. Both now fit the separate width and visit-plus-storage caps on all six cases. Each run stands alone. These measurements are outside the frozen comparison.

[Lean · joint](Post.lean) · [Compiler log](Post.log)

### What if no parents split?

After reveal, the same six cutoffs pass at height two even without splitting. The supplied widths fit and both the one-scan and conservative two-scan bills fit. The data therefore do not establish that depth or splitting was necessary. Uniform growth remains open.

[Lean · noSplit](Unsplit.lean) · [Compiler log](Unsplit.log)

