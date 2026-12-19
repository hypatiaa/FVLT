# Shared primes and the first signed row increment

[Definition and prior work](../../square-root-cancellation/signed-junction/KNOT.md) · [Lean](RowTest.lean) · [Replay](row.log) · [Row CSV](rows.csv) · [Cutoff CSV](cutoffs.csv)

Use h = floor(sqrt(3x)), and u(d,e) from the pinned Knot kernel with the restricted Möbius weights. For each small factor d, split the ordered off-diagonal products into S (gcd(e,f)>1) and R (coprime). The row increment is B = S + R = (sum u)^2 − sum u². B₀ sums B over d. Nothing here uses V or a principal-window bound.

## What Lean checked

For every prime p>11 set d=5p, e=7p, f=11p. At x=48p² the two kernel cells are 8 and 5. At x=147p² they are 25 and 16. The two ordered products together contribute −10 and +24 respectively. Both signs occur at arbitrarily large scales for identical prime incidence. This is a pair statement. Separately at x=1045, h=55, d=19 the whole row contributes +230, including +50 shared and therefore +180 coprime. No universal rowwise compensation follows. The positive_budget theorem gives a sufficient condition via the sum of positive row increments. It does not estimate that sum.

Eight new statements passed leanchecker and the axiom check on Nucleus. For local replay use the pinned Lean and Mathlib from row.log and compile [Knot.lean](../../square-root-cancellation/signed-junction/Knot.lean) first, then RowTest.lean. The source is from hypatiaa/FVLT at 52ba67ed96d285d2733e378f71d5f7effdb2c25e under Lean/projects/square-root-cancellation/signed-junction.

## Masking and controls

Run python -B experiment.py, then compare.py and graph_control.py with NumPy. The frozen hash identifies the base experiment after the small direct-gcd test caught an incorrect divisor cutoff. Common divisors k with 5k > h cannot have two supported multiples. Inclusion-exclusion with −μ(k) for k>1 counts shared-prime pairs once. The code checks against direct gcd matrices at small x and three known B₀ values. Eight training cutoffs through 200,000 and 24 held-out cutoffs from 250,003 to 4,231,694. There are 18,066 supported row indices, including rows with zero increment. Cutoffs share factors and are not independent draws. This is a masked aggregate experiment, not neural JEPA. The predictor sees S or leaf energy, not individual held-out products. The features and targets share input terms.

[Base test](result.txt) · [Further comparisons](compare.log) · [Fixed target control](graph_control.log)

Relative RMSE is the pooled error norm divided by the target norm. For hidden R the prediction −S scores 0.6292 versus 1 for zero. But the error of that prediction is exactly B. This may simply reflect a small total. With the same B target for all graphs, leaf energy alone scores 0.8363. Adding S scores 0.8454, within the range 0.8243–0.8776 for three permutations of the vertex labels. The arithmetic feature adds no demonstrated advantage for B in this linear test. Label permutations preserve the full graph up to isomorphism, not each restricted row subgraph. Sign permutations are a separate control, changing the target.

In all 24 test cutoffs shared mass is positive and coprime mass is more negative. Positive row excess divided by x ranges from 0.08858 to 0.25813. Six exploratory additional checks through 10,000,019 also have negative B₀. No extrapolation to every cutoff. The next test should target the upper tail of positive rows using a predictor fixed before seeing the signed products, and check an upper bound across scales. Later merge increments remain separate obligations.
