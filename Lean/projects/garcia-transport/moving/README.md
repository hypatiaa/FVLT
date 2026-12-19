# García with moving height

[Lean](Moving.lean) · [Nucleus replay](moving.log) · [Sweep](mask.log) · [Threshold runs](runs.csv) · [Masked test](holdout.log) · [Checkpoint audit](audit.log)

## Proved

Write C(y) for pairCoefficient, D(n,y) for lowMass − n C(y), and R(n,y) for highMass + n C(y). For every real t > 0 there is A > 0 independent of n and y. If 2y ≤ n and y^(3+4t) ≤ n then |D(n,y)| y^t ≤ A n. This trades some height for a power saving, by multiplying the existing height_error inequality by y^t and absorbing y^(3/2+2t) into sqrt(n). At t=1/4 and y the integer fourth root of n the relative defect is O(n^(-1/16)).

For 1 ≤ a ≤ b under the same conditions at b, the corrected change |R(n,b) − R(n,a)| is at most 2A n / a^t. The band square cancels exactly between the two heights. This estimate is independent of the principal window. It controls differences and leaves an unknown additive term. A bound on that term is still needed for absolute cancellation. The existing Scale.uniform_equivalence makes the cube-root absolute target equivalent to the band-square bound.

The reversal and prediction theorems require an actual ledger with Exceptions and a sufficiently negative margin. The latter allows a one-sided forecast error certified externally. Neither theorem certifies that a numerical forecast will remain valid. The checkpoint93335 theorem takes its rational lower bound as input. The numerical audit supplies this separately. No conclusion about the actual crossing sign follows just from loss of the sufficient margin.

## Arithmetic mask

The observed embedding consists of cumulative signed divisor contributions up to k. Resolve coprimality by summing μ(d) over common divisors. Each channel includes the signed weights and the range b/2 < a < b. Channels above k are hidden. This is a deterministic masked prediction experiment inspired by JEPA, with no training. The evaluator computes all channels for scoring. Prefix predictions use only the retained ones. T = π² C/6 uses directed integer rounding at scale 10^48. The threshold test uses 3.14159 < π < 3.14160. CSV decimal columns are for inspection.

From 92,150 to 400,000, 298,425 heights pass C < −1/6 and 9,426 fail. The first failure occurs at 93,335. Runs encode inclusive start and 1 for pass, 0 for fail. Raw k=211 misses 75,545 passes. After this exploration the holdout uses the full value at 400,000 and then one new anchor every 16,384 heights. Predict the next values by adding the visible change to the anchor. The 36 new anchors are excluded from scoring. Of 599,964 targets through 1,000,000 all pass. Adjacent heights share terms and are not independent samples.

| Predictor | Maximum absolute coefficient error, approximate upper endpoint |
|---|---:|
| Constant anchor | 0.0108613 |
| Anchor plus d ≤ 1 change | 0.0063815 |
| Anchor plus d ≤ 31 change | 0.0037836 |
| Anchor plus d ≤ 211 change | 0.0018743 |
| Raw d ≤ 211 | 0.0104762 |

All predictors classify this holdout perfectly. No sign advantage can be inferred. The error endpoint bounds apply only to these finite blocks. A next test should bound the omitted signed changes analytically, including blocks that straddle the threshold. Even such a bound would still leave the absolute high-mass anchor open.

## Reproduction

Run python3 -B mask.py, then python3 -B holdout.py, then python3 -B audit_points.py. The six audit points use the earlier rowwise enclosure routine. The holdout runs on Nucleus with several GB of RAM. Lean 4.35.0 with Mathlib pinned in moving.log requires Scale and its FVLT imports on the Lean path. Compile Moving.lean and run leanchecker Moving. [Scale](../scales/Scale.lean) and its dependencies are in this project. No changes were made to prior releases.
