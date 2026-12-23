# Independent cancellation · B₀ · 23 December 2026

[Atlas row](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#est?node=knotB0) · [Open target](knotB0.freeze.json) · [Row identity](rowSplit.freeze.json) · [JEPA audit](audit.json) · [Trial](trial.json) · [Comparator submissions](checks.json)

The predictor selected the magnitude control before reveal. It bounded the sum of positive row excesses on all three inputs. The signed phase estimate was already visible at masking. Comparing it with the frozen prediction is a retrospective comparison. The experiment used procedural blinding within one ledger.

| x | Magnitude | Signed split | Positive row total | Signed B₀ |
|---:|---:|---:|---:|---:|
|1523|19010|2670|398|−330|
|2347|37946|7438|2924|1918|
|3911|93806|6410|1922|118|

[Direct Lean evaluation](DirectRows.lean) reproduced both totals on Nucleus [in this run](DirectRows.log). This is finite computation. The implementation uses the 72-entry periodic kernel convention of KnotPhase.

The accepted rowSplit proof expanded multiplication, commuted the mixed term and used omega. The attempted universal witness C=1 left knotB0 unresolved. A separate post-trial search found a decisive obstruction. [UnitFails](UnitFails.lean) proves by kernel reduction that B(65)=132 and 132⁶ exceeds 65⁷. [Receipt](UnitFails.log). This rules out C=1 for k=6. The challenge permits C to depend on k and stays open.

[SplitBudget](SplitBudget.lean) proves the raw slack is (L−R)², hence clipping at zero preserves the upper bound. If L=R the raw bound is exact. [Lean output](SplitBudget.log). The equality case alone does not say how often those half-sums agree in the arithmetic rows. No uniform exponent follows.

The FVLT comparator uses a trusted source prefix ending in := by, Lean 4.35.0 and an axiom allowlist. Freeze elaborates an intentionally admitted template. Check inserts only restricted tactic lines and rejects admitted submissions. The digest commits to the prefix and toolchain label. Anyone able to read the source can compute that digest. The separate timestamped receipts record ordering. This implementation does not perform an external con-leche replay or compare arbitrary Lean projects. Grammar rejections happen before Lean and have no proof receipt.


## Verification
Except for Delayed.lean below, run each .lean file separately with Lean 4.35.0 and Init. The examples deliberately repeat their definitions. The accepted [row proof](RowSplit.lean) has its [compiler diagnostic](RowSplit.log) from the comparator with the axiom query appended. The unused simp argument is harmless. The [comparator source](../../../tools/fvlt-fourier/signed-comparator/) includes the frozen templates. Failed attempts in checks.json are diagnostics only.

## Uniform transfer on the arithmetic rows

[Lean](UniformSplit.lean) · [Compiler and axiom receipt](UniformSplit.log) · [Frozen open target](uniform.freeze.json)

T clips the signed total B₀ at zero. R clips each row before summing. P removes zeros, splits the remaining terms by position at the midpoint and sums the clipped split budgets. Rows with fewer than two nonzero entries contribute zero. Lean proves T ≤ R ≤ P. The difference P − R is the cost of estimating the rows. The difference R − T is the cancellation lost between rows.

Uniform f means that for every positive integer k some natural C works for every positive integer x in f(x)^k ≤ C x^(k+1). Uniform P would imply Uniform T. In fact Uniform P holds exactly when Uniform T and Uniform ((P − R) + (R − T)) both hold. Neither the growth estimate nor independent cancellation is established here.

## Delaying the clip

[Lean](Delayed.lean) · [Compiler receipt](Delayed.log) · [Frozen phase trial](uniform-audit.json) · [Post-reveal calculation](net.py) · [Output](net.log)

Instead of clipping each split estimate separately, sum the signed estimates first. G adds (L−R)² for each row with at least two nonzero entries, where L and R here mean the two half-sums. Other rows contribute zero. The delayed result is max(0, B₀ + G), between T and P. A uniform estimate for this smaller quantity would suffice. The proof establishes the comparison and conditional implication only.

The six columns of net.log are x, signed B₀, positive row total R, clipped split budget P, correction G and delayed result. The first five inputs are from the frozen phase trial. The last three are controls. Delaying the clip was proposed after reveal. It gives zero at 640007 and 2560009 because the negative signed total absorbs the entire correction. This is finite evidence, and the delayed result targets T rather than R.

Run from this folder under Lean 4.35.0 on Linux.

```sh
LEAN_PATH=. lean -o UniformSplit.olean UniformSplit.lean
LEAN_PATH=. lean -o Delayed.olean Delayed.lean
python3 -B net.py
```

On a separate [post-discovery grid](holdout.py) using FVLT JEPA 0.25.0 in one shared process, the [audited delayed bound](holdout.json) covered T and was strictly smaller than P at all 11 powers of two from 4096 to 4194304, with T positive only at the first three.
