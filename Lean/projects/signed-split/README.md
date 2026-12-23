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

## Orbit and parity extensions

Rebuild in the order below with Lean 4.35.0. These are compiler receipts from a clean directory with source hashes. Axiom reports cover the named print commands. No independent kernel replay or Lean verification of numerical data generation is claimed. SharedDirect was compiled directly after unsuccessful comparator attempts.

```sh
export LEAN_PATH=.
lean -o UniformSplit.olean UniformSplit.lean
lean -o Delayed.olean Delayed.lean
lean -o Compensation.olean Compensation.lean
lean -o GarciaRows.olean GarciaRows.lean
lean -o CrtRows.olean CrtRows.lean
lean -o TwistRows.olean TwistRows.lean
lean -o DivRows.olean DivRows.lean
lean -o ParityLayers.olean ParityLayers.lean
lean -j1 -M6144 -o ThirdLayer.olean ThirdLayer.lean
lean -o JepaTransfer.olean JepaTransfer.lean
lean -o Fiber900.olean Fiber900.lean
lean -o Positive900.olean Positive900.lean
lean -o BalanceAccepted.olean BalanceAccepted.lean
lean -o OrbitChecks.olean OrbitChecks.lean
lean -o OrbitAccepted.olean OrbitAccepted.lean
lean -o CrtAccepted.olean CrtAccepted.lean
lean -o TwistAccepted.olean TwistAccepted.lean
lean -o SharedDirect.olean SharedDirect.lean
lean -o LayerAccepted.olean LayerAccepted.lean
lean -o LayerScore.olean LayerScore.lean
```

### What negative rows can pay

The negative allowance grows at most linearly. The uniform estimate remains open.

- [When a payment covers both terms](BalanceAccepted.lean) · [receipt](BalanceAccepted.log) — With natural-number subtraction, a payment covers the sum exactly when it covers the gap first and leaves enough for the other term.
- [A linear ceiling on negative rows](Compensation.lean) · [receipt](Compensation.log) — Summing the magnitudes of negative row excesses costs at most 75 times the cutoff.
- [Two clipping rules have equivalent growth](Compensation.lean) · [receipt](Compensation.log) — The rowwise and delayed budgets satisfy the same uniform growth condition because the difference costs at most a linear term.
- [Separate signed excess from half differences](Compensation.lean) · [receipt](Compensation.log) — Uniform control of the delayed budget is equivalent to controlling both the positive signed excess and the sum G of squared half differences.
- [Subtracting negative mass leaves the same hurdle](Compensation.lean) · [receipt](Compensation.log) — The uniform condition for G after subtracting the negative allowance is equivalent to the condition for G itself.

### García orbits and signed half differences

The finite orbit examples motivate a grouping. Its growth bound remains a hypothesis.

- [A shift shared by three frequencies](OrbitChecks.lean) · [receipt](OrbitChecks.log) — Adding 3397 advances each of three products by 3397 modulo 44161. This example motivates the comparison only.
- [Three entries split into total and differences](OrbitAccepted.lean) · [receipt](OrbitAccepted.log) — Three times the sum of three squares equals the square of the sum plus all three squared differences.
- [Five orbits modulo 13](GarciaRows.lean) · [receipt](GarciaRows.log) — Multiplication by three partitions thirteen residues into a fixed zero and four triples.
- [Five groups bound the squared gap](GarciaRows.lean) · [receipt](GarciaRows.log) — For each cutoff, G is at most five times the sum V of squared orbit totals. The factor follows from the group count alone.
- [The remaining orbit estimate](GarciaRows.lean) · [receipt](GarciaRows.log) — A uniform bound on V would transfer to G. This implication leaves the premise open.
- [A missing partner at cutoff 80](GarciaRows.lean) · [receipt](GarciaRows.log) — In the second row, residue seven carries weight one and its image eight carries zero. The cutoff breaks invariance.
- [Equal orbit energy, different totals](GarciaRows.lean) · [receipt](GarciaRows.log) — Two abstract invariant profiles have energy 36 but sums twelve and zero. These examples concern the information lost by the measurement.

### Character twist across the two residue classes

These exact diagnostics leave the signed growth estimate open.

- [Lift the cycle to modulus 78](CrtRows.lean) · [receipt](CrtRows.log) — Multiplication by 55 preserves the class modulo six while multiplying by three modulo thirteen.
- [Extract mixed products](CrtAccepted.lean) · [receipt](CrtAccepted.log) — Subtracting the product of the two differences from the product of the two sums isolates twice the mixed terms.
- [Identify the cross term](CrtRows.lean) · [receipt](CrtRows.log) — For the actual arithmetic rows, subtracting orbit energy V from G gives the accumulated cross term.
- [Reverse one class](CrtRows.lean) · [receipt](CrtRows.log) — Same-class products A and mixed products B give A+B before reversal and A−B after it.
- [Compensation, reinforcement and overshoot](CrtRows.lean) · [receipt](CrtRows.log) — At cutoff 60 the net changes from 8 to −6. At 80 it grows from 10 to 70. At 120 it crosses from −24 to 40.
- [When both contributions are negative](TwistRows.lean) · [receipt](TwistRows.log) — Both terms are negative exactly when their sum lies below minus the magnitude of the twisted sum.
- [Shuffled labels preserve information](TwistRows.lean) · [receipt](TwistRows.log) — Any relabeling that preserves each orbit total fixes the sum of the two cross terms. A shuffled control can therefore carry target information.
- [Which products change under reversal](TwistAccepted.lean) · [receipt](TwistAccepted.log) — Reversing the negative components changes the product by minus twice the mixed contributions.
- [Only opposite kernel signs change the sum](TwistRows.lean) · [receipt](TwistRows.log) — For a supplied list of weighted pairs, restoring the modulo-72 signs subtracts four times the signed imbalance on opposite signs. Constructing the full list from the rows is separate.

### Divisor parity and opposite weights

Shared factors constrain parity. No uniform compensation is claimed.

- [Common exponents disappear in pairs](SharedDirect.lean) · [receipt](SharedDirect.log) — Two copies of the common exponent give an even power of minus one. Direct Lean compilation verified the identity after comparator attempts remained unresolved.
- [Retain the unshared prime counts](DivRows.lean) · [receipt](DivRows.log) — Given a split of both prime counts and two nonzero filtered Möbius weights, their product depends on the parity of the remaining counts.
- [Surviving composites below 385](DivRows.lean) · [receipt](DivRows.log) — For two surviving composites below 385 the product of filtered Möbius signs is positive. Both inputs must be composite.
- [The first surviving negative composite](DivRows.lean) · [receipt](DivRows.log) — 385 is composite and has filtered Möbius value minus one. Its prime factors are 5, 7 and 11.
- [The row at cutoff 49,409](DivRows.lean) · [receipt](DivRows.log) — At height 385 the explicit row for 17 has 104 active entries. The four selected denominators lie in the claimed halves.
- [Same common divisor, opposite signs](DivRows.lean) · [receipt](DivRows.log) — The pairs (385,119) and (217,203) share gcd seven, class assignments and kernel weights but contribute five and minus five.

### 900 · What positive observations preserve

The signed grid is finite. Magnitudes alone allow equality in the triangle bound.

- [Six opposite pairs among 90 routes](Fiber900.lean) · [receipt](Fiber900.log) — The ninety route clocks are distinct and six pairs differ by half a turn.
- [Energy forgets global orientation](Fiber900.lean) · [receipt](Fiber900.log) — Equal clock, relative sign and energy at every conductor still allow opposite signed residuals.
- [When magnitudes strictly improve](Positive900.lean) · [receipt](Positive900.log) — The residual magnitude is strictly smaller than the sum of the magnitudes exactly when the weights have the same nonzero sign.
- [Every visible pair permits equality](Positive900.lean) · [receipt](Positive900.log) — For each clock and pair of magnitudes on the grid there is a compatible signing that saturates the triangle bound.

### Successive prime parity layers

Layer two permits reinforcement and overshoot. No uniform compensation estimate follows.

- [Two prime counts determine the sign](ParityLayers.lean) · [receipt](ParityLayers.log) — The layer records the larger distinct-prime count. For surviving weights, the smaller count also enters the sign.
- [The change in squared magnitude](LayerAccepted.lean) · [receipt](LayerAccepted.log) — Adding the coprime subtotal c to the shared subtotal s changes the square by c times (2s+c).
- [Strict compensation has a size limit](ParityLayers.lean) · [receipt](ParityLayers.log) — The coprime contribution must oppose the shared sign and have magnitude less than twice the shared magnitude for strict improvement.
- [Layer two reinforces at 1,009](ParityLayers.lean) · [receipt](ParityLayers.log) — The shared subtotal is 15 and the coprime subtotal is 91. The total grows to 106.
- [Layer two overshoots at 3,137](ParityLayers.lean) · [receipt](ParityLayers.log) — The coprime subtotal of 859 reverses the shared subtotal of −192 and increases its magnitude.
- [Score the hidden remainder directly](ParityLayers.lean) · [receipt](ParityLayers.log) — Adding the known subtotal to both prediction and target leaves absolute and squared errors unchanged.
- [A lower bound for identical observations](ParityLayers.lean) · [receipt](ParityLayers.log) — If two hidden values share one observation, their separation bounds the sum of the two prediction errors from below.
- [Thirteen supplied comparisons](LayerScore.lean) · [receipt](LayerScore.log) — Lean checks that the sum of absolute errors on thirteen supplied numbers does not exceed the zero baseline. The data generation remains external.

### Third prime layer at height 443

The third layer can overshoot too. The wider height scan is numerical.

- [385 is the only eligible third-layer endpoint](ThirdLayer.lean) · [receipt](ThirdLayer.log) — At cutoff 65,417 the height is 443. Among the surviving endpoints only 385 has at least three distinct prime factors, and it has exactly three.
- [Third-layer overshoot at height 443](ThirdLayer.lean) · [receipt](ThirdLayer.log) — The specialized row calculation gives 1,886 shared and −3,839 coprime. Their sum is −1,953. Opposite signs increase the magnitude here.

### JEPA · Guarding a frozen prediction

Lean checks a mathematical specification. Python, database behavior and actual blinding are outside its scope.

- [Keep the first proposal](JepaTransfer.lean) · [receipt](JepaTransfer.log) — In the model a second prediction fails once a proposal is submitted or frozen.
- [Require the frozen source and receipt](JepaTransfer.lean) · [receipt](JepaTransfer.log) — A reveal succeeds exactly when the state is frozen with the supplied source and receipt and the same prediction.
- [Restore the visible subtotal](JepaTransfer.lean) · [receipt](JepaTransfer.log) — Adding the visible term to both sides preserves every score that sums a loss of the signed error.
