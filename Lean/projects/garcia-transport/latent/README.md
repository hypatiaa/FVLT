# Predicting the García crossing balance from reduced ratios

[Lean source](Latent.lean) · [Replay](latent.log) · [Predictions](predictions.csv) · [Walker results](observed.csv) · [Control](control.txt)

## What was hidden

Following the earlier arithmetic masked-reconstruction experiment, this is a deterministic analogue of latent prediction. No trained JEPA or neural encoder was used. The two target coordinates are counts of high crossings of weight −2 and +2. The signed projection is twice the second count minus twice the first.

For each reduced coprime ratio a:b with b/2 < a < b ≤ Y, squarefree ab coprime to six, count the squarefree d coprime to 6ab in (N/(2a),N/b]. Add that count to the first coordinate if μ(a)μ(b)=1 and the second otherwise. The smallest eligible b is 7. Hence d ≤ N/7. No band sign, matched endpoint, high pair, or crossing label enters the predictor. A second predictor replaces each count by interval length times the squarefree coprimality density. Both predictions were saved before the batch walker calculation. The original height-35 example was already known.

The cases are cubes for 35–100 and ten selected higher heights through 250, plus eight end-of-height cutoffs. These are 84 overlapping samples, not an exhaustive scan or independent statistical draws. The unrestricted ascending greedy rule pairs the ith positive with the ith negative because the smallest unused entry always takes the first available opposite.

## Findings

The signed integer prediction matched all 84 runs. In 39 runs it overcounted both coordinates equally. Two low pairs that flip to one another contribute opposite weights. They disappear from the actual crossing counts together. At N=15625000 and Y=250 the predicted counts 7456586 and 5241772 each exceed observation by seven. The net is −4429628 either way. The density approximation had maximum relative net error 0.6463% over the sample.

## What Lean proves

A ledger partitions low pairs into exceptions E, a closed sign-reversing permutation, and pairs sent injectively to high partners of opposite sign. Zero-weight pairs can be exceptional. With L the entire low signed sum, the high crossing net is exactly −L plus the signed weight of E. A low pair u<v satisfies N < 2Y(v−u). Hence if nonzero exceptional pairs have separation at most N/(2Y), their contribution vanishes. For the greedy rule it suffices to check the maximum mate jump and the diameter of the unmatched tail. Both passed in every case. The Python construction of the ledger and all 84 runs are outside Lean.

Under this condition the net equals minus the reduced arithmetic sum. The sign is negative precisely when L is positive. The height error theorem forces negativity when A Y^(3/2+ε) < √N C(Y) for a suitable uniform A and 2Y ≤ N. For any fixed Y with positive C(Y), this eventually holds. At the growing cube-root cutoff this test alone gives no uniform sign guarantee.

At cube-root height, Lean bounds the corrected crossing net plus N C(Y) by A N^(1+ε) under the same ledger condition. The rest of the high population sums to V(N)²−Q(N). Controlling this term independently is still open. No principal window was used.

## Why coverage matters

At N=42875, restrict the matcher to a single opposite pair and leave all other vertices free. Exchanging 21451 and 21491 gives net −4. Exchanging 21731 and 21491 gives +2. These are partial matchings outside the span guarantee. They refute a universal sign claim for arbitrary partial transports. They do not refute the greedy observation.

## Reproduce

Use Python with NumPy in this directory. Run predict.py, measure.py, audit.py, then control.py. The measurement script checks the saved prediction hash. The Lean library and replay driver are in the parent folder. Run python3 replay.py in the parent directory with the pinned Lean and Mathlib setup documented there. The saved receipt uses the existing pinned Lean 4.35.0 build.
