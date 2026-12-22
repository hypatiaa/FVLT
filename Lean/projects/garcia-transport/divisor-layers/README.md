# García’s four changing layers

[García core stopping rule](STOPPING.md) · [Lean source](proof/CoreStopping.lean) · [Verification receipt](proof/stopping.log)

The new bound controls the weighted error from stopping early. The signed mass of the predictions remains open.

[General expansion](proof/DivisorStep.lean) · [First layer and full evaluations](proof/ExactValues.lean) · [Crossing and eventual gap](proof/CrossingProof.lean) · [Independent calculation](proof/independent.txt)

## Which result changes

The atlas node gSuperFirstLayerOpen describes an unfinished Lean computation. The submitted 128,925-term layer at height 64,463 and BOTH full evaluations have now run in Lean using native_decide. This resolves the calculation with compiler trust. Direct reduction of the full integers by the kernel alone remains unverified. The general divisor-step proof does not use native evaluation. The atlas preserves the original node identifier for existing links.

## An exact expansion by arithmetic height

Let T(n) = 1/2 + pairCoefficient(n)/density(6), and let L_e(n) be layerReal n e from GarciaFixedHeight. For e coprime to 6 this is μ(e)/e times a sum of squared dyadic weight sums divided by k(k+1), for k from 1 through 2 floor(n/e) − 1. Otherwise it vanishes. The dependence on n enters through floor(n/e).

For every n ≥ 2 the difference T(n) − T(n−1) equals the new layer L_n(n) plus the changes L_e(n) − L_e(n−1) at proper positive divisors of n. This follows because each other quotient is unchanged. Summing these differences reconstructs any finite height from the starting value. No convergence at infinity is assumed. The normalized quantity here has rational finite layers. An infinite digit expansion of a real is a motivation, not a premise.

## The crossing

64,463 = 7 × 9,209, with both factors prime. Only four layer indices are candidates. The table gives outward differences of the integer intervals in units of 10^−12.

| Layer | Lower change | Upper change |
| --- | ---: | ---: |
| 1 | −253835536 | −253577369 |
| 7 | −415036220 | −415030932 |
| 9209 | −12722561 | −12722559 |
| 64463 | 5937194 | 5937195 |

The old total lies in [595084601,595245518] and the new total in [−80440793,−80279876], in the same units. The new layer is positive. The changes of layers 1 and 7 together already reverse the sign. Neither single change suffices. The hypothetical partial changes are comparisons to the old total, not a claim about an order of physical updates.

The existing eventual_64463 implication now yields eventual_gap without an input certificate. For some c > 0 and all sufficiently large N, highMass(N,64463) ≥ bandSum(N)² + c N. This lower bound at a fixed height does not supply the independent upper bound at moving height.

## Replay evidence

[Divisor step](proof/DivisorStep.log) · [Exact evaluations](proof/exact.log) · [Crossing](proof/CrossingProof.log) · [Refinement](proof/GarciaFixedHeight.log) · [Supercharacter](proof/GarciaSupercharUnconditional.log)

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 on Nucleus. The earlier sources are in FVLT commit 52ba67ed96d285d2733e378f71d5f7effdb2c25e. This version updates conditional lemma names. Four compiler-backed facts enter the results via native_decide. They are first64463, eval64462, eval64463, and layers. Crossed signs and the eventual gap inherit this trust. The leanchecker pass does not remove it.

Run [the replay helper](proof/replay.py) from proof with Python 3, Lean 4.35.0 on PATH, and MATHLIB_PACKAGES pointing to the .lake/packages directory containing mathlib. Use a large stack (ulimit -s 262144 on Linux). It uses the six modules from the parent transport project and the files here. The helper has been adapted to relative paths for publication. The logs are the original checks.

Run python3 independent.py to reproduce [the integer cross-check](proof/independent.txt) at scale 10¹². This script extracts the original FVLT interval recurrence, sets the scale, and prints the four affected layers.

## Two wires and the cost of a relaxed coprimality test

[TwoWire.lean](proof/TwoWire.lean) · [Eight checks with standard axioms](proof/wire.log)

The exact change in T at step n sums edges with n/2 < a < n, gcd(an,6) = 1, and gcd(a,n) = 1. Write n = pq with p positive and q prime. Change only the last test to gcd(a,p) = 1. Keep n in the weights and kernel. The extra terms have q dividing a, at most p choices, each costing at most 1/n. The absolute difference is at most 1/q.

For a mixture of exact steps and relaxed steps with p ≤ q, the latter cost at most 1/√n per step. The sum of relaxed and exact steps over A < n ≤ B differs from T(B) − T(A) by at most 2(√B − √A). The cofactor p may be composite. This bounds the replacement error alone. A bound on the sum that remains is still needed for independent cancellation.

## Both filters at balanced products

[WireSquare.lean](proof/WireSquare.lean) · [Four checks with standard axioms](proof/square.log)

For distinct primes p and q, W(pq,p) + W(pq,q) = W(pq,1) + W(pq,pq). No positive a below pq is divisible by both. Dropping both filters therefore costs at most 1/p + 1/q. The arithmetic weights, kernel, and coprimality to 6 stay fixed.

For K ≥ 1, drop both filters only at selected heights n = pq where p < q ≤ Kp. Keep all other steps exact. The sum of the absolute errors over A < n ≤ B is at most 2(K+1)(√B − √A). Bounding the retained signed sum remains a separate problem.

## The omitted terms reproduce a smaller change exactly

[WireLift.lean](proof/WireLift.lean) · [Five checks with standard axioms](proof/lift.log) · [Rational controls](proof/test_wire.py) · [Results](proof/test_wire.log)

For prime q > 3 and integer 1 ≤ p < q, the omitted q-filter contributes W(pq,p) − W(pq,pq) = q/(q+1)² · W(p,p). The extra indices are a multiplied by q, with a allowed at the smaller height p. The two weights each acquire the same prime factor, and the kernel scales by 1/q.

For a fixed q, sum over every integer p in A < p ≤ B < q. The signed correction telescopes to q/(q+1)² · [T(B) − T(A)]. This is an identity for the omitted terms. It gives no independent bound on the complete signed sum.

### Independent prefix checks

[Python check](proof/check_prefixes.py) and [recorded output](proof/prefixes.log) cover all 342 nonempty prefixes below eight primes. The check uses exact fractions to compare the omitted terms with the scaled change at the smaller heights. The printed decimals summarize the results. Run `python -B proof/check_prefixes.py` from this directory with assertions enabled. The general proof above is independent of this finite check.

### Composing the two-wire correction

[Report and scope](ORDERS.md) | [16 theorems](proof/Orders.lean) | [Kernel receipt](proof/orders.log) | [Masked test](proof/masked.py) | [Numerical results](proof/results.json)

The inherited corrections have a uniform square-root bound after grouping by any order label. At cutoff 35 the same correction occurs with opposite order masses. Independent cancellation of the fresh mass remains open.

### Fresh wires across distinct orders

[Scope](FRESH.md) | [11 theorems](proof/Fresh.lean) | [Replay](proof/fresh.log) | [Masked predictor](proof/fresh.py) | [Results](proof/fresh-results.json) | [Independent sign check](proof/check.py) | [Intervals](proof/check.log)

For supplied nearby balanced pairs, the sum of absolute fresh residuals is at most 19√X. The experiment includes a pair with two negative wires. Coverage and independent cancellation of unmatched mass remain open.

### Repeated prime swaps

[Scope](SWEEPS.md) | [16 theorems](proof/Sweeps.lean) | [Replay](proof/sweeps.log) | [Experiments and census](proof/sweeps)

A shared base allows swaps between more singleton orders. The bound on total residual assumes a price budget. The locked endpoints and the eligible parity imbalance force a lower bound on leftovers. The census covers only a restricted population and independent cancellation remains open.

### Reconstructing a wire across several prime directions

[Scope](MULTI.md) | [19 theorems](proof/Multi.lean) | [Replay](proof/multi.log) | [Masked experiment](proof/multi/masked.py) | [Results](proof/multi/results.json)

For selected heights in (a,b] whose valid direction product covers the remaining base, the sum of absolute reconstruction errors is at most 2(√b − √a). This leaves the forecast sum itself and independent cancellation open.

### Signed prediction mass

[Scope](MASS.md) | [18 theorems](proof/Mass.lean) | [Replay](proof/mass.log) | [Masked experiment](proof/mass/masked.py) | [Results](proof/mass/results.json)

The prime signs cancel the alternating expansion signs. The cores can still vary in sign. Freezing valid slots costs at most 24 times the square root of X. The signed total of the frozen blocks remains open.

### Signed prediction cores

[Scope](CORES.md) | [17 theorems](proof/Cores.lean) | [Replay](proof/cores.log) | [Masked experiment](proof/cores/masked_cores.py) | [Results](proof/cores/results.json)

Positive scale recovery transports the unfiltered core to every eligible filter. The attenuation reduces a uniform input error E to at most E divided by the direction product. Independent signed compensation remains open.

### Pairing frozen cores

[Scope](MATCH.md) | [4 theorems](proof/CorePairs.lean) | [Replay](proof/pairs.log) | [Masked experiment](proof/pairs/match.py) | [Results](proof/pairs/match.json)

The signed excess over the mean of two assignments factors exactly. The sign of the accumulated excess is open.

### Sign changes of the unfiltered core

[Scope](CROSSINGS.md) | [9 theorems](proof/Crossings.lean) | [Replay](proof/crossings.log) | [Masked experiment](proof/crossings/masked.py) | [Results](proof/crossings/results.json) | [Integer witness](proof/crossings/witness.py) | [Bounds](proof/crossings/witness.json)

A nearby opposite sign bounds a covered slot. The selected energy identity isolates the selector-change term. Uniform control of the remaining population is open.
