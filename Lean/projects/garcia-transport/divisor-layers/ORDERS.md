# Composing the two-wire correction across orders

## What composes

For a positive parent p, prime q > p coprime to 6, write F(n) = W(n,n), A(pq) = W(pq,p), and g(q) = q/(q+1)^2. Then

    F(pq) = A(pq) - g(q) F(p).

A root has A(r) = F(r). The prime must exceed the entire current parent. The Lean list stores the last prime first. This is a restricted chain, with one chosen path per height. Empty paths are allowed. For example 7 → 77 → 6083 gives

    F(6083) = A(6083) - g(79) A(77) + g(79) g(11) F(7).

Changing only the initial value changes the output by the signed product times the initial difference. Its magnitude contracts by at least a factor of six per step. The independent inputs A still enter at each step.

## Uniform bounds proved in Orders.lean

For any grouping L on heights n in (a,b], put D(n) = A(n) - F(n). In Lean the indexing is i = n-1, so use label i = L(i+1).

* across_orders proves sum over labels of |sum D(n) in that label| ≤ 2(√b − √a). This uses the earlier single-step budget and the triangle inequality.
* expanded_orders charges every inherited term separately, even before cancellations within a height, at total cost ≤ (12/5)(√b − √a). The recursive budget is g(q)(|A(p)| + previous budget). Since |A| ≤ 1 and g ≤ 1/6 the previous budget is at most 1/5. The last prime exceeds √n. Summing 1/√n ≤ 2(√n − √(n−1)) finishes the estimate.

These statements concern García wire increments. They do not identify the wire with the Möbius band.

## A limit on transfer

H_m sums μ(n) over X/2 < n ≤ X coprime to 6 with n/gcd(n,y!) = m. For m in that interval coprime to 6 and y!, singleton_order gives H_m = μ(m). Any other multiple would exceed X. At X=35, y=3 the orders 31 and 35 have identical zero corrections and masses −1 and +1. no_correction_decoder excludes decoding from D alone. A decoder given the order itself has more information.

Further elementary consequence outside Lean. At y=3 let L=X−floor(X/2). At least L/3−2 integers in the band are coprime to 6, by counting complete blocks of six. Those divisible by a square of a prime ≥5 number at most L/4+√X, by summing L/d²+1 over all integers 5≤d≤√X and using 1/d² ≤ 1/(d−1)−1/d. Thus sum |H_m| ≥ L/12−√X−2. A uniform square-root estimate after taking absolute values order by order is impossible in this regime. The signed sum still allows compensation between orders.

## Masked experiment

Run python proof/masked.py with NumPy. This is a deterministic representation-prediction test inspired by JEPA. No neural model was trained. The first task hides each eligible full wire and exposes relaxed wires and the root. The relaxed wire already uses the arithmetic weight at n. This task checks composition, not prediction of μ(n).

For the second task only the parent prediction times the gain enters the order feature. The mask exposes squarefree support and order labels. A single least-squares coefficient through zero was fitted on X=512,1024,2048 and frozen. The four subsequent bands are disjoint, though small parents can recur. The relative squared error is measured against predicting zero. Numerical zeros are floating-point comparisons.

| X | eligible | two or more steps | orders | zero feature with nonzero mass | relative squared error |
|---|---|---|---|---|---|
|4096|573|318|484|301|0.7814|
|8192|1138|674|972|565|0.8308|
|16384|2254|1382|1943|1094|0.8580|
|32768|4447|2835|3879|2072|0.9120|

The largest wire discrepancy was below 3.5e-18. The scalar fit improved on zero by progressively less across these four bands. No asymptotic inference follows. The next test should pair distinct singleton orders before taking absolute values and account explicitly for unmatched terms.

## Verification

Nucleus rebuilt Orders against the existing WireLift build. See orders.log for the source hash, Mathlib pin, kernel check, and axiom audit of 16 theorems. To reproduce using the previous Nucleus setup, change into the proof directory and run

    python3 replay.py GarciaPairs SquarefreeBase CoprimeSquarefree PairHeight DenominatorPairs GarciaBalance GarciaSupercharUnconditional GarciaFixedHeight GarciaFixedHeightRefinement DivisorStep TwoWire WireLift Orders

The numerical experiment and elementary counting corollary are separate from kernel replay.
