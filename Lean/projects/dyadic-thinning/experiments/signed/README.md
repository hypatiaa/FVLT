# Signed clock energy and the missing factor
23 December 2026. Nucleus, Lean 4.35.0. Independent of the principal window. The arithmetic estimate remains open.

## The theorem
Use the definitions in [the pinned development](https://github.com/hypatiaa/FVLT/tree/c3f1172d3b2a9366988dd804997f08a2b29ffe44/Lean/projects/dyadic-thinning). For each admissible row d, group slow endpoints e by their full positive clock n = floor(6x/(de)). Write m for packet size, s for its signed sum. The row sign and reflected coordinate are fixed within each clock, so squaring the packet norm gives s². Let

    E = sum n s²,    D = sum n m,    R = E − D,    R+ = max(R,0).

The sums include light clocks. The inner product expression signedPairs identifies R exactly with the weighted sum over ordered distinct endpoint pairs sharing a row and clock. The expression retains opposite signs. The weight n belongs to the unwrapped clock.

For N distinct positive clocks, N² ≤ 2 sum n. Within layer j each squared magnitude exceeds 4^j. The layers are disjoint. Thus the full price P = sum 4^j Qj is at most 2E. Lean also proves D ≤ 6x(1+log h)² by two harmonic sums. In particular, for every relevant layer,

    4^j Qj ≤ 12x(1+log h)² + 2R+.

No sign estimate was assumed in this inequality. The outstanding sufficient condition is U(R+), meaning for each integer k > 0 some C ≥ 0 works for every positive integer x with (R+)^k ≤ C x^(k+1). The theorem positiveSuffices transfers this to U(A). The simpler sufficient condition R ≤ C D for some fixed nonnegative C is signedTransfer. Neither implies an exact comparison to 256 Q4 by this proof. No fixed lower bound for Q4 is assumed. Neither premise has been proved.

The tempting choice C = 0 fails numerically at x=61, h=13. In row d=7, endpoints 11 and 13 have the same Möbius sign and both have clock 4. They add 2·4 to the off-diagonal. D=21 and E=29. All packets here are light, so this does not refute direct heavy capacity. See independent.py. Numerical values are outside Lean.

## Two separate experiments
Ergo's FVLT JEPA trial 9fdd0e47dc439bfa0e29f1e0142ffe59 used eight heights, three sign choices and layers 5–7, for 72 observations. See audit.json, raw.csv, sign_control.cpp and full_results.json. Each ratio uses the corresponding sign choice's own Q4. All measured Möbius and seeded random ratios fit. All all-positive ratios failed. Sum of absolute errors in millionths was 68563840 against 96786822 for predicting the threshold. The target was procedurally masked, without an independent curator. The comparator accepted dyadicPair, a scalar identity only. See comparator.json.

The separate weighted-energy test used signs.cpp and the forecast in plan.txt. At all 13 sampled heights, E was below D. Their ratios ranged from 0.918 to 0.978. One height revisits the known adjacent obstruction. Neither the selection nor the nested random controls are independent samples. The table uses all slow clocks for diag, mu, positive and rand1 through rand3. heavyMu isolates packets above 16. priceMu includes layer 4. topLoad excludes it and divides the maximum heavier-layer bill by 256. Run g++ -O3 -ftrapv signs.cpp -o signs and ./signs > table.csv. Run python3 independent.py for direct double enumeration on the first two heights, x=61 and the JEPA score check. For the other scan use g++ -O3 sign_control.cpp -o sign_control and ./sign_control 210003 230007 270001 310021 350027 390017 430009 470021.

## Lean replay
Build the pinned development with its replay.sh. Run Lean on Signed.lean with that output directory and the same Mathlib build on LEAN_PATH. Signed.log records successful compilation and axiom checks. No separate leanchecker replay claimed.
