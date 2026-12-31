# One signed internal pair per block

[Lean](SparseArea.lean) · [Nucleus replay](SparseArea.log) · [Exact variance test](sparse179.py) · [Five lanes](FiveLane.md) · [Reconstruction](SignedArc.md)

## What changes

Use the same five-lane stream and the same quadratic total Q as in FiveLane. The deterministic cost of discarding internal order in blocks of width K was at most DK/4 for D sites. Keep one extra pair per nontrivial block instead. At K=floor(n^(1/3)), D≤n, the root mean square **error** is at most n/2. At least three quarters of independent draws have absolute error at most n. This is uniform over inputs and cutoffs, with probability at each fixed cutoff. It does not guarantee the error for every seed or for all cutoffs simultaneously.

Let C be Q plus the full signed area between blocks. For a block b of r sites, put p=r(r−1)/2. When p>0 draw a uniform pair i<j and return p times area(v_i,v_j). Return zero otherwise. Add these corrections to C to obtain Z. Distinct blocks are disjoint. A draw uses each selected endpoint once within the correction. Q and the block totals are retained algebraically and give no extra matching capacity. Constructing those totals still requires the stream. With consecutive full blocks except the last, the summary uses O(n^(2/3)) blocks and draws. This is not a sublinear input-reading claim.

## Finite proof

The sum of the p entries is the exact internal area. The scaled draw has that expectation and variance at most p² since every area has modulus at most one. Independent draws therefore give

    E[(Z−W₀)²] ≤ Σ p² ≤ Σ r K³/4 = DK³/4 ≤ n²/4.

In particular a strict majority with |Z|≤B would imply |W₀|≤B+n by intersection. The same applies to the actual signed polynomial combination with an additional absolute error of 2 using the depth in SignedArc. This provides a sufficient distributional target. The required size bound on Z is still missing. A synthetic stream consisting entirely of positive unit steps in lane B has Q=2D², every area zero and zero sampling error. Exact reconstruction can coexist with quadratic mass.

Lean proves the stream statements for arbitrary Q and unit steps of ℓ¹ norm at most one. The sample operation is nested finite averaging with multiplicities, so it models independent uniform choices exactly. The theorems total, count and entries check the internal table. Theorems unbiased, step and moment handle centering and accumulation. Theorems sparse and quarter give the final bounds. The identification of the stream with the original arithmetic form uses the hand embedding in FiveLane. No original estimate, principal window, RH or GRH is assumed.

## Arithmetic test

These are exact computations of moments, not Monte Carlo outputs. The test enumerates each block's pairs and computes p times the sum of squares minus the square of the sum. It checks the expected corrected total against an independent integer range sum.

| n | D | K | draws | W₀ | C | E[Z−C] | variance |
|---:|---:|---:|---:|---:|---:|---:|---:|
|900|201|9|23|254|244|10|11888|
|2000|447|12|38|252|253|−1|64647|
|5000|1117|17|66|−488|−396|−92|477684|
|500000|111262|79|1409|21724|22191|−467|5136241832|

The deterministic uncorrected estimate can be closer than a typical single draw. This is a worst-case guarantee for the corrected distribution. It does not establish an empirical improvement on every arithmetic input.
