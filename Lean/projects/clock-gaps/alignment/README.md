# Prime neighbors and block alignment

For each finite set of starts u and shift t, [Actual](Actual.lean) proves

    A = PC + 2PP
    D = CC − PP
    A + D = ∑ μ(u) μ(u+t).

The [one-sided budget](../README.md) allows offsets between A and D. [Ratio38](Ratio38.lean) gives an abstract example separating this budget from a bound on |A| + |D|. Under the band, size, coprimality and odd residue hypotheses of Actual.boundary, the margin 2G(L−gt) ≤ L suffices for the stronger bound. Actual.logarithmic controls A by prime counting. The estimate loses too much for the desired power scale in the interior.

[Trim](Trim.lean) bounds the number of crossings by (⌊2Y/L⌋+1)t. [D41](D41.lean) shows that this allowance exceeds the budget for Y = ML and 2Ggt > L. The actual signed cost can be smaller. [Mask](Mask.lean) puts the coprimality constraint with t on the first endpoint. [Align](Align.lean) proves directly from the filters that aligned A+D plus the signed crossings equals the unrestricted masked sum. [Growth](Growth.lean) gives a growing common range from eventual fixed-shift estimates, without any specified growth rate.

[Fiber](Fiber.lean) checks a residue count and finite geometric cancellation. [Mass](Mass.lean) bounds a Gram matrix under class size, orthogonality and trace assumptions. Applying this bound to a character transform requires the corresponding hypotheses. [Phase42](Phase42.lean) expands the physical block cut exactly by Fourier inversion when gt < L. For every eligible u the two residues u and u+t coincide modulo t and are units. The character at u+t times the character at the inverse of u is one. This paired twist leaves **every** additive frequency unchanged.

[Cost42](Cost42.lean) proves that the sum of normalized absolute cutoff coefficients is at most 2 + log L for every positive L. [D42](D42.lean) provides elementary controls. Its principal split is algebraic, its maximum-mode bound concerns integer lists and its flat-unit example is a polynomial identity. None estimates the actual additive modes.

[Top42](Top42.lean) gives the conditional transfer to an aligned sum with cost (2 + log L)M if every twisted sum has magnitude at most M. At even period, subtracting the window translated by half a period isolates twice the odd-frequency contribution.

[Energy42](Energy42.lean) groups integer weights by gu modulo L. If L times the sum of squares of these signed totals is at most B² for nonnegative B, the absolute aligned sum is at most B. An independent bound on the residue energy remains open.

No uniform count of exceptional shifts, independent signed saving or analytic distribution theorem follows from these results.

## Replay

Run `lake env bash replay.sh` from this directory with Lean 4.36.0 and matching Mathlib. Use a separate build directory from the parent project because the two Growth modules are distinct. Each module log records the source digest and kernel replay. [Refs67](Refs67.log) reports direct references within the selected namespaces and axioms of the named theorems. D41 retains two unused-variable warnings. Numerical experiments are outside this proof.
