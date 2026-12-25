# Signed surpluses modulo 36

Continue from [pairing neighboring prime counts](PATHS28.md). For each unit a modulo 36, let vₐ be the signed Möbius sum in that residue class over X/2 < n ≤ X. Write V = ∑ vₐ, D = ∑ vₐ² and Cᵤ = ∑ vₐ vᵤₐ, reducing the second index modulo 36. Then C₁ = D and the other eleven terms sum to V² − D. The orbit identity by itself supplies no upper estimate.

## Finite observations

The [data table](results29.csv) starts with twelve preselected cutoffs and ends with three census examples. At all twelve preselected cutoffs D ≤ X and the aggregate cross term was negative. The reflection u = 35 gave a positive correlation at four of them. The reflectedL1 column sums the absolute pair totals once per reflection pair. It stayed below √X in all twelve cases.

Across the 199,001 integer cutoffs from 1,000 through 200,000 inclusive, 4,798 had V² > D. At X = 1,031 the total was −11 and the diagonal 99, so the cross term was +22. Each nonidentity multiplier gave a positive correlation somewhere, but no single cutoff had all eleven strictly positive. None in this census had D > X. The census counts are computational observations. They give no uniform bound.

## Exploratory extension after the reveal

The [extended scan](post29.cpp) tested each integer X from 1,000 through 12,546,773 inclusive. The [recorded output](post29.txt) reports 1,591,872 failures of 6D ≤ X. In contrast, 6(D + minᵤ Cᵤ) ≤ X held throughout that range, with a largest observed ratio to X of about 0.898024731 at X = 6,227. The minimum uses all twelve units, after observing the signed vector. This is a finite exploratory result. No uniform control of the minimum follows from the scan or from the conditional Lean bound.

Lean evaluates two supplied vectors. Matching the vectors to the actual arithmetic at 1,031 and 1,990 relies on the external computation. The proofs below neither assume the principal window nor discharge the open uniform estimate.

## Lean 4.35.0 and kernel replay

### Signed surpluses modulo 36

The twelve residue sums recover the signed Möbius band. Their orbit identities allow both signs of interaction. A uniform estimate independent of the principal window remains open.

- [Recover the band from twelve classes](Orbit29.lean#L9) · [replay](Orbit29.log) — Sum μ(n) separately in each invertible residue class modulo 36 over the active integers in the band. Adding the twelve signed surpluses recovers the original band sum.
- [Multiplication permutes the classes](Orbit29.lean#L26) · [replay](Orbit29.log) — Fix a unit a modulo 36. As u runs through the twelve units, ua visits each class exactly once. This preserves the total of any integer weights.
- [Sum the twelve correlations](Orbit29.lean#L33) · [replay](Orbit29.log) — For any integer weights, multiply each weight by its partner under multiplication by u and sum over classes. Adding these correlations over the twelve units gives the square of the total weight.
- [Separate the eleven nonidentity terms](Orbit29.lean#L41) · [replay](Orbit29.log) — The identity contributes the sum of squared weights. The other eleven correlations sum to the square of the total minus that diagonal energy. Their aggregate sign depends on the weights.
- [Bound the square by one paired correlation](Pair29.lean#L4) · [replay](Pair29.log) — For every unit u, the squared total of the twelve weights is at most six times the sum of their diagonal energy and the correlation for u. This also holds for a minimizing unit chosen after reading the weights.
- [A common offset survives every difference](Pair29.lean#L22) · [replay](Pair29.log) — Adding b to every weight leaves all pairwise differences along the unit action unchanged while increasing the total by 12b. This obstruction concerns unrestricted integer weights.
- [The supplied vector has positive cross term](Witness29.lean#L12) · [replay](Witness29.log) — For the supplied vector labeled 1,031 the total is −11, the diagonal energy is 99 and the eleven other correlations sum to +22. The link from the arithmetic cutoff to this vector was computed outside Lean.
- [Three involutions can all reinforce](Witness29.lean#L17) · [replay](Witness29.log) — On the supplied vector labeled 1,990 the correlations for 17, 19 and 35 are 106, 2 and 64. Multiplication by 5 gives −76. The vector comes from a separate numerical computation.
- [Use a nonpositive unit correlation](Witness29.lean#L19) · [replay](Witness29.log) — If one unit gives a nonpositive correlation on the actual residue surpluses, the squared Möbius band sum is at most six times their diagonal energy. The existence of such a unit and a uniform bound on this energy remain open.
