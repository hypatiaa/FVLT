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

## Signed rectangles across aligned gaps

Let L = 2ʲ, Y = L⁴ and G = ⌊√L⌋. For an admissible layer 1 ≤ g ≤ G and 0 < gt < L, [Gate43](Gate43.lean) selects starts u with gu and g(u+t) in the same physical L-block of [Y,2Y). Both reduced endpoints must be squarefree and coprime to 6g and to each other. Write Fₜ for the sum of μ(u)μ(u+t) on these starts and B = ⌊Y/(Gg)⌋.

**Counting without a moment estimate.** Both endpoints are odd. [Parity43](Parity43.lean) proves that a nonempty gap is even. If L ≤ 2g(G+1), at most G shifts can exceed any nonnegative absolute cap. This counts possible exceptions without bounding the individual sums.

**Residue classes.** Group the starts by gu modulo L, including classes whose signed total is zero. For mₜ occupied classes with totals Vₜ(r), [Rect43](Rect43.lean) gives Fₜ² ≤ mₜ ∑ᵣ Vₜ(r)². Each squared total includes the diagonal and both orientations of every distinct pair. Let Rₜ be the sum of these ordered off-diagonal products within classes. For coprime g and L the paired starts differ by dL, so a product uses u, u+t, u+dL, u+dL+t. Cross-class products can have either sign. [D43](D43.lean) includes elementary examples and a one-sided list bound.

**Conditional moment transfer.** For 0 < Gg ≤ L and the positive even shifts with gt < L, [Layer43](Layer43.lean) and Gate43 give

    ∑ₜ Rₜ ≤ (G−1)L⁵  ⇒  ∑ₜ Fₜ² ≤ GB²  ⇒  #{t with |Fₜ| > B} < G.

At most L shifts with at most L⁴ starts apiece cost at most L⁶ on the diagonal after multiplying by L. Also B ≥ L³. The stronger assumption ∑ₜ max(Rₜ,0) ≤ (G−1)L⁵ suffices by [positive_only](Parity43.lean). The positive part is taken once per gap after summing the signed products.

**OPEN.** Neither arithmetic assumption has been proved uniformly. Finite full-band tests and truncated windows are outside the Lean proofs. A moment test can fail while the exception count still passes.

After the preceding replay, run `lake env bash replay68.sh` here with Lean and Mathlib 4.36.0. The [audit](Refs68.log) lists direct proof references within selected namespaces and checks the axioms of 17 declarations.

## Selected shifts and the bulk estimate

For each gap t in the preceding full band, choose any finite set Sₜ of at most H reduced vertical shifts. Both orientations are included. The vertical step dL changes the physical block index by gd. [Third44](Third44.lean) proves that when three does not divide L, two eligible starts u and u+dL force three to divide t or d. This excludes some shifts but supplies no sign estimate.

[Square44](Square44.lean) proves that additive moves commute and that the product u(u+t)v(v+t) is never a square for distinct eligible starts u < v. Indeed each horizontal product is squarefree and the second is larger. Independent changes of prime occupancy by XOR along the two directions would make the four-corner product a square, since each prime would occur an even number of times. Thus this model cannot describe the rectangle. The nonsquare conclusion alone does not determine the sign.

[Sparse44](Sparse44.lean) counts at most two neighbors per chosen shift at each start, with the two directions combined by set union and the diagonal removed. At most L⁴ starts and ⌊L/2⌋ eligible gaps suffice. Writing Pₜ for the selected signed sum and Uₜ for its complement, we obtain

    ∑ₜ max(Pₜ,0) ≤ H L⁵.

This holds for every selection satisfying the size limit, with positive g. The positive part is taken after summing within a gap. The argument uses counting and unit bounds, without a cancellation hypothesis. [Bulk44](Bulk44.lean) proves the exact split Rₜ = Pₜ + Uₜ. For 0 < Gg ≤ L it gives the conditional implication

    ∑ₜ max(Uₜ,0) ≤ (G−1−H)L⁵  ⇒  #{t with |Fₜ| > ⌊L⁴/(Gg)⌋} < G.

**OPEN.** The bulk hypothesis is unproved uniformly. It can only hold for H ≤ G−1 under these size conditions. The support restriction and nonsquare obstruction are separate results. Neither is needed for the counting bound.

[D44](D44.lean) counts unordered index pairs once before doubling, checks the block displacement algebra and gives a scalar transfer from supplied inequalities. [Window44](Window44.lean) proves the two Cauchy–Schwarz steps and the strict count under a weighted sum-of-squares assumption. The arithmetic window budget remains open. No large-sieve theorem or numerical experiment is part of this replay.

[Merge44](Merge44.lean) proves that merging 2n windows in pairs reduces their Cauchy–Schwarz cost by n times the sum of squared differences of the paired totals. Its scalar estimate keeps the floor. For 0 < Gg ≤ L⁴, 8GJ ≤ L² and g²E ≤ 2L⁵, we have LJE ≤ G⌊L⁴/(Gg)⌋². To use this with at most L rows per gap and at most J windows per row, E must bound the sum of the squared window totals across all gaps and rows. Establishing the required arithmetic energy bound remains **OPEN**.

After replaying through the previous section, run `lake env bash replay69.sh` with Lean and Mathlib 4.36.0. The [D44 audit](Refs69.log) lists direct proof references in selected namespaces and checks axioms for all 23 new declarations.
