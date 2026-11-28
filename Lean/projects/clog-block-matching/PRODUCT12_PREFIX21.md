# The product character and the four Möbius prefixes modulo 12

There are constants C > 0 and Y such that for every real X ≥ Y and every r in {1, 5, 7, 11},

    |Σ_{1 ≤ n ≤ X, n ≡ r mod 12} μ(n)| ≤ C X/(log X)²¹.

The same constants work for all four classes. The formal statement is `AtlasLog.Prefix21`; its proof is [ProductTwelve.prefix21](ProductEstimate.lean#L222).

## The last character

[ProductCharacter.lean](ProductCharacter.lean) identifies the last character row with χ₃(n)χ₄(n) for every natural n. On residues 1, 5, 7, and 11 it has signs +, −, −, + and it vanishes off the units. It has conductor 12. Descent to modulus 4 would identify 5 with 1, and descent to modulus 6 would identify 7 with 1. Both identifications contradict the signs. Every proper divisor of 12 divides 4 or 6.

The character is even. Its completed L-function therefore has gamma factor Γℝ(s). [ProductSlope.lean](ProductSlope.lean) bounds its logarithmic derivative with the even shift and retains the contribution of a specified zero. The three-slope positivity inequality gives a logarithmic zero-free region. A bound for 1/L inside that region and a finite Perron rectangle give, for all real X ≥ e and constants a > 0 and C ≥ 0,

    |Σ_{n ≤ X} μ(n)χ₃(n)χ₄(n)| ≤ C X exp(−a √log X).

This implies the requested exponent 21. The product already vanishes at multiples of 2 or 3, so its full sum equals the modulus-12 prefix for this character. [Analytic bound and logarithmic consequence](ProductEstimate.lean#L188)

## Returning to residue classes

Character orthogonality recovers each residue prefix from the same four character sums. The principal character and the two single-character twists had already passed replay. Applying the existing three-proof reduction to the new product estimate proves the simultaneous four-class bound above. [Character decomposition](https://github.com/hypatiaa/FVLT/blob/4118cf6e97e185e5563c7e54f05ee5a8b5325c28/Lean/projects/clog-block-matching/Modes12.lean) · [Reduction to the last character](https://github.com/hypatiaa/FVLT/blob/6d41b6c55a782da69dff3ae569170386cc6b9bf0/Lean/projects/clog-block-matching/FourEstimate.lean#L224)

For the long-window estimate, the remaining hypothesis in the Part I reduction is `PartIComparison12`. It compares the mean over a window of length H with the mean at the reference length X/(log X)²⁰, with error O(1/log X) for each of the four residues. [Conditional long-window theorem](ProductEstimate.lean#L226) · [Exact comparison and range](https://github.com/hypatiaa/FVLT/blob/fd0fe818d6460da59276825969037f7fbe1b9882/Lean/projects/clog-block-matching/PartILong12.lean#L52)

## Replaying on Nucleus

Run [replay_product.py](replay_product.py) with the pinned Lean 4.35.0 and Mathlib installation and `PREFIX21_LEAN_LIBRARIES` pointing to the previously built conductor-4, conductor-3, prefix, crystal C1/C2/C4, and arithmetic-Fourier libraries. It compiles the seven product modules in a fresh directory, runs Lean's kernel checker, and lists the axioms of every public theorem. [ProductDependencyAudit.lean](ProductDependencyAudit.lean) traverses the proof of the final four-class conclusion, checking the presence of all four character proofs and the absence of RH and the long-window hypothesis. [Nucleus replay](PRODUCT12_REPLAY.log)
