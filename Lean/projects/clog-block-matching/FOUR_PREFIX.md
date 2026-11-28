# The conductor-4 Möbius prefix away from 3

Write χ₄(n) = 0 for even n, +1 for n ≡ 1 mod 4, and −1 for n ≡ 3 mod 4. For all sufficiently large real X there is a uniform bound

    |Σ_{n ≤ X, gcd(n,3)=1} μ(n)χ₄(n)| ≤ C X/(log X)²¹.

The constant C and the threshold are independent of X. The four surviving residue classes modulo 12 carry the signs +, +, −, − in the order 1, 5, 7, 11. This identifies the sum with `twistPrefix (mode 2) X`.

## Removing multiples of 3

Let F(X) denote the full χ₄-twisted prefix and R(X) the prefix restricted away from 3. The exact identity is F(X) = R(X) + R(X/3). A squarefree multiple 3m contributes only when 3 does not divide m. Then μ(3m) and χ₄(3m) each acquire a minus sign. Terms divisible by 9 vanish.

Solving for R(X) introduces a smaller copy R(X/3). For w(X) = X/(log X)²¹, Lean proves w(X/3) ≤ (3/4)w(X) whenever X ≥ exp(100). Induction on ⌊X⌋ absorbs this smaller copy into the same uniform constant. A trivial bound covers the initial finite range. The identity and transfer are in [FourRestriction.lean](FourRestriction.lean).

## The analytic input

[FourCharacter.lean](FourCharacter.lean) proves primitivity at level 4. A character descending to level 2 would take the same value at 1 and 3, while χ₄ takes opposite values. [FourSlope.lean](FourSlope.lean), [FourZeroFree.lean](FourZeroFree.lean), and [FourRegion.lean](FourRegion.lean) specialize the logarithmic-derivative and positivity argument to this odd character and obtain a logarithmic zero-free region. [FourReciprocal.lean](FourReciprocal.lean) controls 1/L in a narrower region. [FourRectangle.lean](FourRectangle.lean) applies finite Perron inversion to the twisted Möbius coefficients.

[FourEstimate.lean](FourEstimate.lean) obtains |F(X)| ≤ C X exp(−a √log X) for X ≥ e and some a > 0. This implies the required logarithmic bound for F, and the preceding identity transfers it to R. The conductor-3 proof supplies the existing character decomposition used to identify the remaining case. The conductor-4 estimate itself has its own analytic proof.

## Remaining target and replay

The theorem `prefix21_iff_product_twist` reduces `Prefix21` to the same log²¹ estimate for the single product character χ₃χ₄. The pointwise comparison of long means used later in the atlas and square-root cancellation in the denominator band remain open.

[replay_four.py](replay_four.py) builds the eight modules in a fresh directory and runs Lean's kernel checker and an axiom audit. Run it on the pinned Nucleus toolchain with `PREFIX21_LEAN_LIBRARIES` pointing to the existing ThreeEstimate, C1, C2, C4, and arithmetic-Fourier libraries. [FourDependencyAudit.lean](FourDependencyAudit.lean) traverses the proof of the restricted estimate and checks the eight analytic and restriction steps. [Nucleus replay log](FOUR_REPLAY.log)
