# Goldbach pairs and the FVLT carrier

## Read the two counts together

The [Landau Goldbach path](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#path?walk=Landau%20Goldbach&node=lfSum) counts ordered prime sums. The [kernel trajectory](https://hypatiaa.github.io/FVLT/kernel-atlas/#COR-II.23.5c-CENTERED-GOLDBACH-PHASOR-TRAJECTORY) puts two phasors on every unordered pair, even when both endpoints coincide. At zero spin the exact conversion is

    G_N(0) = 2 |reps N| = ordered convolution at N + diagonal count.

At 10 the ordered pairs are (3,7), (5,5), and (7,3). The two unordered pairs contribute four teeth. Only the diagonal lies outside the unit set. The same correction applies at every twice-prime target.

## Crosswalk to Goldbach.lean

- **lfSum**. convolution proves the ordinary ordered coefficient by summing prime indicators. count and bridge supply the diagonal correction. at_ten is a checked example. The spectral squaring and the atlas CSV sweep remain separate evidence.
- **lfGoldbach**. coverage identifies nonempty representatives with a prime decomposition. empty_guard shows a missing fiber still satisfies the phasor identity. Positivity for all even targets remains open.
- **II.23.5a/b, III.11**. rep_iff, complement, conjugate, and diagonal give the prime filter, involution, conjugation at integer spin, and unit test. The full fixed-field discussion, purity, and density lie outside this module.
- **II.23.5c**. centered and pair separate a common carrier from a real cosine. factor sums them for every positive N and real spin. zero_spin, integer_real, and half_imaginary recover the stated special readings.
- **II.23.5d**. unit_swap and no_middle justify the paired reference_factor. reference_two handles its exception. reference_integer uses the defining exponential sum for Ramanujan at integer input. It gives no envelope for the prime-selected path.
- **II.23.5e**. gauge_lower and gauge_radical prove the rational product is at least one and depends only on the odd radical. No prime-density estimate follows.

## Provenance and replay

The live kernel graph release matched SHA-256 331674fc4ec7f69b41ae51c33e5a4b8f308e5d77d27798b6f8201aab33683fb1. The earlier ArcadeDB v3.4.1 coverage export listed II.23.5a–e without item-level proofs. Graph dependencies on the conjugate-pair lemma and conditional coverage give context. The Lean carrier proof needs no coverage hypothesis.

Goldbach.lean is standalone with Mathlib. Compile with lean -DwarningAsError=true -o Goldbach.olean Goldbach.lean and run leanchecker Goldbach with the pinned environment in check.log. The receipt also lists axiom dependencies for each theorem.
