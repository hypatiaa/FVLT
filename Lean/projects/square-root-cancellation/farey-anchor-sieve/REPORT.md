# The joint Farey anchor bound in Lean

For order \(N\ge1\), let \(D_N(a/q)\) be the inclusive positive Farey rank discrepancy. Lean uses the full weighted energy

\[
\sum_{q\in\mathcal B}\frac1q\sum_{a\in(\mathbb Z/q)^\times}|D_N(a/q)|^2,
\qquad \mathcal B\subseteq\{1,\ldots,N\}.
\]

The constant in the \(C_\varepsilon N^{2+\varepsilon}\) bound depends on \(\varepsilon\) and works for every such block, including composite denominators. This contains the FAR-25 block with its original denominator threshold and endpoint conventions. [Statement and large-sieve transfer](FareyAnchorGrowth.lean)

## Checked parts of the transfer

1. [FiniteConductorSectors](FiniteConductorSectors.lean) uses the unique lift of the primitive character in each supported lower level. [FareyAnchorTwist](FareyAnchorTwist.lean) expands the extra unit condition by Möbius inversion and pays its divisor-cardinality factor in the squared norm.
2. [PrimitivePolyaVinogradov](PrimitivePolyaVinogradov.lean) ports the primitive inequality from the FVLT Liu–Sernau assembly’s `PartVIProp46_2_MeanSquare.lean`. This port uses the pinned Alpöge library’s primitive Gauss norm. [FareyResidueWeight](FareyResidueWeight.lean) uses Abel summation on the actual normalized residue weight. [FareyResidueGrowth](FareyResidueGrowth.lean) gives the squared inverse-conductor factor \(1/(f h^2)\) after extracting the explicit divisor and logarithm factors.
3. [FareyAnchorReindex](FareyAnchorReindex.lean) injects the supported sectors into triples of positive levels and a primitive character. It moves the Möbius divisor sum outside the conductor sum. [FareyAnchorJoin](FareyAnchorJoin.lean) bounds the original weighted Farey sum by this reindexed sum and keeps the full supported-sector square loss.
4. [PrimitiveSievePrefix](PrimitiveSievePrefix.lean) applies Alpöge’s checked `GlobalTheory.T.sum_norm_sq_primitive_char_sum_le`. [FareyAnchorAnalytic](FareyAnchorAnalytic.lean) gives the inverse-conductor weighted prefix by finite Abel summation and bounds the Mertens coefficient square sum. [FareyAnchorSummation](FareyAnchorSummation.lean) sums the remaining divisor terms, and [FareyAnchorConstants](FareyAnchorConstants.lean) absorbs the power losses.
5. [PrincipalMertensAdapter](PrincipalMertensAdapter.lean) identifies the integer Mertens coefficient in the physical Farey formula with the real modulus-one bridge. [FareyAnchorGrowth](FareyAnchorGrowth.lean) composes the full estimate from that Mertens input. [PrincipalFareyAnchor](PrincipalFareyAnchor.lean) supplies it using the previously checked principal-window theorem.

The route uses the principal automorphic construction for the Mertens input. The Farey estimate has its own large-sieve proof, and no RH or GRH hypothesis occurs in its final statement. The independent signed-cofactor estimate remains open. [Principal-window theorem and audit](https://github.com/hypatiaa/FVLT/tree/deb26a3905cb970c061850d12080239f3b73f903/Lean/projects/square-root-cancellation/principal-window)

## Scout toolchain and reproduction

The shared toolchain is Lean 4.33.1 (`819816b2`) and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The one-line [CompositeEnergy port](port433/CompositeEnergy.lean) replaces a newer conditional rewrite name with `if_neg`. The original composite package remains on its own toolchain. The pinned upstream large-sieve and divisor-weight proofs are imported in the same environment as the principal proof. [Large-sieve source](https://github.com/TomasOrtega/RH/blob/a6ac91a412dcbaab31801355ec5707024a71bf65/extracted/lean/src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MultiplicativeLargeSieveStatement.lean) · [Scout arithmetic replay](SCOUT_ARITHMETIC_REPLAY.txt) · [Replay script](replay.sh)

The arithmetic and transfer replays passed `leanchecker` on Scout. The two logs record 25 axiom checks, all with only `propext`, `Classical.choice`, and `Quot.sound`. The final joined declaration `weightedAnchorEnergy_principal_window` compiled with warnings promoted to errors and lists the same three axioms. Its separate `leanchecker PrincipalFareyAnchor` run passed in 17 minutes 46 seconds. [Joined compiler log](SCOUT_FAREY_ANCHOR_COMPILE.log) · [Standalone joined replay](SCOUT_PRINCIPAL_FAREY_KERNEL.log) · [Transfer replay](SCOUT_TRANSFER_REPLAY.log) · [Source hashes](LEAN_SHA256SUMS.txt)
