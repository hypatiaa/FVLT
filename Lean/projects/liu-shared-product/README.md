# Liu’s product formula on the shared Gram determinant

This package formalizes the product-formula step in §§23 and 45 of Baiying Liu’s manuscript. It uses one completed tuple and one untwisted Gram determinant. The scalar is the product of that determinant and the two height multipliers, with the clearing multiplier raised to the number of complementary columns. [Liu’s manuscript](https://arxiv.org/pdf/2611.38136v1)

- [AlgebraicScalar.lean](AlgebraicScalar.lean) proves that a bounded orbit under all complex field automorphisms puts the scalar in a number field.
- [ProductFloorCore.lean](ProductFloorCore.lean) derives the normalized logarithmic identity from Mathlib’s product formula. It derives the lower bound from the archimedean and finite-place estimates and provides a comparison theorem for ambient place labels.
- [SharedScalarProduct.lean](SharedScalarProduct.lean) constructs the coefficient field and applies the formula to the exact cleared determinant. It also derives the orbit bound from the mixed Gram and multiplier estimates.
- [LiuMixedGramProduct.lean](LiuMixedGramProduct.lean) is the exact Tier A dependency used in replay. [Previously published copy](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/21f32b9a7148d3145b6672ea3ed3f193fd58dc9c/proof-atlas/evidence/liu-tier-a-b/LIU_TIER_A_20261203/LiuMixedGramProduct.lean)

The proofs use neither RH nor GRH. The lower-bound theorem still needs the actual common automorphic datum and its place estimates at each sufficiently large cutoff. In particular, the original first-lift Petersson identity and the ensuing mixed Gram, clearing, and height estimates remain to be instantiated for that datum. [Liu’s first-arrow operator work in FVLT](../liu-first-arrow-word-bound/) · [Exact Parts II–V obligation](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/21f32b9a7148d3145b6672ea3ed3f193fd58dc9c/proof-atlas/evidence/liu-tier-a-b/LIU_TIER_A_20261203/upstream/RH_LIU_SERNAU_ASSEMBLY_v0_5_20261202/PartIItoVInterface.lean#L118)

## Kernel replay

Nucleus compiled the four source files with warnings treated as errors, on Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The strict checker replayed 23 of 23 new declarations against the pinned compiled imports. The audit reported zero failures and zero unsafe or partial declarations. The only axioms reported were `propext`, `Classical.choice`, and `Quot.sound`.

- [AlgebraicScalar receipt](evidence/AlgebraicScalar.kernel.json) · 7 declarations
- [ProductFloorCore receipt](evidence/ProductFloorCore.kernel.json) · 13 declarations
- [SharedScalarProduct receipt](evidence/SharedScalarProduct.kernel.json) · 3 declarations
- [Source and receipt checksums](SHA256SUMS.txt)

With the pinned Mathlib compiled and on `LEAN_PATH`, include this directory on `LEAN_PATH` and compile the modules in the following order.

```sh
for module in LiuMixedGramProduct AlgebraicScalar ProductFloorCore SharedScalarProduct; do
    lean -j1 -s65536 -M7680 -DElab.async=false -DwarningAsError=true \
        -o "$module.olean" "$module.lean" || exit
done
```

[Kernel checker](../arithmetic-fourier-rh/verification/checker/IndependentFVLTReplay436.lean), SHA-256 `c5d0b3ca719c36ea6939e0108469fe3597e9906c6fa7892f4f45481e055f548f`.
