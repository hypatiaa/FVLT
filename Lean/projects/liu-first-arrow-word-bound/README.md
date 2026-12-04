# Weighted-word bound for Liu’s first arrow

This Lean project formalizes the weighted word argument in §34.2.2 of Liu’s v1 manuscript. An injective choice of a nonempty reconstruction word for each lattice coset and a bound on the total weight of one move give absolute operator-norm convergence and the estimate `‖∑ T‖ ≤ η / (1 - η)`. This is less than one half when `0 ≤ η < 1/3`. [Liu’s manuscript](https://arxiv.org/pdf/2611.38136v1#page=381)

The application still requires constructing the words for Liu’s actual split and self-dual lattices, proving the adelic coefficient bounds, and identifying the operator series with the first-lift Gram pairing in the same normalization. The theorem uses neither RH nor GRH.

[LiuFirstArrowWordBound.lean](LiuFirstArrowWordBound.lean) compiled with Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` with warnings treated as errors. The [build log](BUILD.txt) records the standard three axioms for all three theorems. Source SHA-256 is `cbdb80a4e3f211ca475e951d0ccc760cda1018487c198b84cb3dc3603a30a5f9`.
