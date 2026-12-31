# Mean absolute cost of the upper crossing

**Conditional Lean theorem.** [TileMean.fromMajorArc](TileMean.lean) proves the implication from TileMean.MajorArc to the asymptotic for the normalized real integral. [Nucleus replay](TileMean.log) records Lean 4.35.0 and leanchecker. MajorArc is a proposition passed to the theorem. This module supplies no proof of that proposition. No RH, GRH, principal window or original global estimate is an input.

## What is averaged

Use the exact [PrimeTwist](PrimeTwist.md) width h = min(⌊n/75⌋, ⌊√n⌋ bit_length(n)²). At X in [1.34n,1.36n] and Y = 2n²/X read the two intervals (t−2h,t−h] and (t+3h,t+4h] at each t. The code sums Mathlib's integer Möbius function in classes 1 and 5 modulo six. This implements coprimality to six and μ itself vanishes at nonsquarefree integers. The lemma window explains the floor convention.

For the four full signed sums a,b,c,d, the cost is |(a+b)(c+d)+ac|, using PrimeTwist.cross. The average is the Lebesgue integral of this cost divided by n/50. This result starts at that polynomial. The geometric identification with the corresponding one-way product rectangle in PrimeTwist is a hand argument. Neither the counts of primes and five-times-primes nor any asymptotic for their separate contributions is needed.

## The external step

Take [Higher uniformity of arithmetic functions in short intervals II, Theorem 3.1(i)](https://arxiv.org/pdf/2411.05770#page=26) with T = 0, A = 8, X = n and a sufficiently small positive epsilon below 1/6. Its [starred norm, equation (1.4)](https://arxiv.org/pdf/2411.05770#page=3) includes arithmetic progressions inside the interval. Restrict to integer H with √n ≤ H ≤ n and to subwindows of integer length k and residues 1 and 5 modulo six. Each nonempty residue slice is such a progression. A measurable cover of the exceptional set of the same measure, intersected with [n,2n], suffices. This reading of the paper is external to Lean.

MajorArc asks for a constant C ≥ 0 and, for all sufficiently large n and each such H, a measurable E in [n,2n] of length at most C n / log⁸ n. For s outside E in this range, each indicated sum on (z,z+k] inside (s,s+H] must have magnitude at most H / log⁸ n. The set may depend on n and H. The narrower theorem average needs only Input at the actual width. A search of the pinned Mathlib and related Lean sources located no reusable proof of the required estimate. This is a search result, not a nonexistence claim.

## What Lean proves

1. From n ≥ 22500 the length H = 6h satisfies the square-root lower bound and the upper bound n. The two windows at t start at s = t−2h and s+5h.
2. Both s values from X and Y are in the admissible interval. Their inverse maps on exceptional starts are s ↦ s+2h and s ↦ 2n²/(s+2h). Both have Lipschitz constant at most two. The real Hausdorff measure identity bounds the union of bad centers by four times the exceptional length. No independence assumption is needed.
3. On good centers put e = 6h/log⁸ n. Each full sum has magnitude at most 2e, so the absolute polynomial costs at most 20e². On any center the corresponding trivial bound is 20h². The proof checks measurability and establishes integrability before bounding the integral.
4. Writing L = log n, dividing by n/50 gives at most 720h²/L¹⁶ + 4000C h²/L⁸. For L ≥ 1 the integer width satisfies h² ≤ 81 n L⁴. The resulting explicit constant is 81(720+4000C) in front of n/L⁴.

The integral includes exceptional centers. It compares alternative positions and gives no bound of this order for an arbitrary chosen position or the sum of a packing of positions. No endpoints are spent in a matching. The global refreshed sum remains open.
