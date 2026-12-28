# Signed quotient blocks

For q = floor(X/m), the count of integers coprime to six in (q/2,q] is F(q) - F(floor(q/2)). Its centered integer weight R has period twelve. Abel12 proves reflection and summation by parts including both boundaries. Reflect12 isolates the edge of X = K² where q = K − j and j² < q. Only m = K + j can contribute. An odd product there requires an odd quotient, so reflected bins in that strip cannot both carry odd products.

These finite results leave the uniform signed cancellation estimate open. No RH, GRH or principal-window bound is assumed.

With Mathlib on the Lean 4.35.0 search path, run for each module M

    lean -DautoImplicit=false -DwarningAsError=true -o M.olean M.lean
    leanchecker -v M

The adjacent logs give source SHA-256 and axiom reports. The period and reflection checks use an additional import of Abel12.

## The first quotient

Corner03 takes K = floor(sqrt X) at least two. In the first quotient bin the exact restriction is 2de > X. For arbitrary integer weights, the ordered sum is the square of the sum over 2d² > X plus twice the mixed sum over 2d² ≤ X < 2de. Use the positive integers through K coprime to six and the Möbius function for the arithmetic application. This is the coefficient sum before multiplying by R(1) = −9 or by −g(1) = −1. The mixed sum has no proved uniform sign here.

## The moving boundary

Boundary04 proves a finite summation by parts identity, a square completion with an endpoint correction, and two arithmetic bounds. For the first quotient take K = floor √X ≥ 2, h = floor √(X/2), l = floor(X/(2K)), n = h − l. Write P for the Möbius prefix restricted to integers coprime to six. Use A = P(K) − P(h), f(i) = P(l+i) − P(l), g(i) = P(K) − P(min(K, floor(X/(2(l+i))))). Then g(i) counts the signed partners above the moving threshold. The endpoint A − g(n) contains at most two integers by edge_width and may be nonzero. The remaining weighted differences require a signed estimate.

For square cutoffs X = y² the successive high strips telescope. Two iterations at least halve y by nested_half. Consequently a separate uniform bound A² ≪ X^(1/2+ε) would already imply P(y) ≪ y^(1/2+ε) by geometric summation, hence the same bound for M(y) by inclusion-exclusion at 2 and 3. This implication is a hand deduction. No such bound is assumed or obtained here.
