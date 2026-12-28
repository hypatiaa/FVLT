# Signed quotient blocks

For q = floor(X/m), the count of integers coprime to six in (q/2,q] is F(q) - F(floor(q/2)). Its centered integer weight R has period twelve. Abel12 proves reflection and summation by parts including both boundaries. Reflect12 isolates the edge of X = K² where q = K − j and j² < q. Only m = K + j can contribute. An odd product there requires an odd quotient, so reflected bins in that strip cannot both carry odd products.

These finite results leave the uniform signed cancellation estimate open. No RH, GRH or principal-window bound is assumed.

With Mathlib on the Lean 4.35.0 search path, run for each module M

    lean -DautoImplicit=false -DwarningAsError=true -o M.olean M.lean
    leanchecker -v M

The adjacent logs give source SHA-256 and axiom reports. The period and reflection checks use an additional import of Abel12.

## The first quotient

Corner03 takes K = floor(sqrt X) at least two. In the first quotient bin the exact restriction is 2de > X. For arbitrary integer weights, the ordered sum is the square of the sum over 2d² > X plus twice the mixed sum over 2d² ≤ X < 2de. Use the positive integers through K coprime to six and the Möbius function for the arithmetic application. This is the coefficient sum before multiplying by R(1) = −9 or by −g(1) = −1. The mixed sum has no proved uniform sign here.
