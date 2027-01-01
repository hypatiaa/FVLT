# Signed interference before squaring

[Construction](OraclePath.md) · [Gram ledger](GramLedger.md) · [SignedLift](SignedLift.lean) · [Nucleus log](SignedLift.log) · [GramRound](GramRound.lean) · [Nucleus log](GramRound.log)

Let I be the integers through √3 n coprime to 6, starting at 1. Use the [actual matrices](GramLift.lean) Z(x,d) = 1{d divides x}, R = Z⁻¹, H = Rᵀ K R and the base plus bonus strip K. The target is H(1,1) = W₀ for n ≥ 1.

## What cancels exactly

SignedLift.divisorSum sums signed entries before any absolute values or squares. For a,d in I,

    ∑_{b ∈ I, d divides b} H(a,b) = ∑_{x ∈ I} R(x,a) K(x,d).

This is H Z = Rᵀ K. Every d ≤ n gives zero because that column of K vanishes. At d = 1 the sum includes the target. Hence the other dilations in row 1 sum to exactly −W₀. A zero on the complete family measures the inverse identity, with no upper estimate for either part. These families overlap. We never add their sizes as matching capacity.

## How much can an exact change of coefficients save?

Require a real vector c to reproduce the physical signal at each band site, (Rc)(x) = μ(x) for x > n in I. This includes changing e₁ by any linear combination of Z columns indexed by d ≤ n, since R Z = I. At a prime p in that band, the only two divisors give c(p) − c(1) = −1.

For any set of P such primes, counting each distinct coordinate once gives

    ‖c‖₂² ≥ c(1)² + P(c(1)−1)² ≥ P/(P+1).

With c(1) = 0 the cost is at least P. With any one prime the cost is at least 1/2, compared with 1 for e₁. There are arbitrarily large examples by taking n = p−1 for primes p ≥ 5. The finite inequalities are checked in cost and floorCost. The last unbounded-family observation is elementary hand reasoning. The estimate is vacuous for an empty prime set.

Consequently one cannot get a uniform power saving solely by shrinking this coefficient norm while exactly preserving the signal. The restriction matters. Equality of a single scalar quadratic form is weaker than pointwise reproduction. Neither weighted cancellation in K nor approximate representations with independently controlled signed error are excluded. A next test is to charge the residual in the actual signed strip, retaining its cross term with the approximation. No estimate of that term is assumed here.

## Separate progress on the converse

GramRound.scale proves that for 4 ≤ n/X ≤ √n−2 there is a positive integer a coprime to six with a ≤ √n, |a−n/X| ≤ 2 and |(n/a)/X−1| ≤ 4/(n/X). Use it twice at a common n. Counting terms crossing boundaries, the multiplier bound and analytic inversion in [the hand argument](GramReturn.md) are still pending. These results use no RH, GRH, principal window or input cancellation estimate. They give no new order of growth for W₀.
